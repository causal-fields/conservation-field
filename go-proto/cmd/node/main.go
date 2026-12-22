package main

import (
	"context"
	"crypto/ecdh"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"log"
	"net"
	"net/http"
	"os"
	"os/signal"
	"strconv"
	"strings"
	"syscall"

	field "conservation-field/go-proto"
)

func main() {
	if err := run(); err != nil {
		log.Print("ERROR node failed: ", err)
		os.Exit(1)
	}
}
func run() error {
	var c field.Config
	var rate float64
	var routes, bind, keyFile, peerKeys string
	flag.IntVar(&c.ID, "id", 0, "node ID")
	flag.IntVar(&c.N, "n", 2, "cluster size")
	flag.Int64Var(&c.Initial, "initial", 0, "local quota")
	flag.StringVar(&c.Dir, "dir", "", "private WAL directory")
	flag.Float64Var(&rate, "rate", 1, "local scheduler multiplier")
	flag.StringVar(&routes, "routes", "", "comma-separated UDP peers in ID order or a single proxy")
	flag.StringVar(&bind, "udp", "127.0.0.1:0", "local UDP address")
	flag.BoolVar(&c.Bootstrap, "bootstrap", false, "create a new WAL for first issuance only")
	flag.StringVar(&c.ClusterID, "cluster", "", "cluster ID bound into every wire tag")
	flag.StringVar(&keyFile, "key", "", "file holding this node's hex X25519 private key")
	flag.StringVar(&peerKeys, "peers", "", "comma-separated hex X25519 public keys in ID order")
	flag.Parse()
	c.Mode = field.ModeGroupCommit
	raw, err := os.ReadFile(keyFile)
	if err != nil {
		return errors.New("unreadable wire key file")
	}
	seed, err := hex.DecodeString(strings.TrimSpace(string(raw)))
	if err != nil {
		return errors.New("invalid wire key encoding")
	}
	if c.WireKey, err = ecdh.X25519().NewPrivateKey(seed); err != nil {
		return errors.New("invalid wire key")
	}
	for _, v := range strings.Split(peerKeys, ",") {
		b, err := hex.DecodeString(v)
		if err != nil {
			return errors.New("invalid peer key encoding")
		}
		pub, err := ecdh.X25519().NewPublicKey(b)
		if err != nil {
			return errors.New("invalid peer key")
		}
		c.WirePeers = append(c.WirePeers, pub)
	}
	var peers []*net.UDPAddr
	for _, v := range strings.Split(routes, ",") {
		a, err := net.ResolveUDPAddr("udp4", v)
		if err != nil || !a.IP.IsLoopback() || a.Port == 0 {
			return errors.New("invalid loopback route")
		}
		peers = append(peers, a)
	}
	addr, err := net.ResolveUDPAddr("udp4", bind)
	if err != nil || !addr.IP.IsLoopback() {
		return errors.New("invalid loopback bind")
	}
	udp, err := net.ListenUDP("udp4", addr)
	if err != nil {
		return err
	}
	defer udp.Close()
	listener, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		return err
	}
	defer listener.Close()
	n, err := field.Open(c)
	if err != nil {
		return err
	}
	defer n.Close()
	ctx, cancel := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer cancel()
	mux := http.NewServeMux()
	mux.HandleFunc("GET /state", func(w http.ResponseWriter, r *http.Request) {
		s, err := n.State()
		if err != nil {
			w.WriteHeader(500)
			return
		}
		json.NewEncoder(w).Encode(s)
	})
	mux.HandleFunc("GET /wire", func(w http.ResponseWriter, r *http.Request) {
		json.NewEncoder(w).Encode(map[string]int64{
			"datagrams": n.Wire.Datagrams.Load(), "send_errors": n.Wire.SendErrors.Load(), "received": n.Wire.Received.Load(),
			"rejected": n.Wire.Rejected.Load(), "auth_rejected": n.Wire.AuthRejected.Load(),
		})
	})
	mux.HandleFunc("POST /consume/{id}", func(w http.ResponseWriter, r *http.Request) {
		id, err := strconv.ParseInt(r.PathValue("id"), 10, 64)
		if err != nil || id <= 0 {
			w.WriteHeader(400)
			return
		}
		switch err := n.Consume(id, 1); err {
		case nil:
			w.WriteHeader(204)
		case field.ErrQuota:
			w.WriteHeader(409)
		case field.ErrFenced:
			w.WriteHeader(403)
		default:
			w.WriteHeader(500)
		}
	})
	server := &http.Server{Handler: mux}
	defer server.Close()
	failed := make(chan error, 2)
	go func() { failed <- server.Serve(listener) }()
	go func() { failed <- n.RunUDP(ctx, udp, peers, rate) }()
	fmt.Println(udp.LocalAddr(), listener.Addr())
	select {
	case <-ctx.Done():
		return nil
	case err := <-failed:
		return err
	}
}
