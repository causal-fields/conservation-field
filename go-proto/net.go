package field

import (
	"context"
	"encoding/binary"
	"errors"
	"net"
	"sync"
	"sync/atomic"
	"time"
)

// WireStats counts datagrams at the UDP boundary of a single-key node.
type WireStats struct {
	Datagrams, SendErrors, Received, Rejected, AuthRejected atomic.Int64
}

// With one route per node traffic is direct. A single route selects the
// loopback fault injector. It has no ledger, holds no key and cannot grant
// or forge credit: every datagram is authenticated end to end.
func (n *Node) RunUDP(ctx context.Context, s *net.UDPConn, routes []*net.UDPAddr, rate float64) error {
	state, err := n.State()
	if err != nil {
		return err
	}
	count := len(state.Sent)
	if !(rate >= 0.4 && rate <= 2.5) || (len(routes) != count && len(routes) != 1) {
		return errors.New("invalid scheduler or route configuration")
	}
	if n.auth == nil {
		return errors.New("wire authentication not configured")
	}
	route := func(j int) *net.UDPAddr {
		if len(routes) == 1 {
			return routes[0]
		}
		return routes[j]
	}
	// Clear any deadline left by a previous run before arming the wakeup, so
	// an already cancelled ctx cannot be overwritten by the clear.
	if err := s.SetReadDeadline(time.Time{}); err != nil {
		return err
	}
	ctx, cancel := context.WithCancel(ctx)
	var wg sync.WaitGroup
	defer wg.Wait()
	defer cancel()
	context.AfterFunc(ctx, func() { _ = s.SetReadDeadline(time.Now()) })
	incoming := make(chan Packet, 256)
	failed := make(chan error, 1)
	wg.Go(func() {
		buf := make([]byte, 2048)
		for {
			size, src, err := s.ReadFromUDP(buf)
			if err != nil {
				if ctx.Err() == nil {
					failed <- err
				}
				return
			}
			n.Wire.Received.Add(1)
			if size != PacketDatagramSize {
				n.Wire.Rejected.Add(1)
				continue
			}
			from := int(binary.BigEndian.Uint16(buf[2:]))
			payload, ok := n.auth.open(from, buf[:size])
			if !ok {
				n.Wire.AuthRejected.Add(1)
				continue
			}
			p, err := ZeroTimeWire(payload, count)
			if err != nil || p.To != state.ID || src.Port != route(p.From).Port || !src.IP.Equal(route(p.From).IP) {
				n.Wire.Rejected.Add(1)
				continue
			}
			select {
			case incoming <- p:
			case <-ctx.Done():
				return
			}
		}
	})
	ticker := time.NewTicker(time.Duration(float64(20*time.Millisecond) / rate))
	defer ticker.Stop()
	for {
		var packets []Packet
		select {
		case <-ctx.Done():
			return nil
		case err := <-failed:
			return err
		case <-ticker.C:
			packets, err = n.Wake()
		case p := <-incoming:
			packets, err = n.Receive(p)
		case <-n.kick:
			packets, err = n.packets(func(*engine) error { return nil })
		}
		if errors.Is(err, ErrFenced) || errors.Is(err, ErrWire) {
			continue
		}
		if err != nil {
			return err
		}
		for _, p := range packets {
			b, err := p.MarshalBinary()
			if err != nil {
				return err
			}
			n.Wire.Datagrams.Add(1)
			// A lost datagram (ENOBUFS, unreachable peer) is healed by the
			// next cumulative packet; it must not stop the node.
			if _, err = s.WriteToUDP(n.auth.seal(p.To, b), route(p.To)); err != nil {
				n.Wire.SendErrors.Add(1)
			}
		}
	}
}
