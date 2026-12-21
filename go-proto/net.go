package field

import (
	"context"
	"errors"
	"net"
	"time"
)

// With one route per node traffic is direct. A single route selects the
// loopback fault injector. It has no ledger and cannot grant credit.
func (n *Node) RunUDP(ctx context.Context, s *net.UDPConn, routes []*net.UDPAddr, rate float64) error {
	state, err := n.State()
	if err != nil {
		return err
	}
	count := len(state.Sent)
	if !(rate >= 0.4 && rate <= 2.5) || (len(routes) != count && len(routes) != 1) {
		return errors.New("invalid scheduler or route configuration")
	}
	route := func(j int) *net.UDPAddr {
		if len(routes) == 1 {
			return routes[0]
		}
		return routes[j]
	}
	incoming := make(chan Packet, 256)
	failed := make(chan error, 1)
	done := make(chan struct{})
	defer close(done)
	go func() {
		buf := make([]byte, 65536)
		for {
			size, src, err := s.ReadFromUDP(buf)
			if err != nil {
				failed <- err
				return
			}
			p, err := ZeroTimeWire(buf[:size], count)
			if err != nil || p.To != state.ID || src.Port != route(p.From).Port || !src.IP.Equal(route(p.From).IP) {
				continue
			}
			select {
			case incoming <- p:
			case <-done:
				return
			}
		}
	}()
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
			if _, err = s.WriteToUDP(b, route(p.To)); err != nil {
				return err
			}
		}
	}
}
