//go:build darwin

package field

import (
	"os"
	"syscall"
)

const fullFsyncName = "fcntl(F_FULLFSYNC)"

// fullFsync asks the drive to flush its volatile write cache to stable media
// before returning. Unlike os.File.Sync in the standard library it never falls
// back to fsync(2) on ENOTSUP: a WAL that cannot obtain a physical barrier
// fails closed instead of silently weakening durability.
func fullFsync(f *os.File) error {
	for {
		_, _, errno := syscall.Syscall(syscall.SYS_FCNTL, f.Fd(), syscall.F_FULLFSYNC, 0)
		switch errno {
		case 0:
			return nil
		case syscall.EINTR:
			continue
		}
		return &os.PathError{Op: "fcntl F_FULLFSYNC", Path: f.Name(), Err: errno}
	}
}

// plainFsync is a raw fsync(2). On macOS it only transfers data to the drive.
func plainFsync(f *os.File) error {
	for {
		err := syscall.Fsync(int(f.Fd()))
		if err == syscall.EINTR {
			continue
		}
		if err != nil {
			return &os.PathError{Op: "fsync", Path: f.Name(), Err: err}
		}
		return nil
	}
}
