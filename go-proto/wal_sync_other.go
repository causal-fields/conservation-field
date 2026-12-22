//go:build !darwin

package field

import "os"

const fullFsyncName = "os.File.Sync"

// Outside darwin fsync(2) is already the strongest portable barrier exposed by
// the standard library.
func fullFsync(f *os.File) error  { return f.Sync() }
func plainFsync(f *os.File) error { return f.Sync() }
