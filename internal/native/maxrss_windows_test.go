//go:build windows

package native

import "os/exec"

func childPeakRSSKB(*exec.Cmd) (int64, bool) {
	return 0, false
}
