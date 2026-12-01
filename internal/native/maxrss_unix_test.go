//go:build !windows

package native

import (
	"os/exec"
	"syscall"
)

func maxrss(cmd *exec.Cmd) int64 {
	if cmd.ProcessState == nil {
		_ = cmd.Run()
	}
	return cmd.ProcessState.SysUsage().(*syscall.Rusage).Maxrss
}

func childPeakRSSKB(cmd *exec.Cmd) (int64, bool) {
	return maxrss(cmd) - maxrss(exec.Command("true")), true
}
