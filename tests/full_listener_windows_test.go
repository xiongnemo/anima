//go:build windows

package tests

import "testing"

func fullListener(t *testing.T) string {
	t.Skip("full-backlog listener probe uses Unix listen(fd, 0) semantics")
	return ""
}
