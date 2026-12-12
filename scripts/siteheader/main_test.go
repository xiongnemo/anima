package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestSiteHeadersUpToDate(t *testing.T) {
	if err := refresh(filepath.Join("..", "..", "site"), true); err != nil {
		t.Fatal(err)
	}
}

func TestMenuHiddenWithoutStyles(t *testing.T) {
	if !strings.Contains(source, `aria-controls="site-nav" hidden`) {
		t.Fatal("hide the menu toggle by default for clients with stale CSS")
	}
}
