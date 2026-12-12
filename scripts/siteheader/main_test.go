package main

import (
	"path/filepath"
	"testing"
)

func TestSiteHeadersUpToDate(t *testing.T) {
	if err := refresh(filepath.Join("..", "..", "site"), true); err != nil {
		t.Fatal(err)
	}
}
