// Package selfhost exposes compiler components shared with the Go bootstrap.
package selfhost

import _ "embed"

//go:embed macros.anm
var Macros string
