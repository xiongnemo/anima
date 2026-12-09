//go:build js && wasm

package main

import (
	"encoding/json"
	"syscall/js"

	"github.com/xiongnemo/anima/internal/playground"
)

func executeJS(_ js.Value, args []js.Value) any {
	if len(args) < 1 {
		b, _ := json.Marshal(playground.Response{
			OK:     false,
			Stage:  "request",
			Stderr: "missing JSON request argument",
		})
		return string(b)
	}
	var req playground.Request
	if err := json.Unmarshal([]byte(args[0].String()), &req); err != nil {
		b, _ := json.Marshal(playground.Response{
			OK:     false,
			Stage:  "request",
			Stderr: "invalid JSON request: " + err.Error(),
		})
		return string(b)
	}
	resp := playground.Execute(req)
	b, _ := json.Marshal(resp)
	return string(b)
}

func main() {
	js.Global().Set("animaPlaygroundExec", js.FuncOf(executeJS))
	js.Global().Set("animaPlaygroundReady", js.ValueOf(true))
	select {}
}
