//go:build js && wasm

package main

import (
	"encoding/json"
	"syscall/js"

	"github.com/xiongnemo/anima/internal/diag"
	"github.com/xiongnemo/anima/internal/playground"
)

func executeJS(_ js.Value, args []js.Value) any {
	var rawReq string
	hasArg := len(args) >= 1
	if hasArg {
		rawReq = args[0].String()
	}

	var handler js.Func
	handler = js.FuncOf(func(_ js.Value, pArgs []js.Value) any {
		resolve := pArgs[0]
		go func() {
			defer handler.Release()
			if !hasArg {
				b, _ := json.Marshal(playground.Response{
					OK:     false,
					Stage:  "request",
					Stderr: "missing JSON request argument",
				})
				resolve.Invoke(string(b))
				return
			}
			var req playground.Request
			if err := json.Unmarshal([]byte(rawReq), &req); err != nil {
				b, _ := json.Marshal(playground.Response{
					OK:     false,
					Stage:  "request",
					Stderr: "invalid JSON request: " + err.Error(),
				})
				resolve.Invoke(string(b))
				return
			}
			resp := playground.Execute(req)
			b, _ := json.Marshal(resp)
			resolve.Invoke(string(b))
		}()
		return nil
	})
	return js.Global().Get("Promise").New(handler)
}

func main() {
	js.Global().Set("animaDiagnosticsSchema", diag.Schema)
	js.Global().Set("animaPlaygroundExec", js.FuncOf(executeJS))
	js.Global().Set("animaPlaygroundReady", js.ValueOf(true))
	select {}
}
