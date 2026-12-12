/* Anima WebAssembly Playground Worker (zero external dependencies) */
'use strict';

let ready = false;
let initError = null;

async function initWasm() {
  try {
    importScripts('./wasm_exec.js');
    const go = new Go();
    let result;
    const resp = await fetch('./anima.wasm');
    if (!resp.ok) {
      throw new Error(`Failed to fetch anima.wasm (HTTP ${resp.status})`);
    }
    if (typeof WebAssembly.instantiateStreaming === 'function') {
      try {
        result = await WebAssembly.instantiateStreaming(resp.clone(), go.importObject);
      } catch {
        const bytes = await resp.arrayBuffer();
        result = await WebAssembly.instantiate(bytes, go.importObject);
      }
    } else {
      const bytes = await resp.arrayBuffer();
      result = await WebAssembly.instantiate(bytes, go.importObject);
    }
    go.run(result.instance);
    // Wait a microtask/tick for main() to register animaPlaygroundExec
    for (let i = 0; i < 100 && typeof self.animaPlaygroundExec !== 'function'; i++) {
      await new Promise((r) => setTimeout(r, 10));
    }
    if (typeof self.animaPlaygroundExec !== 'function') {
      throw new Error('WASM runtime started but animaPlaygroundExec was not registered');
    }
    ready = true;
    self.postMessage({ type: 'ready', schema: self.animaDiagnosticsSchema });
  } catch (err) {
    initError = String(err && err.message ? err.message : err);
    self.postMessage({ type: 'init-error', error: initError });
  }
}

self.onmessage = async (event) => {
  const msg = event.data;
  if (!msg || msg.type !== 'exec') return;
  if (!ready) {
    self.postMessage({
      type: 'result',
      id: msg.id,
      resp: {
        ok: false,
        action: msg.req && msg.req.action ? msg.req.action : 'run',
        stage: 'init',
        stderr: initError || 'WASM runtime is still loading...'
      }
    });
    return;
  }
  try {
    const raw = await self.animaPlaygroundExec(JSON.stringify(msg.req));
    const parsed = JSON.parse(raw);
    self.postMessage({ type: 'result', id: msg.id, resp: parsed });
  } catch (err) {
    self.postMessage({
      type: 'result',
      id: msg.id,
      resp: {
        ok: false,
        action: msg.req && msg.req.action ? msg.req.action : 'run',
        stage: 'worker',
        stderr: String(err && err.message ? err.message : err)
      }
    });
  }
};

initWasm();
