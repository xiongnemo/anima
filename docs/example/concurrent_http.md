# Concurrent HTTP Server

[Open concurrent_http.anm in the Playground](https://anima.anzupop.com/playground.html#example=concurrent_http)

A self-contained concurrent HTTP/1.1 responder demonstrating linear ownership transfer of TCP connections across a thread pool. Four concurrent client tasks hit the server on loopback so the program terminates on its own on both the VM and native backends.

```
anima run examples/concurrent_http.anm
```

Expected output: `concurrent_http accepted=4 ok=4`, exit code `0` (or `1` if `listen_tcp` fails).

## Structure

- `main` binds a loopback `sock.TcpListener` on an ephemeral port (`127.0.0.1:0`), runs `serve`, and closes the listener.
- `serve` starts two `conc.ThreadPool(4, 8)` pools (`workers` and `clients`), submits four `fetch(port)` clients, and runs a 4-iteration accept loop.
- Each accepted `sock.TcpStream` is moved (`own conn`) into `workers.submit(() => handle(own conn))`.
- `handle(own conn)` lends `conn` to `respond(conn)` (which may return early via `?`), then unconditionally calls `conn.close()`.

## What is proved

All applicable checks pass (`36` SPARK VCs, `0` failed, `0` unknown; `0` typestate errors):

- **Single-owner connection transfer.** The typestate/ownership checker proves that every accepted `TcpStream` has exactly one owner, cannot be used after `own conn` moves it into the worker closure, and is closed on every path in `handle` and `fetch`. Borrowed parameters (`respond`, `exchange`) cannot close or move `conn`, so early `?` returns cannot leak it. See [ownership.md](../ownership.md).
- **Loop bounds and termination.** The accept loop proves `invariant: accepted <= round` and `decreases: 4 - round`; `tally` proves `ensures: result <= 1`, so `ok` and `accepted` stay in `Count = int[0..4]`.
- **Resource bounds.** `ThreadPool(4, 8)`, `recv_text(4096)`, and `accept(timeout_ms=3000)` are proved within standard-library resource limits. See [stdlib.md](../stdlib.md).

## What is not proved

- **Full HTTP/1.1 parsing**: `respond` reads up to 4096 bytes and replies with a fixed `200 OK` response (`Connection: close`) without parsing request headers, chunked bodies, or keep-alive pipelines.
- **Unbounded server lifetime**: the example accepts exactly 4 connections so it self-terminates; it is not a daemonized HTTP server.
