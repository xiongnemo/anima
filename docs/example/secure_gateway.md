# Secure Gateway

[Open secure_gateway.anm in the Playground](https://anima.anzupop.com/playground.html#example=secure_gateway)

A self-contained verified network service combining JSON decoding into invariant-checked entities, functional pipelines with SMT-verified division, `ByteView` binary reads, constant-time HMAC-SHA256 verification, and loopback TCP sockets with linear handle ownership.

```
anima run examples/secure_gateway.anm
```

Expected output: `gateway badge=fresh:90 magic=51966 tcp=ACK:PING`, exit code `0`.

## Structure

1. **Invariant-checked JSON decoding & functional pipeline**: `UpstreamQuote` carries `score: int[0..100]`, `weight: int[1..10]`, and `invariant: score * weight <= 1000`. `json.decode[UpstreamQuote]` rejects the rogue quote (`weight=20`), leaving `alpha` (`80`) and `beta` (`100`). `aggregate_quotes` filters and folds scores, dividing by `n` only inside the `n if n >= 1` match arm, and returns the ADT `FetchState` (`Fresh | Cached | Degraded`).
2. **Binary framing & HMAC**: reads `0xcafe` (`51966`) from `bytes.from_hex("cafe005a")` via `read_u16_be(0)` and verifies `crypto.hmac_sha256` with `crypto.constant_time_eq`.
3. **Loopback TCP echo**: binds `127.0.0.1:0`, spawns `run_tcp_client(p)` on a `ThreadPool(2, 4)`, serves one `PING` -> `ACK:PING` exchange, and shuts down all handles.

## What is proved

All applicable checks pass (`19` SPARK VCs, `0` failed, `0` unknown; `0` typestate errors):

- **Division safety and exhaustive ADT matching.** `total / n` is proved non-zero (`n >= 1`) and `match state` covers all variants of `FetchState`. See [contracts.md](../contracts.md).
- **ByteView bounds.** `hdr.read_u16_be(0)` is proved inside the 4-byte `ByteView`.
- **Linear socket and pool ownership.** `ln`, both `TcpStream` handles, and `pool` are closed/shut down on every path; borrowed streams (`ping`, `echo`) may use `?` safely because their owners always close them. See [ownership.md](../ownership.md).

## What is not proved

- **Cryptographic key management and TLS**: the HMAC key is a hardcoded demo string and the loopback echo uses plain TCP.
- **Entity invariant on malformed JSON**: `json.decode` enforces `UpstreamQuote`'s invariant at runtime (returning `Err` for invalid payloads); SPARK proves the downstream arithmetic assuming decoded entities satisfy their invariants.
