# Mini Redis

[Open mini_redis.anm in the Playground](https://anima.anzupop.com/playground.html#example=mini_redis)

A concurrent in-memory key-value server speaking the Redis RESP2 wire protocol over TCP. It is compatible with `redis-cli` (including `redis-cli --pipe`) and the Python `redis` client library (`redis-py`), and includes a built-in loopback self-test.

```
anima run examples/mini_redis.anm                                # built-in self-test
anima run examples/mini_redis.anm -- server 127.0.0.1 6379       # listen until killed
anima run examples/mini_redis.anm -- client 127.0.0.1 6379       # smoke client against a running server
```

In `server` mode, the server prints `mini_redis listening on <host>:<port>` and serves concurrent TCP connections until killed. Self-test mode exits 0 on pass and 1 on failure.

## Protocol and commands

The server accepts both RESP2 array frames (`*<n>\r\n$<len>\r\n...`) and Redis inline commands (whitespace-separated arguments with single/double quotes and `\n`, `\r`, `\t`, `\a`, `\b`, `\\`, `\"`, `\'`, `\xHH` escapes), as well as blank lines and pipelined multi-command buffers.

| Command | Behaviour |
|---|---|
| `PING [msg]` | Returns `+PONG` or echoes `msg` as a bulk string |
| `ECHO msg` | Echoes `msg` (including raw binary `ECHO` payloads with NUL bytes, as used by `redis-cli --pipe`) |
| `GET key` | Returns the bulk string value or `$-1` (nil) |
| `SET key value` | Stores `key` -> `value` and returns `+OK` |
| `DEL key [key ...]` | Removes one or more keys and returns the count removed |
| `EXISTS key [key ...]` | Counts how many of the given keys exist |
| `INCR key` / `DECR key` | Parses stored decimal int64, increments/decrements by 1 (overflow-checked), returns `:n` |
| `INCRBY key delta` / `DECRBY key delta` | Adds/subtracts a signed int64 delta (overflow-checked), returns `:n` |
| `MGET key [key ...]` | Returns an array of bulk strings / nil |
| `MSET k1 v1 [k2 v2 ...]` | Sets all key-value pairs and returns `+OK` |
| `KEYS pattern` | Supports `*` and glob matching over sorted keys |
| `DBSIZE` | Returns the number of stored keys |
| `FLUSHDB [ASYNC\|SYNC]` | Clears the store and returns `+OK` |
| `CLIENT SETINFO\|SETNAME\|GETNAME\|ID` | Compatibility stubs for `redis-py` and `redis-cli` |
| `HELLO [2]` | Returns server metadata array for RESP2; rejects `HELLO 3` with `-NOPROTO` |
| `COMMAND [COUNT]` | Returns `*0` / `:0` for `redis-cli` startup |
| `QUIT` | Replies `+OK` and closes the connection |

Cross-protocol guard: a connection starting with an HTTP request line (`POST` or `HOST:`) receives an error and is closed immediately so HTTP bodies cannot inject Redis commands.

## Architecture

- **Single-owner store actor (`store_loop`)**: owns the `map[str, str]` exclusively and reads `Command` messages from a bounded `conc.Channel[Command]` (capacity 256), replying on each command's per-request `reply_ch`.
- **Connection workers**: `accept` moves each `sock.TcpStream` (`own conn`) into a `conc.ThreadPool(8, 64)` worker. Workers read raw bytes via `recv_bytes` / `send_bytes`, parse complete frames from an accumulating `ByteView` buffer, and close the socket on every exit path.

## What is proved

All applicable checks pass (`424` SPARK VCs, `0` failed, `0` unknown; `1` LTS system, `0` typestate errors; `1` WF-net):

- **Framing bounds and termination.** Every `ByteView.read_u8` and `ByteView.slice` in `parse_resp_array`, `parse_inline_command`, `try_parse_raw_echo`, `find_crlf`, and `find_lf` is proved within the buffer length, and every parsing loop has a strict `decreases` measure. See [contracts.md](../contracts.md#byte-views).
- **Arithmetic safety.** Integer parsing (`parse_nonneg_int`, `parse_signed_int`) and `INCR` / `DECR` / `INCRBY` / `DECRBY` are proved free of signed int64 overflow.
- **Socket and channel ownership.** Every `TcpListener`, `TcpStream`, and `ThreadPool` has a single owner and is closed or shut down on every path; `?` is never used while owning a handle. See [ownership.md](../ownership.md).
- **Concurrency and workflow model.** `system MiniRedisModel` (two concurrent `RequestFlow` workers synchronized on `monitor StoreGate`) is proved `deadlock_free`, satisfies `property MutualExclusion`, `progress MustReleaseGate`, and `ltl: always (worker_a.acquire -> eventually worker_a.release)`. `workflow RequestFlow` is a bounded, 1-safe, sound, short-circuit L4-live Petri WF-net. See [concurrency.md](../concurrency.md) and [workflows.md](../workflows.md).

## What is not proved

- **Binary keys/values with NUL bytes**: Anima `str` and `map[str, str]` reject embedded NUL bytes; only raw binary `ECHO` payloads bypass `str` conversion.
- **Persistence, TTL/expiration, transactions (`MULTI`/`EXEC`), Pub/Sub, Lua scripting, and RESP3**: not implemented. The verified transaction core for `MULTI`/`EXEC`/`DISCARD` is in [`examples/txn_kv.anm`](txn_kv.md).
- **Memory limits on stored keys**: the in-memory map grows with client writes; only per-request buffer sizes (`<= 1_000_000` bytes) and inline argument counts (`<= 64`) are bounded.
