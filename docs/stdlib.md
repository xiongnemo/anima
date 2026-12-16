# The standard library

See the [standard library API index](https://anima.anzupop.com/stdlib.html)
for signatures, return types, bounds and examples, or run `anima stdlib` to list modules.

How a standard function is called (by position, exactly the arguments it reads, `timeout_ms=` last) is in [language.md](language.md#standard-functions-and-handle-methods). The parameters below are the ones the semantic checker takes; one marked `?` may be left out.

## Collections

`std.sort.ints(xs)` and `std.sort.strings(xs)` return sorted copies (numeric
and byte order respectively), preserving duplicates. A `map[K, V]` gives a
sorted snapshot `list[K]` from `keys()` for `str`, `int` and `bool` keys.

| Module | Strings | Integers |
|---|---|---|
| `std.set` | `strings(xs)`, `add(mut s, x)`, `remove(mut s, x)`, `contains(s, x)`, `items(s)` | `ints(xs)` and the same operations suffixed `_int` |
| `std.set` | `union(a, b)`, `intersection(a, b)`, `difference(a, b)` return new sets | `union_int`, `intersection_int`, `difference_int` |
| `std.deque` | `strings()`, `size(q)`, `push_front(mut q, x)`, `push_back(mut q, x)`, `pop_front(mut q)`, `pop_back(mut q)` | `ints()` and operations suffixed `_int` |

Set insertion and removal return whether the set changed; items are sorted.
Deque pushes return `False` without changing a full queue (65,535 elements).
Pops return `None` on an empty queue or `Some(value)` on success.

## Data and time

| Module | Scope |
|---|---|
| [std.decimal](stdlib/decimal.md) | Exact signed 64-bit units, scales 0–18, addition, subtraction and six rounding modes |
| [std.csv](stdlib/csv.md) | Read and write rectangular tables, including multiline quoted fields; whole tables in memory |
| [std.toml](stdlib/toml.md) | Configuration subset: named tables, strings, decimal integers, booleans and flat arrays; preserves source |
| [std.datetime](stdlib/datetime.md) | Gregorian dates, RFC 3339, Unix time, numeric offsets and selected zones with fixed rules for 2010–2035 |
| [std.regex](stdlib/regex.md) | UTF-8 leftmost-longest matching with a work budget, no backreferences or captures |
| [std.compress](stdlib/compress.md) | Independent raw LZ4 blocks, up to 16 MiB uncompressed; no frame or checksum |

## `std.context` and `std.log`

Use `time.monotonic_ms()` for elapsed time, not as a timestamp. `ctx.with_timeout(ms)`
takes 0–300,000 ms; `ctx.cancel(c)` signals every holder of the context.
Cancellation is cooperative: it cannot interrupt an in-flight operation.
`ctx.done(c)` is true when `ctx.remaining_ms(c)` is zero. Check that budget
before passing it as a network timeout.

`io.write_err(text)` writes to stderr without adding a newline.
`log.format(level, message, fields)` produces a JSON object with a nested
`map[str, str]` of fields. `log.write(level, message, fields)` sends it as
one line to stderr; `log.info`, `log.warn` and `log.error` supply the level.

## `std.fp` and the prelude: pipelines

`map`, `filter`, `fold`, `sum`, `take`, `drop`, `find`, `any`, `all`, `flat_map`, `filter_ok`, `unwrap_or`, `and_then`, used as stages of `|>`.

- They terminate without a `decreases` clause.
- The contract kernel carries the length and the bounds of the elements through `map`, `filter`, `take`, `drop`, `sum` and an adding `fold`: see [contracts.md](contracts.md#pipelines).

[Built-in functions and types](https://anima.anzupop.com/stdlib-prelude.html) need no import.

## `std.concurrent`

| Call | Parameters |
|---|---|
| `conc.ThreadPool` | `workers`, `queue_cap` |
| `conc.Channel` | `cap?` (write `conc.Channel[T](cap=1)` to give it a type) |
| `conc.Mutex` | `value` |
| `conc.Semaphore` | `permits` |
| `conc.parallel_map` | `xs`, `f` (a function of one argument) |
| `pool.submit` | `task` (a function of no argument); gives a `Future` |
| `pool.shutdown` | |
| `future.await` | |
| `ch.send` | `value` |
| `ch.recv`, `ch.close` | |
| `m.get` | |
| `m.set` | `value` |
| `m.with_lock` | `f` (a function of what the mutex holds, giving the same) |
| `sem.acquire`, `sem.release` | |

A channel, a mutex and a future hold one type: [language.md](language.md#handles-hold-one-type). A thread pool is an owned handle and is shut down on every path: [ownership.md](ownership.md#thread-pools).

- What a call asks of the machine has a range, and the kernel proves the value in it, so one that is computed needs a type or a check that says so:

  | Argument | Range | Obligation |
  |---|---|---|
  | `workers` of a `ThreadPool` | `int[1..256]` | `workers_bounds` |
  | `queue_cap` of a `ThreadPool` | `int[1..65_536]` | `queue_cap_bounds` |
  | `cap` of a `Channel` (8 when left out) | `int[1..65_536]` | `cap_bounds` |
  | `permits` of a `Semaphore` | `int[1..65_536]` | `permits_bounds` |

  No count is made into another: `Semaphore(0)` is rejected, not a semaphore of one permit, and `ThreadPool(n, 4)` of an `n: int` is rejected, not a pool of four threads.
- `parallel_map(xs, f)` gives `f` of every element in the order of `xs`. At most 256 of the calls go on at a time, begun in the order of `xs`, so in a list of more than 256 elements a call that waits for what a later one gives may wait forever.
- `sem.release` adds a permit, also one the semaphore did not begin with.

## `std.socket`

| Call | Parameters |
|---|---|
| `sock.listen_tcp` | `host`, `port` |
| `sock.connect_tcp` | `host`, `port` |
| `listener.port`, `listener.close` | |
| `listener.accept` | `timeout_ms=` |
| `stream.send_text` | `text` |
| `stream.recv_text` | `max_bytes?` |
| `stream.send_bytes` | `data` |
| `stream.recv_bytes` | `max_bytes`, `timeout_ms=` |
| `stream.close` | |
| `sock.bind_udp` | `host`, `port` |
| `udp.port`, `udp.close` | |
| `udp.send_to` | `data`, `host`, `port` |
| `udp.recv_from` | `max_bytes`, `timeout_ms=` |

Every socket has one owner that closes it on every path; none is used after it is closed or moved, and a stream or a UDP socket is not shared between threads: [ownership.md](ownership.md).

- `host` is an IPv4 address (`127.0.0.1`), an IPv6 address written without brackets and without a zone (`::1`), or a name in ASCII. Only what Go's `netip.ParseAddr` takes is an address: `127.1` and `0x7f.0.0.1` are names no host has. Anything else is an `Err` and no socket is made: `listen tcp: missing host` (the empty text), `dial tcp: address ::1%lo: invalid host`, `... non-ASCII host name`, `listen tcp: lookup no.such.host: no such host`.
- `port` is an `int[0..65535]`; the kernel proves the value in range (`port_bounds`), so a port that is computed needs a type or a check that says so. `listen_tcp` at port `0` listens at a port the system picks, which `listener.port()` gives as an `int[1..65535]`.
- A listener is at the one address its host is, of the family it is written in: `0.0.0.0` is every IPv4 address of the machine, `::` every IPv6 one and not the IPv4 ones too. A name is listened at its first IPv4 address, or its first address when it has none. A name not found within five seconds is one no host has. No host means "every address".
- `connect_tcp` tries each address of a name as the HTTP client does, for five seconds in all (`dial tcp 10.255.255.1:80: i/o timeout`); `::` is tried as `::1` and then as `0.0.0.0`.
- `send_text` sends the whole text or is an `Err`; it and `recv_text` each wait five seconds at most (`read tcp 127.0.0.1:40000->127.0.0.1:8080: i/o timeout`). `accept` waits `timeout_ms`.
- `recv_text` gives what has arrived, `max_bytes` of it at most: an `int[1..1_048_576]` the kernel proves in range (`max_bytes_bounds`), 4096 when left out. A peer that closed is `Err("EOF")`. What was received and holds a NUL byte is an `Err`, and is gone ([a `str` holds no NUL](#a-str-holds-no-nul)). It is cut by bytes, so a text may end in the middle of a character.
- `send_bytes` sends the whole `ByteView` (including NUL bytes) within five seconds or is an `Err`. `recv_bytes` waits `timeout_ms` (`1..300_000`, `timeout_bounds`) for up to `max_bytes` (`1..1_048_576`, `max_bytes_bounds`) raw bytes as a `ByteView`, returning `Err("EOF")` when the peer closed.
- An `Err` is in Go's words on both backends: `listen tcp4 127.0.0.1:8080: bind: address already in use`, `accept tcp4 127.0.0.1:8080: i/o timeout`, `dial tcp 127.0.0.1:1: connect: connection refused`, `write tcp 127.0.0.1:40000->127.0.0.1:8080: write: broken pipe`, `read tcp ...: read: connection reset by peer`.

### UDP

```
match sock.bind_udp("0.0.0.0", 0):  # bind a UDP socket on any free port; returns Result
    Ok(s) ->  # bound successfully: s is the socket
        match s.send_to(bytes.u16_be(1).concat(bytes.u16_be(0)), "192.0.2.7", 3478):  # send 4 bytes (two big-endian u16) to port 3478
            Ok(sent) ->  # the datagram was sent
                match s.recv_from(1500, timeout_ms=500):  # wait up to 500 ms for a reply of at most 1500 bytes
                    Ok(d) -> print(d.host, d.port, d.data.to_hex())  # got a reply: print sender and payload as hex
                    Err(e) -> print(e)  # timeout or receive error
            Err(e) -> print(e)  # send failed
        s.close()  # always close the socket (ownership requires it)
    Err(e) -> print(e)  # bind failed
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-udp)

- `bind_udp` takes `host` and `port` as `listen_tcp` does, and the socket is at the one address its host is: `0.0.0.0` hears every IPv4 address of the machine, `::` every IPv6 one and not the IPv4 ones too. At port `0` it is at a port the system picks, which `udp.port()` gives as an `int[1..65535]`. The address of a group is not bound at: `listen udp4 224.0.0.1:0: multicast address`.
- `send_to` sends the bytes of `data`, a `ByteView` that may be empty, as one datagram, and gives how many they were. `port` is an `int[1..65535]` the kernel proves in range (`port_bounds`). `host` is an address of the family the socket is of, or a name, which is sent to at its first address of that family: an IPv4 socket does not send to `::1` (`write udp4 127.0.0.1:40000: address ::1: non-IPv4 address`), nor an IPv6 one to `127.0.0.1` or `::ffff:127.0.0.1`. What is too long for one datagram is an `Err` (`... sendto: message too long`), as is what the system does not send. It waits five seconds at most.
- `recv_from` waits `timeout_ms` for one datagram (`read udp4 127.0.0.1:40000: i/o timeout`) and gives a `sock.Datagram`. `max_bytes` is an `int[1..65535]` the kernel proves in range (`max_bytes_bounds`); what a datagram has past it is lost, and nothing says so, so only with `65535` is every datagram whole.
- A `sock.Datagram` is an entity:

| Field | Type | |
|---|---|---|
| `data` | `bytes.ByteView` | what was sent, which may be nothing: a read of it is proved under a check of `d.data.len()` |
| `host` | `str` | the address it came from, as text, without the zone of an IPv6 one |
| `port` | `int[0..65535]` | the port it came from; a datagram may say `0`, which is not sent to, so an answer is sent under `d.port > 0` |
| `ip` | `bytes.ByteView` | the 4 bytes of that address on an IPv4 socket, the 16 on an IPv6 one |

- A host with a zone is none to a socket, so a datagram from a link-local IPv6 address of another machine is heard and its answer is an `Err` of the system.
- UDP says nothing of a datagram that did not arrive: `send_to` is `Ok` when the system took it.

## `std.requests`

| Call | Parameters |
|---|---|
| `req.get` | `url`, `timeout_ms=` |
| `req.post` | `url`, `body`, `timeout_ms=` |
| `req.get_headers` | `url`, `headers`, `timeout_ms=` |
| `req.post_headers` | `url`, `body`, `headers`, `timeout_ms=` |
| `req.download` | `url`, `headers`, `path`, `max_bytes`, `timeout_ms=` |
| `req.Session` | `pool_size?` |
| `sess.get`, `sess.get_async` | `url`, `timeout_ms=` |
| `sess.post` | `url`, `body`, `timeout_ms=` |
| `sess.close` | |
| `req.gather` | `futures` (a list) |

Pass `headers` as a `map[str, str]` (at most 100 fields and 64 KiB including
separators). Names must be HTTP tokens. Case-insensitive duplicates, control
bytes other than horizontal tab, and overriding Host, Content-Length,
Transfer-Encoding, Connection, Trailer, Upgrade, Expect, TE, Proxy-Connection
or User-Agent return `Err` before sending. Do not mix Authorization with URL
user information. Use the named `timeout_ms=` for these three calls.

`download` streams a binary GET response to a temporary file beside `path`.
Only a complete 2xx response within `max_bytes` (1 to 1,073,741,824) replaces
the destination; the result is `Ok(byte_count)` or `Err(message)`. This
includes chunked transfers. Disk operations are synchronous; the network
deadline does not interrupt a blocked filesystem call.

- `timeout_ms` is an `int[1..300_000]` and has to be given; the kernel proves the value in range (`timeout_bounds`). The same holds for `accept` on a listener.
- `pool_size` is an `int[1..256]`, 4 when left out; the kernel proves the value in range (`pool_size_bounds`). It bounds nothing yet: each request has a connection of its own, on both backends.
- It is the time for the whole request. A request that runs out of it is an `Err` that says where: `... (Client.Timeout exceeded while awaiting headers)` before the head of the answer is read, `... (Client.Timeout or context cancellation while reading body)` after.
- The URL is read as Go's `net/url` reads one. Custom header case and order can vary between backends:
  - It is `http://` or `https://` (in any case), then the host, then an optional path, `?query` and `#fragment`. The host is a name, an IPv4 address or an IPv6 address in brackets (`http://[::1]:8080/`), with an optional `:port`; `user:password@` before it is sent as an `Authorization: Basic` header and is not part of the host.
  - What the server is asked for is the path (`/` if there is none) and the query. The fragment is not sent. A character that cannot stand in a request is sent escaped: `/a b?q=é` is `/a%20b?q=%C3%A9`. An escape already there is kept as written.
  - The request has the headers `Host`, `User-Agent: anima` and `Connection: close`, a `post` also `Content-Length` and, with a body that is not empty, `Content-Type: application/json`.
  - A text that is no URL is an `Err` and nothing is sent: `parse "http://h/a%zz": invalid URL escape "%zz"`, `... invalid port ":9x" after host`, `... net/url: invalid control character in URL` (so a URL with a line end in it adds no header), `... first path segment in URL cannot contain colon`. So is another scheme (`unsupported protocol scheme "ftp"`), no host (`http: no Host in request URL`), a host name that is not ASCII (`non-ASCII host name`) and an IPv6 address with a zone (`invalid host`).
- A server that cannot be reached is an `Err` that says why: `dial tcp: lookup nosuch.invalid: no such host`, `dial tcp 127.0.0.1:1: connect: connection refused`. A name with addresses of both kinds (IPv4 and IPv6) is tried as Go tries it: the kind of the first address, each in turn, and the other kind beside it once the first has failed or 300 ms have gone by. Looking the name up, connecting and the TLS handshake all count toward `timeout_ms`, and running out of it in any of them is the `... (Client.Timeout exceeded while awaiting headers)` above. A request that ran out of time leaves no connection open behind it. A lookup the system has not given up goes on after its request has: the native client has at most 500 of them going on at once, and a request that finds as many waits for one to end, within its own time.
- The answer is the one the server gave. A redirect (301, 302, ...) is not followed: it is an answer with that status. A body is not asked for compressed, and one sent compressed is not decompressed.
- Each request has a connection of its own, closed after the answer, with a `Session` as without.
- A 1xx answer other than 101 is passed over: the answer is the one after it.
- An answer is read as Go's `net/http` reads one, on both backends, and one it refuses is an `Err` with Go's words: `malformed HTTP response "..."`, `malformed HTTP status code "..."`, `malformed MIME header line: ...`, `bad Content-Length "..."`, `unsupported transfer encoding: "..."`, `invalid byte in chunk length`, `unexpected EOF` and the like.
- Except for `download`, the body is text: one that holds a NUL byte is the `Err` `text holds a NUL` ([a `str` holds no NUL](#a-str-holds-no-nul)).
- An `https://` URL is answered only by the server it names. The server's certificate has to be for that name or address (`127.0.0.1` and `::ffff:127.0.0.1` are one address, in the URL and in the certificate), within its dates, and signed by an authority the system knows (`SSL_CERT_FILE` and `SSL_CERT_DIR` name others, to both backends), directly or through authorities the server sends along. Every certificate named there stands for itself and for what it signed, whether or not another signed it. Otherwise the request is an `Err` with Go's words, the same on both backends: `tls: failed to verify certificate: x509: certificate signed by unknown authority`, `... x509: certificate is valid for a.test, *.b.test, not c.test`, `... x509: certificate has expired or is not yet valid: current time ... is after ...`. Where more than one holds, the certificate's own dates come first, then the name, then the dates of an authority, then the authority. The connection is TLS 1.2 or later, with a key agreed on anew for it (no plain-RSA key exchange). Whether a certificate was revoked is not asked.
- The future of `get_async` is awaited or gathered on every path: [ownership.md](ownership.md#futures).

## `std.json`

| Call | Parameters |
|---|---|
| `json.encode` | `value` |
| `json.decode` | `text`; `json.decode[EntityType](text)` to decode into an entity |

`json.encode` writes the same text on both backends:

- an entity and a map are objects with their keys sorted, a list is an array;
- a string is escaped as Go's `encoding/json` escapes it: `<`, `>`, `&` and the control characters with no short escape are `\u00XX`, a byte that is not UTF-8 is `\ufffd`;
- `Some(x)` is `x` and `None` is `null`; any other variant is the string of its text, so `Circle(3)` is `"Circle(3)"`;
- a value met again inside itself is `null`.

`json.decode` reads a JSON text as RFC 8259 defines one, with the same parser on both backends: a text is the same value on both, or an `Err` with the same message on both.

- The text is one value with only spaces, tabs and line ends around it. `{"a":1} x`, `[1,]`, `{"a":1,}`, a comment, `NaN` and a text that is empty are each an `Err`.
- A number is an `int`: `-0`, `10`, anything from `-9223372036854775808` to `9223372036854775807`, read exactly. `01`, `+1` and `.5` are not JSON. `1.0`, `1e2` and a number outside 64 bits are JSON but no `int`, and are an `Err` wherever a value is made of them; in a member that the entity of `json.decode[E]` does not declare they are skipped with it.
- A string holds the escapes `\" \\ \/ \b \f \n \r \t \uXXXX` and no other, and no control character unescaped. A `\uXXXX` pair of surrogates is one character and half a pair is U+FFFD. A byte that is not UTF-8 is U+FFFD.
- A text with `\u0000` in a string or a key is an `Err`: [a `str` holds no NUL](#a-str-holds-no-nul).
- Of two members of an object with one key, the last is kept.
- Arrays and objects are nested at most 1000 deep.
- The `Err` says where: `invalid JSON at offset 7: unexpected character`, with the offset in bytes. What is wrong is one of `unexpected character`, `unexpected end of text`, `invalid escape`, `control character in string`, `NUL in string`, `number is not an int`, `nested too deep`.

`json.decode[EntityType]` gives a value typed as the entity, so it checks all of it at the boundary, the same way and with the same `Err` text on both backends:

| Declared | JSON |
|---|---|
| `int`, `int[lo..hi]` | an integer, within the range |
| `bool`, `str` | `true` or `false`, a string |
| `list[T]` | an array, every element a `T` |
| `map[str, T]` | an object, every value a `T` |
| `Option[T]` | `null` or a field that is absent is `None`, anything else is a `T` and gives `Some` of it |
| an entity | an object with every field that is not an `Option`, each as declared, and the `invariant` of the entity holds |

- A text that is not an object is `schema error: Order must be object`.
- The `Err` names the part that is wrong: `schema violation: Order.lines[1].qty=0 below minimum 1`, `schema error: field Order.tags["a"] must be str`, `schema error: missing field Order.customer.name`, `entity invariant violated for Pair on JSON input`.
- A member of the object that the entity does not declare is skipped.
- Only an entity is named, and only one made of the types above: `json.decode[int]`, or an entity with a `Result`, another variant, a handle or a `map[int, T]` field, is refused by the checker, as there is no rule to check it by.
- What `json.encode` writes of such an entity is read back by `json.decode`, except that `Some(None)` is written `null` and read as `None`.

Without a type, `json.decode` gives the value of the text, whatever it is: `null` is `None`, an object is a map, an array is a list. It is of unknown type: [language.md](language.md#values-of-unknown-type).

## `std.bytes` and `std.crypto`

| Call | Parameters |
|---|---|
| `bytes.from_str` | `text` |
| `bytes.from_hex` | `hex` |
| `bv.len` | |
| `bv.read_u8`, `bv.read_u16_be`, `bv.read_u32_be` | `offset` |
| `bv.slice` | `lo`, `hi` |
| `bytes.u8`, `bytes.u16_be`, `bytes.u32_be` | `value` |
| `bytes.random` | `n` |
| `bv.concat` | `other` |
| `bv.to_hex` | |
| `bv.to_str` | |
| `crypto.sha256` | `text` |
| `crypto.hmac_sha256` | `key`, `text` |
| `crypto.constant_time_eq` | `a`, `b` |

Every read of a `ByteView` and every slice is proved inside the view: [contracts.md](contracts.md#byte-views).

- A `ByteView` never changes. `bytes.u8(v)`, `u16_be(v)` and `u32_be(v)` are the 1, 2 and 4 bytes of `v`, the highest first, and `a.concat(b)` is a new view of the bytes of `a` and then those of `b`: a message is built by joining its parts.
- `value` is proved to fit (`value_bounds`): an `int[0..255]`, `int[0..65535]`, `int[0..4_294_967_295]`. Both backends would keep the low bytes of a larger number and say nothing.
- `bytes.random(n)` is `n` bytes from the system's source of random bytes, `n` an `int[0..65536]` proved in range (`n_bounds`). They are what no run and neither backend gives twice: a transaction id, not a value a test compares.
- `bv.to_hex()` is the text `from_hex` reads back, in lower case. `bv.to_str()` returns `Result[str, str]`: `Ok` of the bytes as text, or `Err("text holds a NUL")` when the view contains a zero byte.
- Two views are equal (`==`, `!=`, `in`) when they hold the same bytes, whatever made them; they are not ordered and are not the key of a map. The text of a view is that of a handle (`<handle:9>`) and `json.encode` writes it as `null`: `to_hex` is its text.

## `std.strings` and `std.utf8`

```anima
import std.strings as s
import std.utf8 as u
import std.bytes as b

## Split a record without losing empty fields.
def main() -> int:
    fields = s.split(s.trim(" A::中 "), ":")
    print(s.join(fields, "/"), u.count("中文"))
    print(u.decode(b.from_hex("ff")))
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-strings)

`split(text, sep)` splits on a literal separator (no splitting for `""`), preserving empty fields. `join(parts: list[str], sep)` is its inverse. `trim(text)` strips ASCII whitespace; `lower_ascii(text)` and `upper_ascii(text)` change only ASCII letters. `contains(text, part)`, `starts_with(text, prefix)` and `ends_with(text, suffix)` return `bool`. `parse_int(text)` is the checked decimal conversion also available as `cli.parse_int`.

`utf8.decode(data: ByteView) -> Result[str, str]` rejects NUL and malformed UTF-8 (including truncated sequences, overlong encodings, surrogates and values above U+10FFFF). Use this instead of `to_str()` for untrusted text: the latter checks only for NUL. `utf8.count(text) -> Result[int, str]` counts Unicode scalar values, not grapheme clusters. Both return `Err("invalid UTF-8")` for malformed sequences. `len(text)` still counts bytes.

## `std.argparse`

Declare arguments once for parsing and help. The library does not print or exit:
the caller decides how to report errors and what exit code to use.

```anima
import std.argparse as ap

def main() -> int:
    specs = [
        ap.flag("verbose", "v", "Print details"),
        ap.integer("count", "n", 1, "Number of copies"),
        ap.positional("file", "Input file")
    ]
    match ap.parse("copy", specs):
        Err(msg) ->
            print(msg)
            return 2
        Ok(args) ->
            if args.help != "":
                print(args.help)
                return 0
            print(ap.text(args, "file"), ap.number(args, "count"), ap.has(args, "verbose"))
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-argparse)

Save as `copy.anm`. `anima run copy.anm -- -v --count=3 data.txt` prints `data.txt 3 True`.
For a complete example with file I/O, see [orders-check](example/orders_check.md).

| Constructor → `ap.Spec` | Meaning |
|---|---|
| `ap.flag(name, short, desc)` | Switch; `ap.has(args, name)` is true when supplied |
| `ap.option(name, short, fallback, desc)` | String with a string default |
| `ap.required(name, short, desc)` | Required string option |
| `ap.integer(name, short, fallback, desc)` | Signed 64-bit decimal with an integer default; optional sign, ASCII digits only |
| `ap.positional(name, desc)` | Required string, in declaration order |
| `ap.remaining(name, desc)` | Zero or more remaining positionals in `args.rest`; declare once after all fixed positionals |

`ap.parse(program, specs)` reads `cli.args()` without the program path.
`ap.parse_args(program, specs, argv)` takes a `list[str]` **without** the program name, useful in tests and the Playground.
Both return `Result[ap.Args, str]`. `program` is the usage label.

- Names are unique and case-sensitive. Start with an ASCII letter, then use ASCII letters, digits, `-` or `_`. Short aliases are a single ASCII letter or `""` for none. Omit leading dashes. `help` and short `h` are reserved.
- Use `--name value`, `--name=value`, `-n value` or `-n=value`. Do not group short options. Use `=` for strings starting with a dash, e.g. `--output=-temp`. Negative integers work with a space too. `--name=` supplies an empty string.
- Options can follow positionals. A standalone `-` is positional. After `--`, everything is positional, including `--help`.
- `-h` or `--help` returns `Ok` immediately with `args.help` set to `ap.usage(program, specs)`, without checking missing requirements. Handle this before reading values. Otherwise `args.help` is empty.
- Invalid declarations, unknown or repeated options (including aliases), missing or extra arguments, invalid integers and overflow return `Err`. Malformed input is a runtime result, not a failed static proof.
- `ap.text(args, name)` reads a string, `ap.number(args, name)` an integer. Undeclared or wrong-kind lookups give `""` or `0`. `ap.has(args, name)` distinguishes explicit values from defaults. Check application-specific ranges before passing an integer to a refined parameter.

The module is written in Anima, linked from bundled source and verified with the caller. After editing `internal/stdlib/argparse.anm`, run `python3 scripts/embed_stdlib.py` to refresh the standalone self-hosted compiler's copy.

## `std.fs`, `std.cli`, `std.time`

| Call | Parameters |
|---|---|
| `fs.open` | `path`, `mode?` |
| `fs.read_text` | `path` |
| `fs.write_atomic` | `path`, `text` (written to a temporary file, then renamed) |
| `file.read_text`, `file.close` | |
| `file.write_text` | `text` |
| `cli.args` | |
| `cli.env_get` | `name` |
| `cli.target_os` | no arguments; returns the target operating system as `str` |
| `cli.parse_int` | `text` → `Result[int, str]`: optional `+` or `-`, then ASCII decimal digits (leading zeros allowed); rejects whitespace and signed 64-bit overflow |
| `time.now_ms` | |
| `time.sleep_ms` | `ms` |

A `File` is an owned handle and is closed on every path: [ownership.md](ownership.md). Open with `"r"` to read, `"w"` to create or truncate, or `"a"` to create or append.

### Binary streams and directories

| Call | Success value inside `Result[..., FileError]` |
|---|---|
| `fs.read_bytes(path, max_bytes)` | Whole `ByteView`, even if empty. A larger file returns `FileLimit`, never a prefix. |
| `file.read_bytes(max_bytes)` | Next nonempty `ByteView`, possibly shorter than requested. EOF is `FileEnd`. |
| `file.write_bytes(data)` | Byte count written from a `ByteView`, including any zero bytes. |
| `file.sync()` | `0` after flushing file data to storage. |
| `fs.write_bytes_atomic(path, data)` | Byte count after temporary-file replacement. Failure is `FileIO`. Atomic visibility does not imply crash durability. |
| `fs.mkdir(path)` | `0` after creating a single new directory. |
| `fs.read_dir(path)` | `list[str]` of names sorted by byte order, excluding `.` and `..`. |

The verifier requires `1 <= max_bytes <= 1_048_576`. Match `FileEnd(path)`, `FileMissing(path)`, `FileDenied(path)`, `FileLimit(path)` or `FileIO(path)` without parsing platform error messages. Earlier text functions and `open` keep their `str` error type.

```anima
import std.fs as fs

## Read the first chunk, distinguishing an empty file from a failed read.
def main() -> int:
    match fs.open("data.bin"):
        Err(msg) -> print(msg)
        Ok(f) ->
            chunk = f.read_bytes(4096)
            f.close()
            match chunk:
                Ok(data) -> print(data.to_hex())
                Err(FileEnd(_)) -> print("empty")
                Err(reason) -> print(reason)
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-file)

### `std.path`

`join(dir, name)` uses a single `/` at the boundary of nonempty parts. `base(path)` and `dir(path)` ignore trailing slashes; `ext(path)` returns the suffix including the dot (`""` for `.env`). These are lexical operations on slash-separated paths on every platform. They do not resolve `..` or symlinks or guarantee containment.

`cli.args()` is a `list[str]`: the program first (the source file under `anima run`, the executable natively), then the arguments it was run with. Under `anima run` those are what is written after the file, without a `--` that sets them apart: `anima run f.anm -- a -b` and `./f a -b` both give `[_, "a", "-b"]`.

`ms` is an `int[0..86_400_000]`, a day at most; the kernel proves the value in range (`ms_bounds`).

## `std.io`

| Call | Parameters | Returns |
|---|---|---|
| `io.read_line` | | `Result[str, str]` |
| `io.prompt` | `text` | `Result[str, str]` |
| `io.write` | `text` | `void` |

`io.read_line()` reads one line of standard input, without its `\n` or `\r\n`. It is an `Err` the program has to handle, never a crash:

- `Err("end of input")` when stdin is closed and nothing is left; a last line without a newline is still `Ok`.
- `Err("text holds a NUL")` for a line with a zero byte in it.
- `Err("line too long")` for a line over 65536 bytes; the rest of that line is skipped, so the next call reads the next line.

`io.prompt(text)` writes `text` without a newline and then reads a line. `io.write(text)` writes `text` without a newline and flushes it, where `print` adds one. Both backends read and answer the same bytes the same way; a Windows console is read as UTF-8 whatever its code page, and Ctrl-Z there is the end of input.

```anm
import std.io as io  # interactive terminal I/O

def main() -> int:  # entry point; the exit code is the return value
    n: int[0..100] = 0  # turns taken, a refinement-bounded counter
    running = True  # cleared by "quit" or by end of input
    while running and n < 100:  # at most 100 turns
        invariant: n >= 0 and n <= 100  # proved to hold on every iteration
        decreases: 100 - n  # proves the loop terminates
        match io.prompt("> "):  # write "> " and read one line
            Ok(line) ->  # a line, without its newline
                if line == "quit":  # the user asked to stop
                    running = False  # leave the loop
                else:  # any other line
                    print(f"you said {line}")  # echo it back
            Err(e) ->  # end of input, a NUL byte, or a line over 65536 bytes
                print(f"bye: {e}")  # report why input stopped
                running = False  # a closed stdin ends the program cleanly
        n = n + 1  # count the turn
    return 0  # success
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-io)

## A `str` holds no NUL

A `str` is text, and no text holds a NUL byte. The native backend's strings end at one, so a text with a NUL in it was cut there: a shorter text than on the VM, with another length, other bytes and another hash. Where a text comes in from outside the program, one that holds a NUL is refused instead, the same way on both backends:

- `fs.read_text`, `file.read_text` and `stream.recv_text` give `Err("text holds a NUL")`, and so does a request whose answer has such a body.
- `json.decode` gives an `Err` for `\u0000` in a string or a key.
- A source file with a NUL byte in it is not read: `file.anm:2:14: NUL byte in source`.

Nothing else makes a `str` out of bytes, so no `str` of a running program holds one. There is no call yet that reads a file or a socket as bytes.
