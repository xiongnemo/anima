# Authoritative UDP DNS Server

[Open dns_server.anm in the Playground](https://anima.anzupop.com/playground.html#example=dns_server)

An authoritative UDP DNS server implementing RFC 1035 wire encoding and decoding. It serves an in-memory zone (`example.anima.`) with `A`, `AAAA`, `CNAME` (including chained resolution), `TXT`, `NS`, `SOA`, and `ANY` records, and includes a built-in self-test.

```
anima run examples/dns_server.anm                                # built-in self-test
anima run examples/dns_server.anm -- server 127.0.0.1 5353       # listen on UDP until killed
```

In `server` mode, the server prints `dns_server listening on <host>:<port>` and answers UDP queries until killed. Self-test mode exits 0 on pass and 1 on failure.

## Protocol behaviour

- **Supported record types**: `A` (1), `NS` (2), `CNAME` (5), `SOA` (6), `TXT` (16), `AAAA` (28), and `ANY` (255).
- **Response codes**:
  - `NOERROR` (0) with answer records for matching names/types, or empty answer section with the zone apex `SOA` in the authority section for `NODATA`.
  - `FORMERR` (1) for malformed headers, truncated names, bad label lengths, or invalid/cyclic compression pointers.
  - `NXDOMAIN` (3) with the zone apex `SOA` in the authority section for nonexistent names inside `example.anima.`.
  - `NOTIMP` (4) for non-standard opcodes (echoing the request's original `OPCODE`) or unsupported classes.
  - `REFUSED` (5, non-authoritative, `AA=0`) for queries outside `example.anima.`.
- **Label escaping and question echo**: labels containing literal `.` are escaped internally so a single label cannot match a multi-label name, and the response question section echoes the original raw question bytes.
- **Name compression pointer decoding (`parse_dns_name`)**: follows RFC 1035 `0xC0` compression pointers with an explicit jump bound (`max_jumps`) and rejects forward/self/multi-node pointer cycles, pointers into the 12-byte header, and out-of-bounds offsets.

## What is proved

All applicable checks pass (`412` SPARK VCs, `0` failed, `0` unknown; `1` LTS system, `0` typestate errors; `1` WF-net):

- **Compression-pointer termination and memory safety.** `parse_dns_name` is statically proved to terminate (strict `decreases` bound on remaining label/pointer budget) and every `ByteView.read_u8`, `read_u16_be`, and `slice` is proved inside the UDP datagram. Self-loops, 2-node cycles, header pointers, and out-of-bounds pointers are rejected safely. See [contracts.md](../contracts.md#byte-views).
- **Wire field ranges.** DNS header flags, record types, classes, TTLs, and IPv4/IPv6 byte lengths are proved within their RFC 1035 integer ranges before encoding.
- **Socket ownership.** The UDP socket is owned uniquely and closed on every exit path. See [ownership.md](../ownership.md).
- **Concurrency and workflow model.** `system DnsServerModel` (two `DnsQueryFlow` workers on `monitor ZoneGate`) is proved `deadlock_free`, satisfies `property ZoneExclusion` and `progress MustReleaseZone`. `workflow DnsQueryFlow` is bounded, 1-safe, sound, and short-circuit L4-live. See [concurrency.md](../concurrency.md) and [workflows.md](../workflows.md).

## What is not proved

- **RFC 1035 full compliance beyond the served subset**: DNS over TCP, EDNS0, DNSSEC, recursive resolution, zone transfers (`AXFR`/`IXFR`), and dynamic updates are not implemented.
- **UDP amplification / rate limiting**: the server answers every valid query without per-source rate limiting.
- **Response size above 512 bytes**: truncation (`TC`) and TCP fallback are not implemented; the built-in zone records fit comfortably in a single UDP datagram.
