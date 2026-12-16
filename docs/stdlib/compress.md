# `std.compress`

Compress or decompress one independent [LZ4 block](https://github.com/lz4/lz4/blob/dev/doc/lz4_Block_format.md). The input and output are immutable byte views. All byte values, including NUL, survive a round trip.

```anima
import std.bytes as bytes
import std.compress as compress

def roundtrip(data: bytes.ByteView) -> Result[bytes.ByteView, str]:
    block = compress.lz4_compress(data)?
    print(block.to_hex())
    return compress.lz4_decompress(block, max_bytes=64)

def main() -> int:
    data = bytes.from_hex("00ff00ff00ff00ff00ff00ff00ff00ff")
    match roundtrip(data):
        Ok(raw) -> print(raw.to_hex())
        Err(msg) -> print(msg)
    return 0
```

[Try in Playground](https://anima.anzupop.com/playground.html#example=doc-compress)

The example prints the 11-byte block followed by the original 16 bytes.

```text
2500ff020050ff00ff00ff
00ff00ff00ff00ff00ff00ff00ff00ff
```

## API

Both functions return `Result[bytes.ByteView, str]`.

| Call | Success |
| --- | --- |
| `lz4_compress(data: bytes.ByteView)` | `Ok(block)` for up to 16 MiB of input. Empty input encodes to one zero byte. Small or incompressible inputs can expand. |
| `lz4_decompress(data: bytes.ByteView, max_bytes: int[0..16777216])` | `Ok(raw)` when the decoded size is at most `max_bytes`. A zero limit accepts only an empty output. |

Pass the exact compressed block as `data`. For interoperability, use liblz4's `LZ4_compress_default` and `LZ4_decompress_safe`, or Python's `lz4.block.compress(..., store_size=False)` and `lz4.block.decompress(..., uncompressed_size=limit)`. The caller supplies block boundaries and the output limit. The raw format omits framing, an embedded size, dictionaries and checksums. A changed block can still be structurally valid and decode to different bytes.

## Bounds and errors

The Go compiler generates a `max_bytes_bounds` proof obligation for the caller. The VM and native C11 implementations are runtime intrinsics. Both check the limit again, validate offsets, lengths and end-of-block conditions, and count decoded bytes before allocating the exact output. They copy overlapping matches in increasing byte order. Each call uses bounded memory and linear time in the input and output sizes.

| Error | Cause |
| --- | --- |
| `malformed LZ4 block` | Missing or truncated sequence, invalid back-reference, or invalid final sequence. |
| `LZ4 output exceeds max_bytes` | A run would exceed the remaining output allowance. The decoder stops at that run. |
| `LZ4 input too large` | Plaintext over 16 MiB or compressed input over 16,843,025 bytes, the LZ4 compression bound for 16 MiB. |
| `invalid LZ4 max_bytes` | The runtime received a limit outside the declared range. |

A failed decode returns only the error. Both backends implement the block format directly with no external compression dependency.
