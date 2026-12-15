package vm

import (
	"bytes"
	"encoding/binary"

	"github.com/xiongnemo/anima/internal/sema"
)

// Independent LZ4 blocks (doc/lz4_Block_format.md). The native runtime uses
// the same greedy search, keeping one position per four-byte hash.
const (
	lz4HashBits  = 14
	lz4Malformed = "malformed LZ4 block"
	lz4TooLarge  = "LZ4 output exceeds max_bytes"
)

func lz4Bound(n int) int { return n + n/255 + 16 }

func lz4Compress(data Value) Value {
	if data.Kind != ValHandle || data.Handle == nil || data.Handle.Kind != HandleByteView {
		return VErr("expected ByteView")
	}
	src := data.Handle.Bytes
	if len(src) > sema.MaxCompressBytes {
		return VErr("LZ4 input too large")
	}
	dst := make([]byte, 0, lz4Bound(len(src)))
	if len(src) < 13 {
		return VOk(viewOf(lz4Sequence(dst, src, 0, 0)))
	}
	recent := make([]uint32, 1<<lz4HashBits)
	anchor := 0
	// The last match starts at least 12 bytes before the end and
	// leaves at least five bytes for a final literal-only sequence.
	for pos := 0; pos+12 <= len(src); {
		word := binary.LittleEndian.Uint32(src[pos:])
		hash := (word * 2654435761) >> (32 - lz4HashBits)
		prev := int(recent[hash]) - 1
		recent[hash] = uint32(pos + 1)
		if prev < 0 || pos-prev > 65535 || binary.LittleEndian.Uint32(src[prev:]) != word {
			pos++
			continue
		}
		offset := pos - prev
		end := pos + 4
		for end < len(src)-5 && src[end] == src[end-offset] {
			end++
		}
		dst = lz4Sequence(dst, src[anchor:pos], offset, end-pos)
		anchor = end
		pos = end
	}
	dst = lz4Sequence(dst, src[anchor:], 0, 0)
	if len(dst) < cap(dst)/2 {
		dst = bytes.Clone(dst)
	}
	return VOk(viewOf(dst))
}

func lz4Sequence(dst, literals []byte, offset, match int) []byte {
	code := max(0, match-4)
	token := min(len(literals), 15)<<4 | min(code, 15)
	dst = append(dst, byte(token))
	dst = lz4Extend(dst, len(literals))
	dst = append(dst, literals...)
	if offset == 0 {
		return dst
	}
	dst = binary.LittleEndian.AppendUint16(dst, uint16(offset))
	return lz4Extend(dst, code)
}

func lz4Extend(dst []byte, length int) []byte {
	if length < 15 {
		return dst
	}
	length -= 15
	for length >= 255 {
		dst = append(dst, 255)
		length -= 255
	}
	return append(dst, byte(length))
}

func lz4Decompress(data, limit Value) Value {
	if data.Kind != ValHandle || data.Handle == nil || data.Handle.Kind != HandleByteView {
		return VErr("expected ByteView")
	}
	if limit.Kind != ValInt || limit.Int < 0 || limit.Int > sema.MaxCompressBytes {
		return VErr("invalid LZ4 max_bytes")
	}
	src := data.Handle.Bytes
	if len(src) > lz4Bound(sema.MaxCompressBytes) {
		return VErr("LZ4 input too large")
	}
	n, msg := lz4Decode(src, nil, int(limit.Int))
	if msg != "" {
		return VErr(msg)
	}
	dst := make([]byte, n)
	if _, msg := lz4Decode(src, dst, n); msg != "" {
		return VErr(msg)
	}
	return VOk(viewOf(dst))
}

// Validate and count with nil dst, then replay over the immutable input.
// Check each run against remaining capacity before converting it to int.
func lz4Decode(src, dst []byte, limit int) (int, string) {
	written, lastMatch := 0, 0
	for pos := 0; pos < len(src); {
		token := src[pos]
		pos++
		literal := lz4Length(src, &pos, token>>4)
		if literal < 0 || literal > int64(len(src)-pos) {
			return 0, lz4Malformed
		}
		if literal > int64(limit-written) {
			return 0, lz4TooLarge
		}
		if dst != nil {
			copy(dst[written:], src[pos:pos+int(literal)])
		}
		pos += int(literal)
		written += int(literal)
		if pos == len(src) {
			if lastMatch != 0 && (literal < 5 || lastMatch+int(literal) < 12) {
				return 0, lz4Malformed
			}
			return written, ""
		}
		if len(src)-pos < 2 {
			return 0, lz4Malformed
		}
		offset := int(binary.LittleEndian.Uint16(src[pos:]))
		pos += 2
		if offset == 0 || offset > written {
			return 0, lz4Malformed
		}
		code := lz4Length(src, &pos, token&15)
		if code < 0 {
			return 0, lz4Malformed
		}
		if code+4 > int64(limit-written) {
			return 0, lz4TooLarge
		}
		lastMatch = int(code) + 4
		if dst != nil {
			// LZ4 permits overlapping matches, including an offset of one.
			for i := written; i < written+lastMatch; i++ {
				dst[i] = dst[i-offset]
			}
		}
		written += lastMatch
	}
	return 0, lz4Malformed
}

// A truncated extension returns -1. Even on 32-bit targets the accumulator
// holds 255 times the maximum encoded size.
func lz4Length(src []byte, pos *int, nibble byte) int64 {
	length := int64(nibble)
	if nibble < 15 {
		return length
	}
	for *pos < len(src) {
		b := src[*pos]
		*pos++
		length += int64(b)
		if b != 255 {
			return length
		}
	}
	return -1
}
