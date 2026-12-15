#!/usr/bin/env python3
"""Print the unkeyed BLAKE3 digest of each file as `<64-hex>  <path>` (b3sum's format).

The CI runner image has no `b3sum` and Python's `hashlib` has no BLAKE3, so the
IxVM-C pin comparison in `action.yml` uses this standard-library implementation
of the BLAKE3 hash mode (chunks of 1024 bytes, a left-balanced binary tree of
parent nodes, and a 32-byte root output). It refuses to run if it does not
reproduce the published digests of `b""` and `b"abc"`.
"""
import struct
import sys

IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
MSG_PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
CHUNK_LEN = 1024
BLOCK_LEN = 64


def _compress_source():
    """Source of `compress(cv, m, counter, block_len, flags)` with the seven
    rounds unrolled and the message schedule resolved ahead of time. It
    returns the first eight output words (the chaining value or root digest)."""
    lines = [
        "def compress(cv, m, counter, block_len, flags):",
        "    s0, s1, s2, s3, s4, s5, s6, s7 = cv",
        "    s8, s9, s10, s11 = 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A",
        "    s12 = counter & 0xFFFFFFFF",
        "    s13 = (counter >> 32) & 0xFFFFFFFF",
        "    s14 = block_len",
        "    s15 = flags",
        "    (" + ", ".join(f"m{i}" for i in range(16)) + ") = m",
    ]

    def g(a, b, c, d, x, y):
        a, b, c, d = f"s{a}", f"s{b}", f"s{c}", f"s{d}"
        return [
            f"    {a} = ({a} + {b} + m{x}) & 0xFFFFFFFF",
            f"    {d} ^= {a}",
            f"    {d} = (({d} >> 16) | ({d} << 16)) & 0xFFFFFFFF",
            f"    {c} = ({c} + {d}) & 0xFFFFFFFF",
            f"    {b} ^= {c}",
            f"    {b} = (({b} >> 12) | ({b} << 20)) & 0xFFFFFFFF",
            f"    {a} = ({a} + {b} + m{y}) & 0xFFFFFFFF",
            f"    {d} ^= {a}",
            f"    {d} = (({d} >> 8) | ({d} << 24)) & 0xFFFFFFFF",
            f"    {c} = ({c} + {d}) & 0xFFFFFFFF",
            f"    {b} ^= {c}",
            f"    {b} = (({b} >> 7) | ({b} << 25)) & 0xFFFFFFFF",
        ]

    columns = ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
               (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14))
    order = list(range(16))
    for _ in range(7):
        for i, (a, b, c, d) in enumerate(columns):
            lines += g(a, b, c, d, order[2 * i], order[2 * i + 1])
        order = [order[p] for p in MSG_PERMUTATION]
    lines.append("    return (s0 ^ s8, s1 ^ s9, s2 ^ s10, s3 ^ s11, "
                 "s4 ^ s12, s5 ^ s13, s6 ^ s14, s7 ^ s15)")
    return "\n".join(lines) + "\n"


_namespace = {}
exec(compile(_compress_source(), "<blake3-compress>", "exec"), _namespace)
compress = _namespace["compress"]

_words = struct.Struct("<16I")


def _chunk(data, off, length, counter, root):
    cv = IV
    blocks = max(1, -(-length // BLOCK_LEN))
    for b in range(blocks):
        start = off + BLOCK_LEN * b
        block_len = min(BLOCK_LEN, length - BLOCK_LEN * b)
        if block_len == BLOCK_LEN:
            m = _words.unpack_from(data, start)
        else:
            m = _words.unpack(bytes(data[start:start + block_len]) + bytes(BLOCK_LEN - block_len))
        flags = CHUNK_START if b == 0 else 0
        if b == blocks - 1:
            flags |= CHUNK_END | (ROOT if root else 0)
        cv = compress(cv, m, counter, block_len, flags)
    return cv


def _subtree(data, off, length, counter, root):
    if length <= CHUNK_LEN:
        return _chunk(data, off, length, counter, root)
    chunks = -(-length // CHUNK_LEN)
    left_chunks = 1 << ((chunks - 1).bit_length() - 1)
    left_len = left_chunks * CHUNK_LEN
    left = _subtree(data, off, left_len, counter, False)
    right = _subtree(data, off + left_len, length - left_len, counter + left_chunks, False)
    return compress(IV, left + right, 0, BLOCK_LEN, PARENT | (ROOT if root else 0))


def blake3_hex(data):
    view = memoryview(data)
    return struct.pack("<8I", *_subtree(view, 0, len(view), 0, True)).hex()


def _self_test():
    expected = {
        b"": "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        b"abc": "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
    }
    for message, digest in expected.items():
        if blake3_hex(message) != digest:
            raise SystemExit(f"blake3sum.py: self-test failed on {message!r}")


def main(paths):
    if not paths:
        raise SystemExit("usage: blake3sum.py FILE...")
    _self_test()
    for path in paths:
        with open(path, "rb") as fh:
            print(f"{blake3_hex(fh.read())}  {path}")


if __name__ == "__main__":
    main(sys.argv[1:])
