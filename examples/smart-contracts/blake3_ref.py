#!/usr/bin/env python3
"""Pure-Python BLAKE3-256 reference and smart-contract witness helper.

Zero external dependencies (Python standard library only). Implements standard
unkeyed BLAKE3-256 bit-for-bit identically to `Blake3.Pure.digest` and the
official BLAKE3 specification, together with canonical `Digest8` (8 little-endian
uint32 words matching `IxCCAiur.IxVM.Wire.DigestWords`), `IxON v5` / `Ix.Margin`
Merkle hashing (`hash_leaf33`, `hash_node65`), Valus `E1` blinded commitments
(`hash_commit_e1`), domain-separated fixed-width helpers (`hash_dom2`,
`hash_dom4`, `hash_dom_digest`), canonical 256-bit Merkle trees, and witness
builders for the BLAKE3 smart contracts (Vickrey auction, Merkle token ledger,
and post-quantum WOTS-BLAKE3-256 multi-sig).
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
from typing import Sequence

Digest8 = tuple[int, int, int, int, int, int, int, int]

# ---------------------------------------------------------------------------
# Standard BLAKE3-256 constants
# ---------------------------------------------------------------------------

MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

BLOCK_LEN: int = 64
CHUNK_LEN: int = 1024

IV: Digest8 = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)

MSG_PERMUTATION: tuple[int, ...] = (
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
)

CHUNK_START: int = 1 << 0
CHUNK_END: int = 1 << 1
PARENT: int = 1 << 2
ROOT: int = 1 << 3

# ---------------------------------------------------------------------------
# Canonical Digest8 & domain separation tags (1-byte prefix < 256)
# ---------------------------------------------------------------------------

ZERO_DIGEST8: Digest8 = (0, 0, 0, 0, 0, 0, 0, 0)

DOM_MERKLE_LEAF: int = 0    # 0x00 — Ix.Merkle / Ix.Margin L(a) = BLAKE3(0x00 || d)
DOM_MERKLE_NODE: int = 1    # 0x01 — Ix.Merkle / Ix.Margin J(l, r) = BLAKE3(0x01 || l || r)
DOM_ACCOUNT_LEAF: int = 2   # 0x02 — Merkle token account leaf
DOM_BID_COMMIT: int = 3     # 0x03 — Vickrey sealed-bid commitment
DOM_WOTS_CHAIN: int = 4     # 0x04 — WOTS-BLAKE3-256 chain step / secret key derivation
DOM_SPEND_MSG: int = 5      # 0x05 — Multi-sig spend / epoch-reset message digest
DOM_COMMIT_E1: int = 0xE1   # 225  — Valus / IxON v5 E1 blinded commitment


# ---------------------------------------------------------------------------
# Digest8 & little-endian integer encoding helpers
# ---------------------------------------------------------------------------

def _check_uint(x: int, limit: int, label: str) -> None:
    if not isinstance(x, int) or isinstance(x, bool) or not (0 <= x < limit):
        raise ValueError(f"{label} out of range [0, {limit}): {x!r}")


def u32_le(x: int) -> bytes:
    """Encode an unsigned 32-bit integer in little-endian byte order (4 bytes)."""
    _check_uint(x, 1 << 32, "u32")
    return struct.pack("<I", x)


def u64_le(x: int) -> bytes:
    """Encode an unsigned 64-bit integer in little-endian byte order (8 bytes).

    Matches `prependU32LE (x % 2^32) (prependU32LE (x // 2^32) tl)`.
    """
    _check_uint(x, 1 << 64, "u64")
    return struct.pack("<Q", x)


def _dom_byte(dom: int) -> bytes:
    _check_uint(dom, 256, "domain tag")
    return bytes((dom,))


def bytes_to_digest8(b: bytes) -> Digest8:
    """Decode 32 raw digest bytes into 8 little-endian uint32 words (`Digest8`)."""
    if len(b) != 32:
        raise ValueError(f"bytes_to_digest8 expects 32 bytes, got {len(b)}")
    w0, w1, w2, w3, w4, w5, w6, w7 = struct.unpack("<8I", b)
    return (w0, w1, w2, w3, w4, w5, w6, w7)


def digest8_to_bytes(d: Digest8) -> bytes:
    """Encode a `Digest8` (8 little-endian uint32 words) into 32 raw bytes."""
    if len(d) != 8:
        raise ValueError(f"digest8_to_bytes expects 8 words, got {len(d)}")
    for i, w in enumerate(d):
        _check_uint(w, 1 << 32, f"Digest8[{i}]")
    return struct.pack("<8I", *d)


def digest8_to_hex(d: Digest8) -> str:
    """Return the standard 64-character lowercase hex encoding of `d`."""
    return digest8_to_bytes(d).hex()


def hex_to_digest8(h: str) -> Digest8:
    """Parse a 64-character hex string (with optional `0x` prefix) into `Digest8`."""
    cleaned = h.strip()
    if cleaned.startswith(("0x", "0X")):
        cleaned = cleaned[2:]
    if len(cleaned) != 64:
        raise ValueError(f"hex_to_digest8 expects 64 hex chars, got {len(cleaned)}")
    return bytes_to_digest8(bytes.fromhex(cleaned))


def parse_digest8(spec: str) -> Digest8:
    """Parse a `Digest8` from either 64-char hex or 8 comma-separated integers."""
    s = spec.strip()
    if "," in s:
        if s.startswith("[") and s.endswith("]"):
            s = s[1:-1]
        parts = [p.strip() for p in s.split(",")]
        if len(parts) != 8:
            raise ValueError(f"expected 8 comma-separated uint32 words, got {len(parts)}")
        words = tuple(int(p, 0) for p in parts)
        for i, w in enumerate(words):
            _check_uint(w, 1 << 32, f"Digest8[{i}]")
        return words  # type: ignore[return-value]
    return hex_to_digest8(s)


# ---------------------------------------------------------------------------
# Standard BLAKE3-256 core (pure Python stdlib, arbitrary input length)
# ---------------------------------------------------------------------------

def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & MASK32)) & MASK32


def _g(state: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    sa = (state[a] + state[b] + mx) & MASK32
    sd = _rotr32(state[d] ^ sa, 16)
    sc = (state[c] + sd) & MASK32
    sb = _rotr32(state[b] ^ sc, 12)
    sa = (sa + sb + my) & MASK32
    sd = _rotr32(sd ^ sa, 8)
    sc = (sc + sd) & MASK32
    sb = _rotr32(sb ^ sc, 7)
    state[a] = sa
    state[b] = sb
    state[c] = sc
    state[d] = sd


def _round(state: list[int], m: Sequence[int]) -> None:
    # Column step
    _g(state, 0, 4, 8, 12, m[0], m[1])
    _g(state, 1, 5, 9, 13, m[2], m[3])
    _g(state, 2, 6, 10, 14, m[4], m[5])
    _g(state, 3, 7, 11, 15, m[6], m[7])
    # Diagonal step
    _g(state, 0, 5, 10, 15, m[8], m[9])
    _g(state, 1, 6, 11, 12, m[10], m[11])
    _g(state, 2, 7, 8, 13, m[12], m[13])
    _g(state, 3, 4, 9, 14, m[14], m[15])


def compress(
    cv: Digest8,
    block_words: Sequence[int],
    counter: int,
    block_len: int,
    flags: int,
) -> Digest8:
    """Standard 7-round BLAKE3 compression returning the 8-word chaining value."""
    state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter & MASK32,
        (counter >> 32) & MASK32,
        block_len & MASK32,
        flags & MASK32,
    ]
    m = list(block_words)
    for r in range(7):
        _round(state, m)
        if r < 6:
            m = [m[i] for i in MSG_PERMUTATION]
    return (
        state[0] ^ state[8],
        state[1] ^ state[9],
        state[2] ^ state[10],
        state[3] ^ state[11],
        state[4] ^ state[12],
        state[5] ^ state[13],
        state[6] ^ state[14],
        state[7] ^ state[15],
    )


def _bytes_to_block_words(block: bytes | memoryview) -> tuple[int, ...]:
    blen = len(block)
    if blen == BLOCK_LEN:
        return struct.unpack("<16I", block)
    if blen > BLOCK_LEN:
        raise ValueError(f"BLAKE3 block exceeds {BLOCK_LEN} bytes: {blen}")
    padded = bytes(block) + (b"\x00" * (BLOCK_LEN - blen))
    return struct.unpack("<16I", padded)


def _chunk_output(
    chunk: memoryview, chunk_counter: int, flags: int = 0
) -> tuple[Digest8, tuple[int, ...], int, int, int]:
    """Process a single <=1024-byte chunk up to its final compression inputs."""
    n = len(chunk)
    cv = IV
    if n <= BLOCK_LEN:
        return (
            cv,
            _bytes_to_block_words(chunk),
            chunk_counter,
            n,
            flags | CHUNK_START | CHUNK_END,
        )
    offset = 0
    block_flags = flags | CHUNK_START
    while n - offset > BLOCK_LEN:
        blk = _bytes_to_block_words(chunk[offset : offset + BLOCK_LEN])
        cv = compress(cv, blk, chunk_counter, BLOCK_LEN, block_flags)
        block_flags = flags
        offset += BLOCK_LEN
    tail = chunk[offset:]
    return (
        cv,
        _bytes_to_block_words(tail),
        chunk_counter,
        len(tail),
        flags | CHUNK_END,
    )


def blake3_words(data: bytes | bytearray | memoryview) -> Digest8:
    """Compute the standard unkeyed BLAKE3-256 digest as 8 little-endian uint32 words."""
    mv = memoryview(data)
    if mv.format != "B":
        mv = mv.cast("B")
    n = len(mv)
    if n <= CHUNK_LEN:
        cv, blk, _counter, blen, flags = _chunk_output(mv, 0)
        return compress(cv, blk, 0, blen, flags | ROOT)

    cv_stack: list[Digest8] = []
    chunk_counter = 0
    offset = 0
    while n - offset > CHUNK_LEN:
        cv, blk, counter, blen, flags = _chunk_output(
            mv[offset : offset + CHUNK_LEN], chunk_counter
        )
        new_cv = compress(cv, blk, counter, blen, flags)
        total_chunks = chunk_counter + 1
        while (total_chunks & 1) == 0:
            left_cv = cv_stack.pop()
            new_cv = compress(IV, (*left_cv, *new_cv), 0, BLOCK_LEN, PARENT)
            total_chunks >>= 1
        cv_stack.append(new_cv)
        chunk_counter += 1
        offset += CHUNK_LEN

    cv, blk, counter, blen, flags = _chunk_output(mv[offset:], chunk_counter)
    while cv_stack:
        right_cv = compress(cv, blk, counter, blen, flags)
        left_cv = cv_stack.pop()
        cv, blk, counter, blen, flags = (
            IV,
            (*left_cv, *right_cv),
            0,
            BLOCK_LEN,
            PARENT,
        )
    return compress(cv, blk, 0, blen, flags | ROOT)


def blake3_hash(data: bytes | bytearray | memoryview) -> bytes:
    """Compute the standard unkeyed 32-byte BLAKE3-256 digest of `data`."""
    return digest8_to_bytes(blake3_words(data))


# ---------------------------------------------------------------------------
# Canonical IxON v5 / Valus / Blake3Prelude primitives
# ---------------------------------------------------------------------------

def hash_leaf33(d: Digest8) -> Digest8:
    """Canonical IxON/Margin leaf hash: `BLAKE3(0x00 || d)` (33 bytes, 1 block)."""
    return blake3_words(bytes((DOM_MERKLE_LEAF,)) + digest8_to_bytes(d))


def hash_node65(l: Digest8, r: Digest8) -> Digest8:
    """Canonical IxON/Margin node hash: `BLAKE3(0x01 || l || r)` (65 bytes, 2 blocks)."""
    return blake3_words(
        bytes((DOM_MERKLE_NODE,)) + digest8_to_bytes(l) + digest8_to_bytes(r)
    )


def hash_commit_e1(salt: Digest8, val: Digest8) -> Digest8:
    """Valus / IxON v5 `E1` blinded commitment: `BLAKE3(0xE1 || salt || val)` (65 bytes)."""
    return blake3_words(
        bytes((DOM_COMMIT_E1,)) + digest8_to_bytes(salt) + digest8_to_bytes(val)
    )


def hash_dom2(dom: int, w0: int, w1: int) -> Digest8:
    """Domain-separated BLAKE3-256 hash of two uint64 words: `BLAKE3(dom || w0_le || w1_le)` (17 B)."""
    return blake3_words(_dom_byte(dom) + u64_le(w0) + u64_le(w1))


def hash_dom4(dom: int, w0: int, w1: int, w2: int, w3: int) -> Digest8:
    """Domain-separated BLAKE3-256 hash of four uint64 words (33 B, 1 block)."""
    return blake3_words(
        _dom_byte(dom) + u64_le(w0) + u64_le(w1) + u64_le(w2) + u64_le(w3)
    )


def hash_dom_digest(dom: int, d: Digest8) -> Digest8:
    """Domain-separated BLAKE3-256 hash of one `Digest8`: `BLAKE3(dom || d)` (33 B, 1 block)."""
    return blake3_words(_dom_byte(dom) + digest8_to_bytes(d))


# ---------------------------------------------------------------------------
# Canonical 256-bit BLAKE3 Merkle trees (`hash_node65`)
# ---------------------------------------------------------------------------

def merkle_step(bit: int, cur: Digest8, sib: Digest8) -> Digest8:
    """Single bottom-up Merkle step using `bit % 2` (0 = left child, 1 = right child)."""
    if (bit % 2) == 0:
        return hash_node65(cur, sib)
    return hash_node65(sib, cur)


def merkle_root(depth: int, leaves: Sequence[Digest8]) -> Digest8:
    """Compute the 256-bit BLAKE3 Merkle root over `2**depth` Digest8 leaves."""
    if depth < 0:
        raise ValueError(f"depth must be non-negative, got {depth}")
    expected = 1 << depth
    if len(leaves) != expected:
        raise ValueError(f"depth={depth} requires {expected} leaves, got {len(leaves)}")
    level = list(leaves)
    for _ in range(depth):
        level = [
            hash_node65(level[2 * i], level[2 * i + 1])
            for i in range(len(level) // 2)
        ]
    return level[0]


def merkle_proof(depth: int, leaves: Sequence[Digest8], idx: int) -> list[Digest8]:
    """Build the bottom-up sibling path (length `depth`) for leaf `idx`."""
    if depth < 0:
        raise ValueError(f"depth must be non-negative, got {depth}")
    expected = 1 << depth
    if len(leaves) != expected:
        raise ValueError(f"depth={depth} requires {expected} leaves, got {len(leaves)}")
    if not (0 <= idx < expected):
        raise ValueError(f"leaf index {idx} out of range [0, {expected})")
    level = list(leaves)
    pos = idx
    proof: list[Digest8] = []
    for _ in range(depth):
        sib_pos = pos + 1 if (pos % 2) == 0 else pos - 1
        proof.append(level[sib_pos])
        level = [
            hash_node65(level[2 * i], level[2 * i + 1])
            for i in range(len(level) // 2)
        ]
        pos //= 2
    return proof


def merkle_verify(idx: int, leaf: Digest8, siblings: Sequence[Digest8]) -> Digest8:
    """Recompute the 256-bit Merkle root from `(idx, leaf, siblings)` bottom-up."""
    cur = leaf
    pos = idx
    for sib in siblings:
        cur = merkle_step(pos, cur, sib)
        pos //= 2
    return cur


def flatten_digest(d: Digest8) -> list[int]:
    """Flatten a `Digest8` into an 8-element list of uint32 ints."""
    if len(d) != 8:
        raise ValueError(f"flatten_digest expects 8 words, got {len(d)}")
    return list(d)


def flatten_proof(sibs: Sequence[Digest8]) -> list[int]:
    """Flatten a sequence of `Digest8` elements into `8 * len(sibs)` uint32 ints."""
    out: list[int] = []
    for s in sibs:
        out.extend(flatten_digest(s))
    return out


# ---------------------------------------------------------------------------
# Vickrey sealed-bid auction helpers
# ---------------------------------------------------------------------------

def bid_commit(slot: int, bid: int, salt: int) -> Digest8:
    """Bid commitment for slot `0..3`; unused slot `(bid=0, salt=0)` hashes to `ZERO_DIGEST8`."""
    if bid == 0 and salt == 0:
        return ZERO_DIGEST8
    return hash_dom4(DOM_BID_COMMIT, slot, bid, salt, 0)


def vickrey_settle(bids: Sequence[int], reserve: int) -> tuple[int, int, int, int]:
    """Compute `(winner_id, top_bid, second_bid, clearing_price)` for 4 bids."""
    if len(bids) != 4:
        raise ValueError(f"vickrey_settle expects 4 bids, got {len(bids)}")
    win_id = 0
    top = 0
    second = 0
    for slot, bid in enumerate(bids):
        if bid > top:
            second = top
            top = bid
            win_id = slot
        elif bid > second:
            second = bid
    clearing = second if second >= reserve else reserve
    return (win_id, top, second, clearing)


# ---------------------------------------------------------------------------
# Merkle account token ledger helpers
# ---------------------------------------------------------------------------

def account_leaf(acct_id: int, balance: int) -> Digest8:
    """256-bit BLAKE3 leaf commitment for `(acct_id, balance)` (`DOM_ACCOUNT_LEAF = 2`)."""
    return hash_dom2(DOM_ACCOUNT_LEAF, acct_id, balance)


def account_leaves(balances: Sequence[int]) -> list[Digest8]:
    """Compute depth-3 (8-account) leaves from a list of 8 balances."""
    if len(balances) != 8:
        raise ValueError(f"expected 8 account balances, got {len(balances)}")
    return [account_leaf(i, bal) for i, bal in enumerate(balances)]


# ---------------------------------------------------------------------------
# Post-quantum WOTS-BLAKE3-256 multi-sig helpers (6 chains + checksum)
# ---------------------------------------------------------------------------

def wots_step(d: Digest8) -> Digest8:
    """Single Winternitz hash-chain step: `BLAKE3(0x04 || d)` (33 bytes, 1 block)."""
    return hash_dom_digest(DOM_WOTS_CHAIN, d)


def wots_chain(d: Digest8, steps: int) -> Digest8:
    """Apply `wots_step` `steps` times (`0 <= steps <= 15`)."""
    if not (0 <= steps <= 15):
        raise ValueError(f"wots_chain steps must be in 0..15, got {steps}")
    cur = d
    for _ in range(steps):
        cur = wots_step(cur)
    return cur


def spend_msg_digest(recipient: int, amount: int, nonce: int, tag: int = 0) -> Digest8:
    """Message digest for a multisig spend (`tag=0`) or epoch reset (`tag=1`)."""
    return hash_dom4(DOM_SPEND_MSG, recipient, amount, nonce, tag)


def wots_msg_nibbles(msg_d: Digest8) -> tuple[int, int, int, int, int, int]:
    """Extract 4 base-16 message nibbles from `msg_d[0]` plus 2 Winternitz checksum nibbles.

    Checksum `cs = (15 - n0) + (15 - n1) + (15 - n2) + (15 - n3)` lies in `0..60`,
    encoded as `(c0, c1) = (cs % 16, cs // 16)` with `c1 in 0..3`.
    """
    m0 = msg_d[0]
    n0 = m0 % 16
    n1 = (m0 // 16) % 16
    n2 = (m0 // 256) % 16
    n3 = (m0 // 4096) % 16
    cs = (15 - n0) + (15 - n1) + (15 - n2) + (15 - n3)
    c0 = cs % 16
    c1 = cs // 16
    return (n0, n1, n2, n3, c0, c1)


def wots_pk_leaf(pks: Sequence[Digest8]) -> Digest8:
    """Fold 6 WOTS chain endpoints into one 256-bit canonical signer leaf."""
    if len(pks) != 6:
        raise ValueError(f"wots_pk_leaf expects 6 chain public keys, got {len(pks)}")
    return hash_leaf33(
        hash_node65(
            hash_node65(pks[0], pks[1]),
            hash_node65(hash_node65(pks[2], pks[3]), hash_node65(pks[4], pks[5])),
        )
    )


def wots_keygen(seed: int) -> tuple[list[Digest8], list[Digest8], Digest8]:
    """Deterministically derive `(sks[0..5], pks[0..5], pk_leaf)` from `seed`."""
    sks = [hash_dom2(DOM_WOTS_CHAIN, seed, j) for j in range(6)]
    pks = [wots_chain(sk, 15) for sk in sks]
    return (sks, pks, wots_pk_leaf(pks))


def wots_sign(seed: int, msg_d: Digest8) -> list[Digest8]:
    """Sign `msg_d` using secret seed `seed`, returning 6 `Digest8` chain elements."""
    sks, _, _ = wots_keygen(seed)
    digits = wots_msg_nibbles(msg_d)
    return [wots_chain(sks[j], 15 - digits[j]) for j in range(6)]


def wots_pubkey_from_sig(sig: Sequence[Digest8], msg_d: Digest8) -> Digest8:
    """Reconstruct the 256-bit signer public-key leaf from `(sig[0..5], msg_d)`."""
    if len(sig) != 6:
        raise ValueError(
            f"wots_pubkey_from_sig expects 6 signature elements, got {len(sig)}"
        )
    digits = wots_msg_nibbles(msg_d)
    pks = [wots_chain(sig[j], digits[j]) for j in range(6)]
    return wots_pk_leaf(pks)


# ---------------------------------------------------------------------------
# Self-test & CLI
# ---------------------------------------------------------------------------

def _pattern(n: int) -> bytes:
    return bytes(i % 251 for i in range(n))


# Official BLAKE3-256 test vectors (BLAKE3-team/BLAKE3 test_vectors.json)
# cross-checked against `Blake3.Pure.hash`.
OFFICIAL_VECTORS: tuple[tuple[bytes, str], ...] = (
    (b"", "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
    (b"abc", "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"),
    (_pattern(1), "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"),
    (_pattern(63), "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b"),
    (_pattern(64), "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
    (_pattern(65), "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"),
    (_pattern(128), "f17e570564b26578c33bb7f44643f539624b05df1a76c81f30acd548c44b45ef"),
    (_pattern(1023), "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11"),
    (_pattern(1024), "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
    (_pattern(1025), "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
    (_pattern(2048), "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"),
    (_pattern(2049), "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"),
    (_pattern(3072), "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2"),
    (_pattern(3073), "7124b49501012f81cc7f11ca069ec9226cecb8a2c850cfe644e327d22d3e1cd3"),
    (_pattern(8193), "bab6c09cb8ce8cf459261398d2e7aef35700bf488116ceb94a36d0f5f1b7bc3b"),
)


def run_self_test() -> None:
    # 1. Official BLAKE3-256 test vectors across block, chunk, and multi-level boundaries
    for msg, expected_hex in OFFICIAL_VECTORS:
        got_bytes = blake3_hash(msg)
        got_words = blake3_words(msg)
        assert got_bytes.hex() == expected_hex, (
            f"BLAKE3 mismatch on len={len(msg)}: {got_bytes.hex()} != {expected_hex}"
        )
        assert digest8_to_bytes(got_words) == got_bytes
        assert bytes_to_digest8(got_bytes) == got_words
        assert digest8_to_hex(got_words) == expected_hex
        assert hex_to_digest8(expected_hex) == got_words

    # 2. Exact little-endian Digest8 word layout & integer encodings
    empty_d = blake3_words(b"")
    assert empty_d == (
        3108574127,
        2795633141,
        3930931360,
        1237965878,
        3374697371,
        3071459757,
        3398671052,
        1647452132,
    )
    abc_d = blake3_words(b"abc")
    assert abc_d == (
        2897426276,
        860964408,
        1966847743,
        3045931559,
        1180222792,
        64715101,
        1822176765,
        2241707477,
    )
    for x in (0, 1, 255, 0x12345678, (1 << 32) - 1, (1 << 56) - 1, (1 << 64) - 1):
        assert u64_le(x) == u32_le(x % (1 << 32)) + u32_le(x // (1 << 32))

    # 3. Canonical IxON v5 / Valus / Blake3Prelude primitives (cross-checked with Blake3.Pure)
    assert digest8_to_hex(hash_leaf33(ZERO_DIGEST8)) == (
        "232b17a92a13d46fdeeba07519406dcdad6d67b7399159364b5e26af0ab95bcf"
    )
    assert digest8_to_hex(hash_leaf33(abc_d)) == (
        "f280f1e1aeda355737a614781f6f5d69886216d5d82d74814fe0648c5efe2352"
    )
    assert hash_leaf33(abc_d) == hash_dom_digest(DOM_MERKLE_LEAF, abc_d)
    assert digest8_to_hex(hash_node65(ZERO_DIGEST8, ZERO_DIGEST8)) == (
        "484355d80674e290ecbca3d2a29c948912537bbfcdd930aeaaf6037d1a98f7c0"
    )
    assert digest8_to_hex(hash_node65(empty_d, abc_d)) == (
        "dff1152195e9456aa0e51b765bd0613640b5bb2083fe8a6424fe0c0a640666f6"
    )
    assert digest8_to_hex(hash_commit_e1(ZERO_DIGEST8, abc_d)) == (
        "8f051a4cc669227c06666ea17d41eeadce58fe1a22f5f9a969a672a8df59a75f"
    )
    assert digest8_to_hex(hash_dom2(DOM_ACCOUNT_LEAF, 3, 1000)) == (
        "0cc9a2826edd26779a1897128f73be6666e5124874a9a74cb4dc2de6a53293dc"
    )
    assert digest8_to_hex(hash_dom4(DOM_BID_COMMIT, 1, 350, 22222, 0)) == (
        "d7335a39d8e5ba6c16820af863cdb455861a19f334e1b4e9cc8cb3fe00b9d6b2"
    )
    assert digest8_to_hex(hash_dom_digest(DOM_WOTS_CHAIN, abc_d)) == (
        "4444c4b87b2cb907c90d1529ba6e98d10c7c52bdbff68e0bf95f10bc17888b79"
    )

    # Domain separation checks
    assert hash_node65(ZERO_DIGEST8, abc_d) != hash_commit_e1(ZERO_DIGEST8, abc_d)
    assert hash_dom2(DOM_ACCOUNT_LEAF, 7, 11) != hash_dom2(DOM_WOTS_CHAIN, 7, 11)

    # 4. Canonical 256-bit Merkle trees (depths 0, 2, 3, 4)
    for depth in (0, 2, 3, 4):
        leaves = [account_leaf(i, 100 + i * 7) for i in range(1 << depth)]
        root = merkle_root(depth, leaves)
        for idx in range(len(leaves)):
            proof = merkle_proof(depth, leaves, idx)
            assert len(proof) == depth
            assert len(flatten_proof(proof)) == 8 * depth
            assert merkle_verify(idx, leaves[idx], proof) == root
            bad_leaf = account_leaf(idx, 999999)
            assert merkle_verify(idx, bad_leaf, proof) != root

    # 5. Vickrey auction roundtrip
    bids = [120, 350, 240, 0]
    salts = [11111, 22222, 33333, 0]
    commits = [bid_commit(i, bids[i], salts[i]) for i in range(4)]
    assert commits[3] == ZERO_DIGEST8
    assert merkle_root(2, commits) == hash_node65(
        hash_node65(commits[0], commits[1]),
        hash_node65(commits[2], commits[3]),
    )
    assert vickrey_settle(bids, 100) == (1, 350, 240, 240)
    assert vickrey_settle([200, 0, 0, 0], 100) == (0, 200, 0, 100)
    assert vickrey_settle([300, 300, 100, 0], 50) == (0, 300, 300, 300)

    # 6. Merkle token account leaves (depth 3 = 8 accounts)
    bals = [100 * i for i in range(8)]
    acct_leaves = account_leaves(bals)
    assert len(acct_leaves) == 8
    acct_root = merkle_root(3, acct_leaves)
    assert merkle_verify(5, acct_leaves[5], merkle_proof(3, acct_leaves, 5)) == acct_root

    # 7. WOTS-BLAKE3-256 sign / verify roundtrip + forgery resistance
    _, pks, pk_leaf = wots_keygen(424242)
    assert pk_leaf == wots_pk_leaf(pks)
    msg = spend_msg_digest(recipient=7, amount=500, nonce=1)
    n0, n1, n2, n3, c0, c1 = wots_msg_nibbles(msg)
    assert all(0 <= d <= 15 for d in (n0, n1, n2, n3, c0))
    assert 0 <= c1 <= 3
    assert c0 + 16 * c1 == (15 - n0) + (15 - n1) + (15 - n2) + (15 - n3)
    sig = wots_sign(424242, msg)
    assert len(sig) == 6
    assert len(flatten_proof(sig)) == 48
    assert wots_pubkey_from_sig(sig, msg) == pk_leaf
    other_msg = spend_msg_digest(recipient=7, amount=501, nonce=1)
    assert wots_pubkey_from_sig(sig, other_msg) != pk_leaf
    reset_msg = spend_msg_digest(recipient=0, amount=800, nonce=1, tag=1)
    assert reset_msg != spend_msg_digest(recipient=0, amount=800, nonce=1, tag=0)
    reset_sig = wots_sign(424242, reset_msg)
    assert wots_pubkey_from_sig(reset_sig, reset_msg) == pk_leaf


def _format_digest(d: Digest8, as_hex: bool) -> str:
    if as_hex:
        return digest8_to_hex(d)
    return json.dumps(list(d))


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Pure-Python BLAKE3-256 reference and smart-contract witness helper"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("self-test", help="Run BLAKE3-256 and smart-contract witness self-tests")

    p_hash = sub.add_parser("hash", help="Compute standard BLAKE3-256 hash")
    p_hash.add_argument(
        "data",
        nargs="?",
        default=None,
        help="Input string (UTF-8 by default, or hex with --hex-in; stdin if omitted)",
    )
    p_hash.add_argument("--hex-in", action="store_true", help="Interpret `data` as hex bytes")
    p_hash.add_argument("--file", default=None, help="Read raw input bytes from file path")
    p_hash.add_argument(
        "--words",
        action="store_true",
        help="Output JSON array of 8 little-endian uint32 words instead of hex",
    )

    p_leaf = sub.add_parser("leaf33", help="Compute hash_leaf33(d) = BLAKE3(0x00 || d)")
    p_leaf.add_argument("d", help="Digest8 as 64-char hex or 8 comma-separated uint32s")
    p_leaf.add_argument("--hex", action="store_true", help="Output 64-char hex instead of JSON words")

    p_node = sub.add_parser("node65", help="Compute hash_node65(l, r) = BLAKE3(0x01 || l || r)")
    p_node.add_argument("left", help="Left Digest8 (64-char hex or 8 comma-separated uint32s)")
    p_node.add_argument("right", help="Right Digest8 (64-char hex or 8 comma-separated uint32s)")
    p_node.add_argument("--hex", action="store_true", help="Output 64-char hex instead of JSON words")

    p_e1 = sub.add_parser("commit-e1", help="Compute hash_commit_e1(salt, val) = BLAKE3(0xE1 || salt || val)")
    p_e1.add_argument("salt", help="Salt Digest8 (64-char hex or 8 comma-separated uint32s)")
    p_e1.add_argument("val", help="Value Digest8 (64-char hex or 8 comma-separated uint32s)")
    p_e1.add_argument("--hex", action="store_true", help="Output 64-char hex instead of JSON words")

    p_bid = sub.add_parser("bid-commit", help="Compute bid_commit(slot, bid, salt)")
    p_bid.add_argument("slot", type=int)
    p_bid.add_argument("bid", type=int)
    p_bid.add_argument("salt", type=int)
    p_bid.add_argument("--hex", action="store_true", help="Output 64-char hex instead of JSON words")

    p_acct = sub.add_parser("account-leaf", help="Compute account_leaf(acct_id, balance)")
    p_acct.add_argument("acct_id", type=int)
    p_acct.add_argument("balance", type=int)
    p_acct.add_argument("--hex", action="store_true", help="Output 64-char hex instead of JSON words")

    p_kg = sub.add_parser("wots-keygen", help="Derive WOTS-BLAKE3-256 public key leaf from seed")
    p_kg.add_argument("seed", type=int)
    p_kg.add_argument("--hex", action="store_true", help="Output 64-char hex instead of JSON words")

    args = parser.parse_args(list(argv))

    if args.cmd == "self-test":
        run_self_test()
        print("blake3_ref.py self-test: PASS")
        return 0
    if args.cmd == "hash":
        if args.file is not None:
            with open(args.file, "rb") as fh:
                raw = fh.read()
        elif args.data is not None:
            raw = bytes.fromhex(args.data) if args.hex_in else args.data.encode("utf-8")
        else:
            raw = sys.stdin.buffer.read()
        d = blake3_words(raw)
        print(json.dumps(list(d)) if args.words else digest8_to_hex(d))
        return 0
    if args.cmd == "leaf33":
        d = hash_leaf33(parse_digest8(args.d))
        print(_format_digest(d, args.hex))
        return 0
    if args.cmd == "node65":
        d = hash_node65(parse_digest8(args.left), parse_digest8(args.right))
        print(_format_digest(d, args.hex))
        return 0
    if args.cmd == "commit-e1":
        d = hash_commit_e1(parse_digest8(args.salt), parse_digest8(args.val))
        print(_format_digest(d, args.hex))
        return 0
    if args.cmd == "bid-commit":
        d = bid_commit(args.slot, args.bid, args.salt)
        print(_format_digest(d, args.hex))
        return 0
    if args.cmd == "account-leaf":
        d = account_leaf(args.acct_id, args.balance)
        print(_format_digest(d, args.hex))
        return 0
    if args.cmd == "wots-keygen":
        _, _, leaf = wots_keygen(args.seed)
        print(_format_digest(leaf, args.hex))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
