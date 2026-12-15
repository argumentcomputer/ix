#!/usr/bin/env python3
"""Exact pure-integer Python reference for the pinned Poseidon2-28 sponge,
224-bit Merkle trees (depths 2, 3, 4), Vickrey sealed-bid commitments,
Merkle token account leaves, and Winternitz OTS (WOTS-Poseidon2) PQ signatures.

Every constant, intermediate reduction, packing order, and domain tag matches
`vickrey_auction.ix`, `merkle_token.ix`, and `pq_multisig.ix` bit-for-bit.
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import Sequence

Digest4 = tuple[int, int, int, int]
P2State = tuple[int, int, int, int, int, int, int, int]

# Pinned 28-bit prime: P = 2^28 - 89 (prime, P^2 < 2^56, gcd(3, P - 1) = 1).
P: int = 268435367
P_SQ: int = P * P

# Domain separation tags (pinned across all Stage-2 smart contracts).
DOM_MERKLE_NODE: int = 1
DOM_ACCOUNT_LEAF: int = 2
DOM_BID_COMMIT: int = 3
DOM_WOTS_CHAIN: int = 4
DOM_SPEND_MSG: int = 5
DOM_SIGNER_LEAF: int = 6

ZERO_DIGEST: Digest4 = (0, 0, 0, 0)

EXTERNAL_ROUNDS: tuple[int, ...] = (0, 1, 2, 3, 20, 21, 22, 23)
INTERNAL_ROUNDS: tuple[int, ...] = tuple(range(4, 20))


def pack2(lo: int, hi: int) -> int:
    """Pack two 28-bit lanes (< P) into one < 2^56 Nat: lo + hi * P."""
    if not (0 <= lo < P and 0 <= hi < P):
        raise ValueError(f"pack2 lanes out of range [0, {P}): lo={lo}, hi={hi}")
    return lo + hi * P


def unpack_lo(w: int) -> int:
    """Extract low 28-bit lane from a packed Nat."""
    if w < 0:
        raise ValueError(f"unpack_lo expects non-negative int, got {w}")
    return w % P


def unpack_hi(w: int) -> int:
    """Extract high 28-bit lane from a packed Nat."""
    if w < 0:
        raise ValueError(f"unpack_hi expects non-negative int, got {w}")
    return w // P


def sbox(x: int) -> int:
    """Cubic S-box x^3 mod P (with x < P so every product is < P^2 < 2^56)."""
    x2 = (x * x) % P
    return (x2 * x) % P


def m4(a: int, b: int, c: int, d: int) -> tuple[int, int, int, int]:
    """Poseidon2 4x4 external MDS linear block via pure addition chains."""
    t0 = a + b
    t1 = c + d
    t2 = (b + b) + t1
    t3 = (d + d) + t0
    t4 = ((t1 + t1) + (t1 + t1)) + t3
    t5 = ((t0 + t0) + (t0 + t0)) + t2
    y0 = t3 + t5
    y1 = t5
    y2 = t2 + t4
    y3 = t4
    return (y0, y1, y2, y3)


def ext_mat(s: P2State) -> P2State:
    """Poseidon2 8x8 external linear layer."""
    a0, a1, a2, a3 = m4(s[0], s[1], s[2], s[3])
    b0, b1, b2, b3 = m4(s[4], s[5], s[6], s[7])
    k0 = a0 + b0
    k1 = a1 + b1
    k2 = a2 + b2
    k3 = a3 + b3
    return (
        (a0 + k0) % P,
        (a1 + k1) % P,
        (a2 + k2) % P,
        (a3 + k3) % P,
        (b0 + k0) % P,
        (b1 + k1) % P,
        (b2 + k2) % P,
        (b3 + k3) % P,
    )


def int_mat(s: P2State) -> P2State:
    """Poseidon2 8x8 internal linear layer with diagonal [1, 2, 3, 4, 5, 6, 7, 8]."""
    s0, s1, s2, s3, s4, s5, s6, s7 = s
    total = s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7
    d1 = s1 + s1
    d2 = (s2 + s2) + s2
    d3 = (s3 + s3) + (s3 + s3)
    d4 = ((s4 + s4) + (s4 + s4)) + s4
    d5 = ((s5 + s5) + (s5 + s5)) + (s5 + s5)
    d6 = (((s6 + s6) + (s6 + s6)) + (s6 + s6)) + s6
    d7 = ((s7 + s7) + (s7 + s7)) + ((s7 + s7) + (s7 + s7))
    return (
        (total + s0) % P,
        (total + d1) % P,
        (total + d2) % P,
        (total + d3) % P,
        (total + d4) % P,
        (total + d5) % P,
        (total + d6) % P,
        (total + d7) % P,
    )


def rc(r: int, j: int) -> int:
    """External round constant for round r in {0..3, 20..23}, lane j in {0..7}."""
    return ((r + 1) * 2654435761 + (j + 1) * 2246822519 + 3266489917) % P


def rc_int(r: int) -> int:
    """Internal round constant for round r in {4..19} (added to lane s0)."""
    return ((r + 1) * 2654435761 + 3266489917) % P


def ext_round(s: P2State, r: int) -> P2State:
    """Single external Poseidon2 round."""
    sboxed: P2State = (
        sbox((s[0] + rc(r, 0)) % P),
        sbox((s[1] + rc(r, 1)) % P),
        sbox((s[2] + rc(r, 2)) % P),
        sbox((s[3] + rc(r, 3)) % P),
        sbox((s[4] + rc(r, 4)) % P),
        sbox((s[5] + rc(r, 5)) % P),
        sbox((s[6] + rc(r, 6)) % P),
        sbox((s[7] + rc(r, 7)) % P),
    )
    return ext_mat(sboxed)


def int_round(s: P2State, r: int) -> P2State:
    """Single internal Poseidon2 round."""
    sboxed: P2State = (
        sbox((s[0] + rc_int(r)) % P),
        s[1],
        s[2],
        s[3],
        s[4],
        s[5],
        s[6],
        s[7],
    )
    return int_mat(sboxed)


def p2_perm(s: P2State) -> P2State:
    """Full 24-round Poseidon2-28 permutation (t=8, R_F=8, R_P=16)."""
    st = ext_mat(s)
    for r in (0, 1, 2, 3):
        st = ext_round(st, r)
    for r in range(4, 20):
        st = int_round(st, r)
    for r in (20, 21, 22, 23):
        st = ext_round(st, r)
    return st


def init_state(dom: int) -> P2State:
    """Initialize 8-lane sponge state with domain tag in capacity lane s4."""
    return (0, 0, 0, 0, dom % P, 0, 0, 0)


def absorb2(st: P2State, w0: int, w1: int) -> P2State:
    """Absorb two packed Nat words (4 lanes) into rate lanes s0..s3 and permute."""
    mixed: P2State = (
        (st[0] + unpack_lo(w0)) % P,
        (st[1] + unpack_hi(w0)) % P,
        (st[2] + unpack_lo(w1)) % P,
        (st[3] + unpack_hi(w1)) % P,
        st[4],
        st[5],
        st[6],
        st[7],
    )
    return p2_perm(mixed)


def squeeze4(st: P2State) -> Digest4:
    """Squeeze a 224-bit Digest4 (4 packed < P^2 Nats) using one extra permutation."""
    d0 = pack2(st[0], st[1])
    d1 = pack2(st[2], st[3])
    st2 = p2_perm(st)
    d2 = pack2(st2[0], st2[1])
    d3 = pack2(st2[2], st2[3])
    return (d0, d1, d2, d3)


def hash2(dom: int, w0: int, w1: int) -> Digest4:
    """Domain-separated Poseidon2-28 hash of 2 Nat words."""
    return squeeze4(absorb2(init_state(dom), w0, w1))


def hash4(dom: int, w0: int, w1: int, w2: int, w3: int) -> Digest4:
    """Domain-separated Poseidon2-28 hash of 4 Nat words."""
    return squeeze4(absorb2(absorb2(init_state(dom), w0, w1), w2, w3))


def compress2(dom: int, left: Digest4, right: Digest4) -> Digest4:
    """Domain-separated 2-to-1 compression of two 224-bit Digest4 values."""
    st = absorb2(init_state(dom), left[0], left[1])
    st = absorb2(st, left[2], left[3])
    st = absorb2(st, right[0], right[1])
    st = absorb2(st, right[2], right[3])
    return squeeze4(st)


# ---------------------------------------------------------------------------
# 224-bit Merkle tree helpers (depths 2, 3, 4, or any depth >= 0)
# ---------------------------------------------------------------------------

def merkle_step(bit: int, cur: Digest4, sib: Digest4) -> Digest4:
    """Single bottom-up Merkle step using `bit % 2` (0 = left child, 1 = right child)."""
    if (bit % 2) == 0:
        return compress2(DOM_MERKLE_NODE, cur, sib)
    return compress2(DOM_MERKLE_NODE, sib, cur)


def merkle_root(depth: int, leaves: Sequence[Digest4]) -> Digest4:
    """Compute the 224-bit Poseidon2-28 Merkle root over `2**depth` Digest4 leaves."""
    expected = 1 << depth
    if len(leaves) != expected:
        raise ValueError(f"depth={depth} requires {expected} leaves, got {len(leaves)}")
    level = list(leaves)
    for _ in range(depth):
        level = [
            compress2(DOM_MERKLE_NODE, level[2 * i], level[2 * i + 1])
            for i in range(len(level) // 2)
        ]
    return level[0]


def merkle_proof(depth: int, leaves: Sequence[Digest4], idx: int) -> list[Digest4]:
    """Build the bottom-up sibling path (length `depth`) for leaf `idx`."""
    expected = 1 << depth
    if len(leaves) != expected:
        raise ValueError(f"depth={depth} requires {expected} leaves, got {len(leaves)}")
    if not (0 <= idx < expected):
        raise ValueError(f"leaf index {idx} out of range [0, {expected})")
    level = list(leaves)
    pos = idx
    proof: list[Digest4] = []
    for _ in range(depth):
        sib_pos = pos + 1 if (pos % 2) == 0 else pos - 1
        proof.append(level[sib_pos])
        level = [
            compress2(DOM_MERKLE_NODE, level[2 * i], level[2 * i + 1])
            for i in range(len(level) // 2)
        ]
        pos //= 2
    return proof


def merkle_verify(idx: int, leaf: Digest4, siblings: Sequence[Digest4]) -> Digest4:
    """Recompute the Merkle root from `(idx, leaf, siblings)` bottom-up."""
    cur = leaf
    pos = idx
    for sib in siblings:
        cur = merkle_step(pos, cur, sib)
        pos //= 2
    return cur


def flatten_digest(d: Digest4) -> list[int]:
    return [d[0], d[1], d[2], d[3]]


def flatten_proof(siblings: Sequence[Digest4]) -> list[int]:
    out: list[int] = []
    for s in siblings:
        out.extend(s)
    return out


# ---------------------------------------------------------------------------
# Vickrey sealed-bid auction helpers
# ---------------------------------------------------------------------------

def bid_commit(slot: int, bid: int, salt: int) -> Digest4:
    """Bid commitment for slot in 0..3; unused slot `(bid=0, salt=0)` hashes to ZERO_DIGEST."""
    if bid == 0 and salt == 0:
        return ZERO_DIGEST
    return hash4(DOM_BID_COMMIT, slot, bid, salt, 0)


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

def account_leaf(acct_id: int, balance: int) -> Digest4:
    """224-bit leaf commitment for `(acct_id, balance)` using DOM_ACCOUNT_LEAF = 2."""
    return hash2(DOM_ACCOUNT_LEAF, acct_id, balance)


def account_leaves(balances: Sequence[int]) -> list[Digest4]:
    """Compute depth-3 (8-account) leaves from a list of 8 balances."""
    if len(balances) != 8:
        raise ValueError(f"expected 8 account balances, got {len(balances)}")
    return [account_leaf(i, bal) for i, bal in enumerate(balances)]


# ---------------------------------------------------------------------------
# Winternitz OTS (WOTS-Poseidon2) post-quantum signer helpers
# ---------------------------------------------------------------------------

def wots_step(d: Digest4) -> Digest4:
    """One Winternitz hash-chain step using DOM_WOTS_CHAIN = 4."""
    return hash4(DOM_WOTS_CHAIN, d[0], d[1], d[2], d[3])


def wots_chain(d: Digest4, steps: int) -> Digest4:
    """Apply `wots_step` `steps` times (0 <= steps <= 15)."""
    if not (0 <= steps <= 15):
        raise ValueError(f"wots_chain steps must be in 0..15, got {steps}")
    cur = d
    for _ in range(steps):
        cur = wots_step(cur)
    return cur


def spend_msg_digest(recipient: int, amount: int, nonce: int) -> Digest4:
    """Message digest for a multisig spend using DOM_SPEND_MSG = 5."""
    return hash4(DOM_SPEND_MSG, recipient, amount, nonce, 0)


def wots_msg_nibbles(msg_d: Digest4) -> tuple[int, int, int, int, int, int]:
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


def wots_pk_leaf(pks: Sequence[Digest4]) -> Digest4:
    """Compress 6 chain endpoint public keys into one 224-bit signer leaf (DOM_SIGNER_LEAF = 6)."""
    if len(pks) != 6:
        raise ValueError(f"wots_pk_leaf expects 6 chain public keys, got {len(pks)}")
    left = compress2(DOM_SIGNER_LEAF, pks[0], pks[1])
    mid = compress2(DOM_SIGNER_LEAF, pks[2], pks[3])
    right = compress2(DOM_SIGNER_LEAF, pks[4], pks[5])
    return compress2(DOM_SIGNER_LEAF, left, compress2(DOM_SIGNER_LEAF, mid, right))


def wots_keygen(seed: int) -> tuple[list[Digest4], list[Digest4], Digest4]:
    """Deterministically derive `(sks[0..5], pks[0..5], pk_leaf)` from `seed`."""
    sks = [hash2(DOM_WOTS_CHAIN, seed, j) for j in range(6)]
    pks = [wots_chain(sk, 15) for sk in sks]
    return (sks, pks, wots_pk_leaf(pks))


def wots_sign(seed: int, msg_d: Digest4) -> list[Digest4]:
    """Sign `msg_d` using secret seed `seed`, returning 6 Digest4 chain elements."""
    sks, _, _ = wots_keygen(seed)
    digits = wots_msg_nibbles(msg_d)
    return [wots_chain(sks[j], 15 - digits[j]) for j in range(6)]


def wots_pubkey_from_sig(sig: Sequence[Digest4], msg_d: Digest4) -> Digest4:
    """Reconstruct the 224-bit signer public-key leaf from `(sig[0..5], msg_d)`."""
    if len(sig) != 6:
        raise ValueError(f"wots_pubkey_from_sig expects 6 signature elements, got {len(sig)}")
    digits = wots_msg_nibbles(msg_d)
    pks = [wots_chain(sig[j], digits[j]) for j in range(6)]
    return wots_pk_leaf(pks)


# ---------------------------------------------------------------------------
# Self-test & CLI
# ---------------------------------------------------------------------------

def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def run_self_test() -> None:
    assert _is_prime(P), f"P={P} is not prime"
    assert P == (1 << 28) - 89
    assert P_SQ < (1 << 56)
    assert (P - 1) % 3 != 0

    # Packing roundtrip
    for lo, hi in [(0, 0), (1, 0), (0, 1), (P - 1, P - 1), (123456, 789012)]:
        w = pack2(lo, hi)
        assert w < P_SQ < (1 << 56)
        assert unpack_lo(w) == lo and unpack_hi(w) == hi

    # S-box bijectivity spot-check (x^(3 * d) = x mod P)
    inv3 = pow(3, -1, P - 1)
    for x in (0, 1, 2, 42, 123456789, P - 1):
        y = sbox(x)
        assert pow(y, inv3, P) == x

    # Domain separation
    h1 = hash2(DOM_MERKLE_NODE, 7, 11)
    h2 = hash2(DOM_ACCOUNT_LEAF, 7, 11)
    assert h1 != h2
    assert all(0 <= w < P_SQ for w in h1)

    # Merkle proofs for depths 2, 3, 4
    for depth in (2, 3, 4):
        leaves = [account_leaf(i, 100 + i * 7) for i in range(1 << depth)]
        root = merkle_root(depth, leaves)
        for idx in range(len(leaves)):
            proof = merkle_proof(depth, leaves, idx)
            assert len(proof) == depth
            assert merkle_verify(idx, leaves[idx], proof) == root
            # Tampering with leaf must fail
            bad_leaf = account_leaf(idx, 999999)
            assert merkle_verify(idx, bad_leaf, proof) != root

    # Vickrey auction roundtrip
    bids = [120, 350, 240, 0]
    salts = [11111, 22222, 33333, 0]
    commits = [bid_commit(i, bids[i], salts[i]) for i in range(4)]
    assert commits[3] == ZERO_DIGEST
    assert merkle_root(2, commits) == compress2(
        DOM_MERKLE_NODE,
        compress2(DOM_MERKLE_NODE, commits[0], commits[1]),
        compress2(DOM_MERKLE_NODE, commits[2], commits[3]),
    )
    assert vickrey_settle(bids, 100) == (1, 350, 240, 240)
    assert vickrey_settle([200, 0, 0, 0], 100) == (0, 200, 0, 100)
    assert vickrey_settle([300, 300, 100, 0], 50) == (0, 300, 300, 300)

    # WOTS-Poseidon2 sign / verify roundtrip + forgery resistance
    _, _, pk_leaf = wots_keygen(424242)
    msg = spend_msg_digest(recipient=7, amount=500, nonce=1)
    sig = wots_sign(424242, msg)
    assert wots_pubkey_from_sig(sig, msg) == pk_leaf
    other_msg = spend_msg_digest(recipient=7, amount=501, nonce=1)
    assert wots_pubkey_from_sig(sig, other_msg) != pk_leaf


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description="Poseidon2-28 reference helper")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("self-test", help="Run internal cryptographic self-tests")
    sub.add_parser("dump-constants", help="Dump pinned external/internal round constants as JSON")

    p_h2 = sub.add_parser("hash2", help="Compute hash2(dom, w0, w1)")
    p_h2.add_argument("dom", type=int)
    p_h2.add_argument("w0", type=int)
    p_h2.add_argument("w1", type=int)

    p_h4 = sub.add_parser("hash4", help="Compute hash4(dom, w0, w1, w2, w3)")
    p_h4.add_argument("dom", type=int)
    p_h4.add_argument("w0", type=int)
    p_h4.add_argument("w1", type=int)
    p_h4.add_argument("w2", type=int)
    p_h4.add_argument("w3", type=int)

    p_bid = sub.add_parser("bid-commit", help="Compute bid_commit(slot, bid, salt)")
    p_bid.add_argument("slot", type=int)
    p_bid.add_argument("bid", type=int)
    p_bid.add_argument("salt", type=int)

    p_acct = sub.add_parser("account-leaf", help="Compute account_leaf(acct_id, balance)")
    p_acct.add_argument("acct_id", type=int)
    p_acct.add_argument("balance", type=int)

    p_kg = sub.add_parser("wots-keygen", help="Derive WOTS public key leaf from seed")
    p_kg.add_argument("seed", type=int)

    args = parser.parse_args(list(argv))

    if args.cmd == "self-test":
        run_self_test()
        print("poseidon2.py self-test: PASS")
        return 0
    if args.cmd == "dump-constants":
        out = {
            "P": P,
            "external": {str(r): [rc(r, j) for j in range(8)] for r in EXTERNAL_ROUNDS},
            "internal": {str(r): rc_int(r) for r in INTERNAL_ROUNDS},
        }
        print(json.dumps(out, indent=2))
        return 0
    if args.cmd == "hash2":
        print(json.dumps(list(hash2(args.dom, args.w0, args.w1))))
        return 0
    if args.cmd == "hash4":
        print(json.dumps(list(hash4(args.dom, args.w0, args.w1, args.w2, args.w3))))
        return 0
    if args.cmd == "bid-commit":
        print(json.dumps(list(bid_commit(args.slot, args.bid, args.salt))))
        return 0
    if args.cmd == "account-leaf":
        print(json.dumps(list(account_leaf(args.acct_id, args.balance))))
        return 0
    if args.cmd == "wots-keygen":
        _, _, leaf = wots_keygen(args.seed)
        print(json.dumps(list(leaf)))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
