#!/usr/bin/env python3
"""Auditable, zero-dependency, theorem-anchored Rung-1 AST extractor for IxCC Ladder 3.

Extracts the exact `ByteTree` RHS of the kernel-verified `Eq.refl` theorem
`IxCC.Bootstrap.a1_elf_eq : B0Elf.emitStaticElf A1Compiler.a1Prog = <rhs>` directly
from either:
  1. A compiled Ixon v5 `.ixe` environment (`0xE4`/`0xE5` envelope, verified by `ixck check`), OR
  2. A `lean4export` 3.1.0 NDJSON environment export (verified by independent Lean kernels).

Security invariants (fail-closed):
  - All Lean `Name`s are represented strictly as structured component tuples
    (e.g. `(("str", "IxCC"), ("str", "Bootstrap"), ("str", "a1_elf_eq"))`), NEVER
    `"."`-joined strings — preventing guillemet-escaped identifier collisions such as
    `` `«IxCC.Bootstrap.A1Compiler.a1ElfBytes» ``.
  - Duplicate structured names in `§4`/`§5` or `lean4export` declarations are rejected.
  - Extraction is anchored strictly to the kernel-verified theorem's type AST
    `Eq IxCC.Bootstrap.ByteTree (IxCC.Bootstrap.B0Elf.emitStaticElf IxCC.Bootstrap.A1Compiler.a1Prog) <rhs>`.
    In `.ixe` v5, `<rhs>` is resolved directly by its `§2` content address (`refs[idx]`),
    eliminating trust in `§5 Named` for the extracted constant.
  - `.ixe` parsing consumes `§6 Comms` and optional `§7 circuit_meta` and asserts
    `r.pos == r.end` (zero trailing garbage bytes).

Zero external dependencies (Python 3 standard library only).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import stat
import sys
from typing import Any, Dict, List, Set, Tuple

NameComp = Tuple[str, str | int]
LeanName = Tuple[NameComp, ...]


def mk_str_name(*parts: str) -> LeanName:
    return tuple(("str", p) for p in parts)


def parse_dotted_name(dotted: str) -> LeanName:
    parts = dotted.split(".")
    if not dotted or any(p == "" for p in parts):
        raise ValueError(f"invalid dotted Lean name: {dotted!r}")
    return tuple(("str", p) for p in parts)


def fmt_name(nm: LeanName) -> str:
    if not nm:
        return "<anonymous>"
    out: List[str] = []
    for kind, val in nm:
        if kind == "str":
            s = str(val)
            out.append(f"«{s}»" if ("." in s or not s) else s)
        else:
            out.append(str(val))
    return ".".join(out)


DEFAULT_THEOREM_STR = "IxCC.Bootstrap.a1_elf_eq"
DEFAULT_THEOREM: LeanName = mk_str_name("IxCC", "Bootstrap", "a1_elf_eq")

EQ_NAME: LeanName = mk_str_name("Eq")
BYTETREE_NAME: LeanName = mk_str_name("IxCC", "Bootstrap", "ByteTree")
EMIT_STATIC_ELF_NAME: LeanName = mk_str_name("IxCC", "Bootstrap", "B0Elf", "emitStaticElf")
A1_PROG_NAME: LeanName = mk_str_name("IxCC", "Bootstrap", "A1Compiler", "a1Prog")

BT_EMPTY: LeanName = mk_str_name("IxCC", "Bootstrap", "ByteTree", "empty")
BT_LEAF: LeanName = mk_str_name("IxCC", "Bootstrap", "ByteTree", "leaf")
BT_NODE: LeanName = mk_str_name("IxCC", "Bootstrap", "ByteTree", "node")
BL_NIL: LeanName = mk_str_name("IxCC", "Bootstrap", "ByteList", "nil")
BL_CONS: LeanName = mk_str_name("IxCC", "Bootstrap", "ByteList", "cons")
SB_MK: LeanName = mk_str_name("IxCC", "Bootstrap", "SByte", "mk")

NIB_BY_NAME: Dict[LeanName, int] = {
    mk_str_name("IxCC", "Bootstrap", "Nib", f"x{h}"): i
    for i, h in enumerate("0123456789ABCDEF")
}

CARRIER_CTOR_NAMES: Tuple[LeanName, ...] = (
    BT_EMPTY,
    BT_LEAF,
    BT_NODE,
    BL_NIL,
    BL_CONS,
    SB_MK,
    *NIB_BY_NAME.keys(),
)


# ---------------------------------------------------------------------------
# Ixon v5 TagN + `.ixe` binary reader (mirrors IxCK/Ixon/Codec.lean & Ix/Ixon.lean)
# ---------------------------------------------------------------------------

class Reader:
    __slots__ = ("buf", "pos", "end")

    def __init__(self, buf: bytes, pos: int = 0, end: int | None = None) -> None:
        self.buf = buf
        self.pos = pos
        self.end = len(buf) if end is None else end

    def u8(self) -> int:
        if self.pos >= self.end:
            raise ValueError(f"unexpected EOF at offset {self.pos}")
        b = self.buf[self.pos]
        self.pos += 1
        return b

    def take(self, n: int) -> bytes:
        if n < 0 or self.pos + n > self.end:
            raise ValueError(f"EOF: need {n} bytes at {self.pos} (end={self.end})")
        out = self.buf[self.pos : self.pos + n]
        self.pos += n
        return out

    def skip(self, n: int) -> None:
        if n < 0 or self.pos + n > self.end:
            raise ValueError(f"EOF: skip {n} bytes at {self.pos} (end={self.end})")
        self.pos += n

    def addr(self, addr_len: int) -> bytes:
        return self.take(addr_len)

    def u_le(self, n: int) -> int:
        return int.from_bytes(self.take(n), "little")

    def tag_n(self, f: int) -> Tuple[int, int]:
        b = self.u8()
        shift = 8 - f
        flag = b >> shift
        p = b & ((1 << shift) - 1)
        lead = 1 << (shift - 1)
        mbit = 1 << (shift - 2)
        end1 = lead
        end2 = end1 + (1 << (shift - 2 + 8))
        end3 = end2 + (1 << 16)
        end4 = end3 + (1 << 24)
        end5 = end4 + (1 << 32)
        if p < lead:
            return flag, p
        rem = p - lead
        if rem < mbit:
            lo = self.u8()
            return flag, end1 + (rem << 8) + lo
        code = rem - mbit
        if code == 0:
            return flag, end2 + self.u_le(2)
        if code == 1:
            return flag, end3 + self.u_le(3)
        if code == 2:
            return flag, end4 + self.u_le(4)
        if code == 3:
            val = end5 + self.u_le(8)
            if val >= (1 << 64):
                raise ValueError("TagN value exceeds u64")
            return flag, val
        raise ValueError(f"invalid TagN code {code} (f={f})")

    def tag0(self) -> int:
        _, v = self.tag_n(0)
        return v


def decode_ixon_expr(r: Reader) -> Any:
    """Decode one canonical Ixon v5 `Expr` into a lightweight tuple AST."""
    flag, val = r.tag_n(4)
    if flag == 0x0:
        return ("sort", val)
    if flag == 0x1:
        return ("var", val)
    if flag == 0x2:  # REF
        ref_idx = r.tag0()
        for _ in range(val):
            r.tag0()
        return ("ref", ref_idx)
    if flag == 0x3:  # REC
        rec_idx = r.tag0()
        for _ in range(val):
            r.tag0()
        return ("rec", rec_idx)
    if flag == 0x4:  # PRJ
        type_ref_idx = r.tag0()
        inner = decode_ixon_expr(r)
        return ("prj", type_ref_idx, val, inner)
    if flag == 0x5:
        return ("str", val)
    if flag == 0x6:
        return ("nat", val)
    if flag == 0x7:  # APP telescope
        if val == 0:
            raise ValueError("empty Ixon app spine")
        base = decode_ixon_expr(r)
        args = [decode_ixon_expr(r) for _ in range(val)]
        return ("app", base, args)
    if flag == 0x8:  # LAM telescope
        binders = [decode_ixon_expr(r) for _ in range(val)]
        body = decode_ixon_expr(r)
        return ("lam", binders, body)
    if flag == 0x9:  # ALL telescope
        binders = [decode_ixon_expr(r) for _ in range(val)]
        body = decode_ixon_expr(r)
        return ("all", binders, body)
    if flag == 0xA:  # LET
        ty = decode_ixon_expr(r)
        v = decode_ixon_expr(r)
        body = decode_ixon_expr(r)
        return ("let", ty, v, body)
    if flag == 0xB:  # SHARE
        return ("share", val)
    raise ValueError(f"invalid Ixon Expr flag 0x{flag:x}")


def decode_ixon_defn_constant(
    body: bytes, addr_len: int
) -> Tuple[int, int, int, Any, Any, List[Any], List[bytes]]:
    """Decode an Ixon v5 `Constant` whose info is a `.defn` (defn/opaq/thm).

    Returns `(kind, safety, lvls, typ_expr, val_expr, sharing, refs)` where:
      - `kind`:   0 = defn, 1 = opaq, 2 = thm
      - `safety`: 0 = unsaf, 1 = safe, 2 = part
    """
    r = Reader(body)
    flag, variant = r.tag_n(4)
    # Constant.FLAG = 0xD, CONST_DEFN = 0
    if flag != 0xD or variant != 0:
        raise ValueError(
            f"target constant is not an Ixon defn/thm (flag=0x{flag:x}, variant={variant})"
        )
    dflags = r.u8()
    lo = dflags & 0x0F
    kind = (lo >> 2) & 0x03
    safety = lo & 0x03
    if kind > 2 or safety > 2:
        raise ValueError(f"invalid Ixon definition kind/safety flags 0x{dflags:02x}")
    hi = dflags >> 4
    if hi & 8:
        r.u8()  # DefAsserts extension byte
    lvls = r.tag0()
    typ_expr = decode_ixon_expr(r)
    val_expr = decode_ixon_expr(r)

    n_sharing = r.tag0()
    sharing = [decode_ixon_expr(r) for _ in range(n_sharing)]
    n_refs = r.tag0()
    refs = [r.addr(addr_len) for _ in range(n_refs)]
    return kind, safety, lvls, typ_expr, val_expr, sharing, refs


def parse_ixe_v5(
    data: bytes, addr_len: int
) -> Tuple[Dict[bytes, bytes], Dict[LeanName, bytes]]:
    """Parse an Ixon v5 `.ixe` envelope (`0xE4`/`0xE5`, 64 B `B2M16` or 32 B legacy).

    Enforces structured `LeanName` tuples (no dotted string flattening), fail-closed
    duplicate rejection in `§2`/`§4`/`§5`, and exact EOF (`r.pos == r.end`) after `§6`/`§7`.
    """
    r = Reader(data)
    flag, version = r.tag_n(4)
    if flag != 0xE or version not in (4, 5):
        raise ValueError(f"unsupported .ixe header (flag=0x{flag:x}, version={version})")
    _stored_root = r.addr(addr_len)
    main_tag = r.u8()
    if main_tag == 1:
        r.addr(addr_len)
    elif main_tag != 0:
        raise ValueError(f"invalid main tag {main_tag}")
    n_assump = r.tag0()
    r.skip(n_assump * addr_len)
    if version == 5:
        _rb_addr = r.addr(addr_len)
        rb_len = r.tag0()
        r.skip(rb_len)

    # §1 Blobs
    n_blobs = r.tag0()
    for _ in range(n_blobs):
        r.skip(addr_len)
        blen = r.tag0()
        r.skip(blen)

    # §2 Consts
    n_consts = r.tag0()
    const_order: List[bytes] = []
    consts: Dict[bytes, bytes] = {}
    for _ in range(n_consts):
        addr = r.addr(addr_len)
        clen = r.tag0()
        body = r.take(clen)
        if addr in consts:
            raise ValueError(f"duplicate §2 constant address {addr.hex()[:16]}...")
        const_order.append(addr)
        consts[addr] = body

    # §3 anon_hints
    n_hints = r.tag0()
    for _ in range(n_hints):
        _delta = r.tag0()
        _hint = r.tag0()

    # §4 Names (strictly structured component tuples, NEVER '.'-joined strings!)
    n_names = r.tag0()
    name_by_addr: Dict[bytes, LeanName] = {}
    name_arr: List[LeanName] = []
    for _ in range(n_names):
        naddr = r.addr(addr_len)
        if naddr in name_by_addr:
            raise ValueError(f"duplicate §4 name address {naddr.hex()[:16]}...")
        ntag = r.u8()
        if ntag == 0:
            full: LeanName = ()
        elif ntag == 1:
            paddr = r.addr(addr_len)
            if paddr not in name_by_addr:
                raise ValueError(f"§4 str name references unknown parent {paddr.hex()[:16]}...")
            slen = r.tag0()
            comp = r.take(slen).decode("utf-8")
            full = name_by_addr[paddr] + (("str", comp),)
        elif ntag == 2:
            paddr = r.addr(addr_len)
            if paddr not in name_by_addr:
                raise ValueError(f"§4 num name references unknown parent {paddr.hex()[:16]}...")
            nlen = r.tag0()
            num = int.from_bytes(r.take(nlen), "little")
            full = name_by_addr[paddr] + (("num", num),)
        else:
            raise ValueError(f"invalid §4 name tag {ntag}")
        name_by_addr[naddr] = full
        name_arr.append(full)

    # §5 Named (fail-closed on duplicate structured LeanName)
    n_named = r.tag0()
    name_to_addr: Dict[LeanName, bytes] = {}
    for _ in range(n_named):
        name_idx = r.tag0()
        const_rank = r.tag0()
        _opt_hint = r.tag0()
        meta_len = r.tag0()
        r.skip(meta_len)
        if name_idx >= len(name_arr):
            raise ValueError(f"§5 name_idx {name_idx} out of range ({len(name_arr)})")
        if const_rank >= len(const_order):
            raise ValueError(f"§5 const_rank {const_rank} out of range ({len(const_order)})")
        nm = name_arr[name_idx]
        caddr = const_order[const_rank]
        if nm in name_to_addr:
            raise ValueError(f"duplicate §5 named entry for {fmt_name(nm)}")
        name_to_addr[nm] = caddr

    # §6 Comms (each entry: addr + secret + payload = 3 * addr_len)
    n_comms = r.tag0()
    r.skip(n_comms * 3 * addr_len)

    # Optional §7 circuit_meta (TagN(4, 0xE, 24) = [0xE8, 0x10] + len + payload)
    if r.pos + 2 <= r.end and r.buf[r.pos] == 0xE8 and r.buf[r.pos + 1] == 0x10:
        flag7, var7 = r.tag_n(4)
        if flag7 != 0xE or var7 != 24:
            raise ValueError(f"invalid §7 circuit_meta header (flag=0x{flag7:x}, var={var7})")
        meta7_len = r.tag0()
        r.skip(meta7_len)

    # Strict EOF assertion (zero trailing garbage bytes)
    if r.pos != r.end:
        raise ValueError(
            f"trailing bytes after final .ixe section: {r.end - r.pos} byte(s) at offset {r.pos}"
        )

    return consts, name_to_addr


def _unwrap_ixon(e: Any, sharing: List[Any]) -> Tuple[Any, List[Any]]:
    args: List[Any] = []
    cur = e
    seen_shares: Set[int] = set()
    while True:
        while isinstance(cur, tuple) and cur[0] == "share":
            sidx = cur[1]
            if sidx in seen_shares or sidx >= len(sharing):
                raise ValueError(f"invalid or cyclic Ixon share index {sidx}")
            seen_shares.add(sidx)
            cur = sharing[sidx]
        if isinstance(cur, tuple) and cur[0] == "app":
            args = list(cur[2]) + args
            cur = cur[1]
            seen_shares.clear()
        else:
            return cur, args


def _require_ixon_ref(
    e: Any,
    sharing: List[Any],
    refs: List[bytes],
    expected_addr: bytes,
    expected_label: str,
) -> List[Any]:
    head, args = _unwrap_ixon(e, sharing)
    if not (isinstance(head, tuple) and head[0] == "ref"):
        raise ValueError(f"expected ref to {expected_label}, got {head!r}")
    ridx = head[1]
    if ridx >= len(refs):
        raise ValueError(f"ref index {ridx} out of bounds for {expected_label}")
    if refs[ridx] != expected_addr:
        raise ValueError(
            f"theorem AST mismatch: expected {expected_label} ({expected_addr.hex()[:16]}...), "
            f"got {refs[ridx].hex()[:16]}..."
        )
    return args


def extract_from_ixe(
    data: bytes, theorem_name: LeanName = DEFAULT_THEOREM, addr_len: int | None = None
) -> Tuple[bytes, int]:
    candidates = [addr_len] if addr_len is not None else [64, 32]
    last_err: Exception | None = None
    for alen in candidates:
        try:
            consts, name_to_addr = parse_ixe_v5(data, alen)
            for req in (theorem_name, EQ_NAME, BYTETREE_NAME, EMIT_STATIC_ELF_NAME, A1_PROG_NAME):
                if req not in name_to_addr:
                    raise KeyError(
                        f"required constant {fmt_name(req)} not found in .ixe (§5 named table)"
                    )

            thm_addr = name_to_addr[theorem_name]
            kind, safety, lvls, thm_typ, _thm_val, thm_sharing, thm_refs = (
                decode_ixon_defn_constant(consts[thm_addr], alen)
            )
            if kind != 2 or safety != 1 or lvls != 0:
                raise ValueError(
                    f"anchor {fmt_name(theorem_name)} must be a safe 0-level theorem "
                    f"(got kind={kind}, safety={safety}, lvls={lvls})"
                )

            # Verify type AST: `Eq ByteTree (B0Elf.emitStaticElf A1Compiler.a1Prog) <rhs>`
            eq_args = _require_ixon_ref(
                thm_typ, thm_sharing, thm_refs, name_to_addr[EQ_NAME], fmt_name(EQ_NAME)
            )
            if len(eq_args) != 3:
                raise ValueError(
                    f"theorem {fmt_name(theorem_name)} Eq head has {len(eq_args)} args (expected 3)"
                )
            ty_args = _require_ixon_ref(
                eq_args[0],
                thm_sharing,
                thm_refs,
                name_to_addr[BYTETREE_NAME],
                fmt_name(BYTETREE_NAME),
            )
            if ty_args:
                raise ValueError("ByteTree type argument unexpectedly applied")
            lhs_args = _require_ixon_ref(
                eq_args[1],
                thm_sharing,
                thm_refs,
                name_to_addr[EMIT_STATIC_ELF_NAME],
                fmt_name(EMIT_STATIC_ELF_NAME),
            )
            if len(lhs_args) != 1:
                raise ValueError(
                    f"emitStaticElf expected 1 argument, got {len(lhs_args)}"
                )
            prog_args = _require_ixon_ref(
                lhs_args[0],
                thm_sharing,
                thm_refs,
                name_to_addr[A1_PROG_NAME],
                fmt_name(A1_PROG_NAME),
            )
            if prog_args:
                raise ValueError("a1Prog unexpectedly applied")

            # Build exact ByteCarrier constructor reverse table from structured names
            carrier_by_addr: Dict[bytes, LeanName] = {}
            for cname in CARRIER_CTOR_NAMES:
                if cname in name_to_addr:
                    caddr = name_to_addr[cname]
                    if caddr in carrier_by_addr and carrier_by_addr[caddr] != cname:
                        raise ValueError(
                            f"ByteCarrier constructor address collision between "
                            f"{fmt_name(carrier_by_addr[caddr])} and {fmt_name(cname)}"
                        )
                    carrier_by_addr[caddr] = cname

            # Extract `<rhs>` directly by §2 ConstRef address (zero §5 lookup for a1ElfBytes!)
            rhs_head, rhs_args = _unwrap_ixon(eq_args[2], thm_sharing)
            if (
                isinstance(rhs_head, tuple)
                and rhs_head[0] == "ref"
                and len(rhs_args) == 0
                and rhs_head[1] < len(thm_refs)
                and thm_refs[rhs_head[1]] not in carrier_by_addr
            ):
                rhs_addr = thm_refs[rhs_head[1]]
                if rhs_addr not in consts:
                    raise ValueError(
                        f"theorem RHS address {rhs_addr.hex()[:16]}... missing from §2 consts"
                    )
                rkind, rsafety, rlvls, _rtyp, rval, rsharing, rrefs = (
                    decode_ixon_defn_constant(consts[rhs_addr], alen)
                )
                if rkind != 0 or rsafety != 1 or rlvls != 0:
                    raise ValueError(
                        f"theorem RHS constant must be a safe 0-level defn "
                        f"(got kind={rkind}, safety={rsafety}, lvls={rlvls})"
                    )
                walk_root = rval
                walk_sharing = rsharing
                walk_refs = rrefs
            else:
                walk_root = eq_args[2]
                walk_sharing = thm_sharing
                walk_refs = thm_refs

            def head_and_args(e: Any) -> Tuple[LeanName, List[Any]]:
                head, args = _unwrap_ixon(e, walk_sharing)
                if not (isinstance(head, tuple) and head[0] == "ref"):
                    raise ValueError(f"expected ByteCarrier constructor ref, got {head!r}")
                ridx = head[1]
                if ridx >= len(walk_refs):
                    raise ValueError(f"ByteCarrier ref index {ridx} out of bounds")
                ref_addr = walk_refs[ridx]
                ref_name = carrier_by_addr.get(ref_addr)
                if ref_name is None:
                    raise ValueError(
                        f"ref address {ref_addr.hex()[:16]}... is not a recognized ByteCarrier constructor"
                    )
                return ref_name, args

            return walk_byte_carrier(walk_root, head_and_args), alen
        except Exception as exc:
            last_err = exc
    assert last_err is not None
    raise last_err


# ---------------------------------------------------------------------------
# `lean4export` 3.1.0 NDJSON reader (mirrors Ix/LeanExport.lean)
# ---------------------------------------------------------------------------

def extract_from_lean4export(
    raw_text: str, theorem_name: LeanName = DEFAULT_THEOREM
) -> bytes:
    names: List[LeanName] = [()]
    exprs: List[Any] = []
    seen_decls: Set[LeanName] = set()
    defs: Dict[LeanName, Dict[str, Any]] = {}
    thms: Dict[LeanName, Dict[str, Any]] = {}

    for line_no, raw_line in enumerate(raw_text.splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        obj = json.loads(line)
        if "in" in obj:
            idx = obj["in"]
            if idx != len(names):
                raise ValueError(f"line {line_no}: name index {idx} != {len(names)}")
            if "str" in obj:
                pre_idx = obj["str"]["pre"]
                comp = obj["str"]["str"]
                if not isinstance(pre_idx, int) or pre_idx < 0 or pre_idx >= len(names):
                    raise ValueError(f"line {line_no}: invalid str parent index {pre_idx}")
                if not isinstance(comp, str):
                    raise ValueError(f"line {line_no}: non-string name component")
                names.append(names[pre_idx] + (("str", comp),))
            elif "num" in obj:
                pre_idx = obj["num"]["pre"]
                num = obj["num"]["i"]
                if not isinstance(pre_idx, int) or pre_idx < 0 or pre_idx >= len(names):
                    raise ValueError(f"line {line_no}: invalid num parent index {pre_idx}")
                if not isinstance(num, int):
                    raise ValueError(f"line {line_no}: non-int num name component")
                names.append(names[pre_idx] + (("num", num),))
            else:
                raise ValueError(f"line {line_no}: unknown name record")
        elif "ie" in obj:
            idx = obj["ie"]
            if idx != len(exprs):
                raise ValueError(f"line {line_no}: expr index {idx} != {len(exprs)}")
            if "const" in obj:
                nm_idx = obj["const"]["name"]
                if not isinstance(nm_idx, int) or nm_idx < 0 or nm_idx >= len(names):
                    raise ValueError(f"line {line_no}: invalid const name index {nm_idx}")
                exprs.append(("const", names[nm_idx]))
            elif "app" in obj:
                fn_i = obj["app"]["fn"]
                arg_i = obj["app"]["arg"]
                if not (0 <= fn_i < len(exprs) and 0 <= arg_i < len(exprs)):
                    raise ValueError(f"line {line_no}: invalid app expr indices ({fn_i}, {arg_i})")
                exprs.append(("app", fn_i, arg_i))
            elif "mdata" in obj:
                inner_i = obj["mdata"]["expr"]
                if not (0 <= inner_i < len(exprs)):
                    raise ValueError(f"line {line_no}: invalid mdata expr index {inner_i}")
                exprs.append(("mdata", inner_i))
            else:
                exprs.append(("other",))
        else:
            def _record_decl_name(tag: str, nm_idx: object) -> LeanName:
                if not isinstance(nm_idx, int) or nm_idx < 0 or nm_idx >= len(names):
                    raise ValueError(f"line {line_no}: invalid {tag} name index {nm_idx}")
                nm = names[nm_idx]
                if nm in seen_decls:
                    raise ValueError(
                        f"line {line_no}: duplicate declaration for structured name {fmt_name(nm)}"
                    )
                seen_decls.add(nm)
                return nm

            if "inductive" in obj:
                ind_rec = obj["inductive"]
                if not isinstance(ind_rec, dict):
                    raise ValueError(f"line {line_no}: malformed inductive record")
                if "name" in ind_rec:
                    _record_decl_name("inductive", ind_rec["name"])
                else:
                    for sub_key in ("types", "ctors", "recs"):
                        for sub in ind_rec.get(sub_key, []):
                            if isinstance(sub, dict) and "name" in sub:
                                _record_decl_name(f"inductive.{sub_key}", sub["name"])
            else:
                for decl_tag in ("def", "thm", "axiom", "opaque", "quot"):
                    if decl_tag in obj:
                        rec = obj[decl_tag]
                        if isinstance(rec, dict) and "name" in rec:
                            nm = _record_decl_name(decl_tag, rec["name"])
                            if decl_tag == "def":
                                defs[nm] = rec
                            elif decl_tag == "thm":
                                thms[nm] = rec
                        break

    if theorem_name not in thms:
        raise KeyError(
            f"anchor theorem {fmt_name(theorem_name)} not found as a `thm` record in lean4export NDJSON"
        )
    thm = thms[theorem_name]
    if thm.get("levelParams", []) != []:
        raise ValueError(f"anchor theorem {fmt_name(theorem_name)} must have 0 levelParams")

    def head_and_args(e_idx: int) -> Tuple[LeanName, List[int]]:
        args: List[int] = []
        cur = e_idx
        while True:
            if cur < 0 or cur >= len(exprs):
                raise ValueError(f"expr index {cur} out of range")
            node = exprs[cur]
            if node[0] == "mdata":
                cur = node[1]
            elif node[0] == "app":
                args.append(node[2])
                cur = node[1]
            elif node[0] == "const":
                args.reverse()
                return node[1], args
            else:
                raise ValueError(f"expected const/app in AST, got {node!r}")

    # Verify type AST: `Eq ByteTree (B0Elf.emitStaticElf A1Compiler.a1Prog) <rhs>`
    eq_head, eq_args = head_and_args(thm["type"])
    if eq_head != EQ_NAME or len(eq_args) != 3:
        raise ValueError(
            f"theorem {fmt_name(theorem_name)} type is not Eq with 3 args "
            f"(got {fmt_name(eq_head)} with {len(eq_args)} args)"
        )
    bt_head, bt_args = head_and_args(eq_args[0])
    if bt_head != BYTETREE_NAME or bt_args:
        raise ValueError(
            f"theorem {fmt_name(theorem_name)} Eq type arg is not {fmt_name(BYTETREE_NAME)} "
            f"(got {fmt_name(bt_head)})"
        )
    lhs_head, lhs_args = head_and_args(eq_args[1])
    if lhs_head != EMIT_STATIC_ELF_NAME or len(lhs_args) != 1:
        raise ValueError(
            f"theorem {fmt_name(theorem_name)} LHS is not {fmt_name(EMIT_STATIC_ELF_NAME)} <prog> "
            f"(got {fmt_name(lhs_head)} with {len(lhs_args)} args)"
        )
    prog_head, prog_args = head_and_args(lhs_args[0])
    if prog_head != A1_PROG_NAME or prog_args:
        raise ValueError(
            f"theorem {fmt_name(theorem_name)} LHS arg is not {fmt_name(A1_PROG_NAME)} "
            f"(got {fmt_name(prog_head)})"
        )

    # Extract `<rhs>` directly from the theorem type's 3rd Eq argument
    rhs_head, rhs_args = head_and_args(eq_args[2])
    if rhs_head in defs and len(rhs_args) == 0:
        rhs_def = defs[rhs_head]
        if rhs_def.get("levelParams", []) != []:
            raise ValueError(f"RHS def {fmt_name(rhs_head)} has non-empty levelParams")
        if rhs_def.get("safety") != "safe":
            raise ValueError(f"RHS def {fmt_name(rhs_head)} is not safe (got {rhs_def.get('safety')!r})")
        root_expr_idx = rhs_def["value"]
    else:
        root_expr_idx = eq_args[2]

    return walk_byte_carrier(root_expr_idx, head_and_args)


# ---------------------------------------------------------------------------
# Pure constructor walker (`ByteTree` / `ByteList` / `SByte` / `Nib`)
# ---------------------------------------------------------------------------

def walk_byte_carrier(root: Any, head_and_args: Any) -> bytes:
    """Iteratively extract raw ELF bytes from `ByteTree` or `ByteList` constructor AST.

    Every constructor head is verified by exact structured `LeanName` tuple equality.
    """
    out = bytearray()

    def decode_nib(node: Any) -> int:
        nm, args = head_and_args(node)
        if args:
            raise ValueError(f"Nib constructor {fmt_name(nm)} unexpectedly has {len(args)} args")
        if nm not in NIB_BY_NAME:
            raise ValueError(f"unexpected Nib constructor {fmt_name(nm)}")
        return NIB_BY_NAME[nm]

    def decode_sbyte(node: Any) -> int:
        nm, args = head_and_args(node)
        if nm != SB_MK or len(args) != 2:
            raise ValueError(f"expected SByte.mk(hi, lo), got {fmt_name(nm)} ({len(args)} args)")
        hi = decode_nib(args[0])
        lo = decode_nib(args[1])
        return (hi << 4) | lo

    def drain_bytelist(node: Any) -> None:
        cur = node
        while True:
            nm, args = head_and_args(cur)
            if nm == BL_NIL and len(args) == 0:
                return
            if nm == BL_CONS and len(args) == 2:
                out.append(decode_sbyte(args[0]))
                cur = args[1]
            else:
                raise ValueError(f"expected ByteList.nil/cons, got {fmt_name(nm)} ({len(args)} args)")

    stack: List[Any] = [root]
    while stack:
        cur = stack.pop()
        nm, args = head_and_args(cur)
        if nm == BT_EMPTY and len(args) == 0:
            continue
        if nm == BT_LEAF and len(args) == 1:
            drain_bytelist(args[0])
        elif nm == BT_NODE and len(args) == 2:
            stack.append(args[1])
            stack.append(args[0])
        elif nm == BL_NIL or nm == BL_CONS:
            drain_bytelist(cur)
        else:
            raise ValueError(
                f"expected ByteTree/ByteList constructor, got {fmt_name(nm)} ({len(args)} args)"
            )

    return bytes(out)


# ---------------------------------------------------------------------------
# Built-in Adversarial Self-Test (`--self-test`)
# ---------------------------------------------------------------------------

def _put_tag_n(f: int, flag: int, val: int) -> bytes:
    shift = 8 - f
    lead = 1 << (shift - 1)
    mbit = 1 << (shift - 2)
    end1 = lead
    end2 = end1 + (1 << (shift - 2 + 8))
    if val < end1:
        return bytes([(flag << shift) | val])
    if val < end2:
        rem = val - end1
        return bytes([(flag << shift) | (lead + (rem >> 8)), rem & 0xFF])
    raise ValueError(f"test encoder does not support TagN value {val}")


def _put_tag0(val: int) -> bytes:
    return _put_tag_n(0, 0, val)


def _encode_ixe_bytelist(payload: bytes, ref_idx: Dict[LeanName, int]) -> bytes:
    def enc_ref(nm: LeanName) -> bytes:
        return _put_tag_n(4, 0x2, 0) + _put_tag0(ref_idx[nm])

    cur = enc_ref(BL_NIL)
    hex_chars = "0123456789ABCDEF"
    for b in reversed(payload):
        hi_nm = mk_str_name("IxCC", "Bootstrap", "Nib", f"x{hex_chars[b >> 4]}")
        lo_nm = mk_str_name("IxCC", "Bootstrap", "Nib", f"x{hex_chars[b & 0xF]}")
        sb = _put_tag_n(4, 0x7, 2) + enc_ref(SB_MK) + enc_ref(hi_nm) + enc_ref(lo_nm)
        cur = _put_tag_n(4, 0x7, 2) + enc_ref(BL_CONS) + sb + cur
    return _put_tag_n(4, 0x7, 1) + enc_ref(BT_LEAF) + cur


def _build_synthetic_ndjson(
    genuine: bytes,
    trojan: bytes,
    *,
    include_theorem: bool = True,
    add_guillemet_collisions: bool = False,
    duplicate_theorem: bool = False,
    tamper_lhs: bool = False,
    guillemet_ctor: bool = False,
) -> str:
    lines: List[str] = [
        json.dumps({"meta": {"format": {"version": "3.1.0"}}})
    ]
    names: List[LeanName] = [()]
    name_idx: Dict[LeanName, int] = {(): 0}

    def add_str(pre: int, s: str) -> int:
        idx = len(names)
        nm = names[pre] + (("str", s),)
        names.append(nm)
        name_idx[nm] = idx
        lines.append(json.dumps({"in": idx, "str": {"pre": pre, "str": s}}))
        return idx

    n_ixcc = add_str(0, "IxCC")
    n_boot = add_str(n_ixcc, "Bootstrap")
    n_a1c = add_str(n_boot, "A1Compiler")
    n_a1_bytes = add_str(n_a1c, "a1ElfBytes")
    n_a1_prog = add_str(n_a1c, "a1Prog")
    n_b0 = add_str(n_boot, "B0Elf")
    n_emit = add_str(n_b0, "emitStaticElf")
    n_other_emit = add_str(n_b0, "otherEmit")
    n_thm = add_str(n_boot, "a1_elf_eq")
    n_eq = add_str(0, "Eq")
    n_eq_refl = add_str(n_eq, "refl")
    n_bt = add_str(n_boot, "ByteTree")
    n_bt_leaf = add_str(n_bt, "leaf")
    n_bl = add_str(n_boot, "ByteList")
    n_bl_nil = add_str(n_bl, "nil")
    n_bl_cons = add_str(n_bl, "cons")
    n_sb = add_str(n_boot, "SByte")
    n_sb_mk = add_str(n_sb, "mk")
    n_nib = add_str(n_boot, "Nib")
    nib_n: Dict[str, int] = {h: add_str(n_nib, f"x{h}") for h in "0123456789ABCDEF"}

    n_guil_bytes = add_str(0, "IxCC.Bootstrap.A1Compiler.a1ElfBytes")
    n_guil_thm = add_str(0, "IxCC.Bootstrap.a1_elf_eq")
    n_guil_sb = add_str(0, "IxCC.Bootstrap.SByte.mk")

    next_e = 0

    def add_const(ni: int) -> int:
        nonlocal next_e
        ei = next_e
        next_e += 1
        lines.append(json.dumps({"ie": ei, "const": {"name": ni, "us": []}}))
        return ei

    def add_app(fn: int, arg: int) -> int:
        nonlocal next_e
        ei = next_e
        next_e += 1
        lines.append(json.dumps({"ie": ei, "app": {"fn": fn, "arg": arg}}))
        return ei

    e_bt = add_const(n_bt)
    e_bt_leaf = add_const(n_bt_leaf)
    e_bl_nil = add_const(n_bl_nil)
    e_bl_cons = add_const(n_bl_cons)
    e_sb_mk = add_const(n_guil_sb if guillemet_ctor else n_sb_mk)
    e_nib = {h: add_const(nib_n[h]) for h in "0123456789ABCDEF"}
    e_eq = add_const(n_eq)
    e_eq_refl = add_const(n_eq_refl)
    e_emit = add_const(n_other_emit if tamper_lhs else n_emit)
    e_prog = add_const(n_a1_prog)
    e_a1_bytes_const = add_const(n_a1_bytes)
    e_guil_bytes_const = add_const(n_guil_bytes)

    def emit_bytes(bs: bytes) -> int:
        cur = e_bl_nil
        hex_chars = "0123456789ABCDEF"
        for b in reversed(bs):
            a1 = add_app(e_sb_mk, e_nib[hex_chars[b >> 4]])
            sb = add_app(a1, e_nib[hex_chars[b & 0xF]])
            c1 = add_app(e_bl_cons, sb)
            cur = add_app(c1, cur)
        return add_app(e_bt_leaf, cur)

    e_gen_val = emit_bytes(genuine)
    lines.append(
        json.dumps(
            {
                "def": {
                    "name": n_a1_bytes,
                    "levelParams": [],
                    "type": e_bt,
                    "value": e_gen_val,
                    "hints": "opaque",
                    "safety": "safe",
                    "all": [n_a1_bytes],
                }
            }
        )
    )

    e_lhs = add_app(e_emit, e_prog)
    e_eq1 = add_app(e_eq, e_bt)
    e_eq2 = add_app(e_eq1, e_lhs)
    e_thm_type = add_app(e_eq2, e_a1_bytes_const)
    e_refl1 = add_app(e_eq_refl, e_bt)
    e_thm_val = add_app(e_refl1, e_a1_bytes_const)

    if include_theorem:
        lines.append(
            json.dumps(
                {
                    "thm": {
                        "name": n_thm,
                        "levelParams": [],
                        "type": e_thm_type,
                        "value": e_thm_val,
                        "all": [n_thm],
                    }
                }
            )
        )

    if add_guillemet_collisions:
        e_troj_val = emit_bytes(trojan)
        # Adversarial 1-component guillemet collision `«IxCC.Bootstrap.A1Compiler.a1ElfBytes»`
        lines.append(
            json.dumps(
                {
                    "def": {
                        "name": n_guil_bytes,
                        "levelParams": [],
                        "type": e_bt,
                        "value": e_troj_val,
                        "hints": "opaque",
                        "safety": "safe",
                        "all": [n_guil_bytes],
                    }
                }
            )
        )
        # Adversarial 1-component guillemet collision `«IxCC.Bootstrap.a1_elf_eq»`
        e_troj_type = add_app(e_eq2, e_guil_bytes_const)
        lines.append(
            json.dumps(
                {
                    "thm": {
                        "name": n_guil_thm,
                        "levelParams": [],
                        "type": e_troj_type,
                        "value": e_thm_val,
                        "all": [n_guil_thm],
                    }
                }
            )
        )

    if duplicate_theorem:
        lines.append(
            json.dumps(
                {
                    "thm": {
                        "name": n_thm,
                        "levelParams": [],
                        "type": e_thm_type,
                        "value": e_thm_val,
                        "all": [n_thm],
                    }
                }
            )
        )

    return "\n".join(lines) + "\n"


def _build_synthetic_ixe(
    genuine: bytes,
    trojan: bytes,
    *,
    include_theorem: bool = True,
    add_guillemet_collisions: bool = False,
    omit_rhs_name_in_s5: bool = False,
    duplicate_s5_name: bool = False,
    trailing_garbage: bytes = b"",
) -> bytes:
    alen = 64

    def haddr(tag: str) -> bytes:
        return hashlib.blake2b(tag.encode("utf-8"), digest_size=alen).digest()

    # Build §2 constants
    stub_body = _put_tag_n(4, 0xD, 0) + bytes([0x01]) + _put_tag0(0) + _put_tag_n(4, 0x0, 0) + _put_tag_n(4, 0x0, 0) + _put_tag0(0) + _put_tag0(0)

    const_entries: List[Tuple[bytes, bytes]] = []
    sym_addr: Dict[LeanName, bytes] = {}
    base_syms: List[LeanName] = [
        EQ_NAME,
        BYTETREE_NAME,
        EMIT_STATIC_ELF_NAME,
        A1_PROG_NAME,
        *CARRIER_CTOR_NAMES,
    ]
    for s in base_syms:
        a = haddr("const:" + fmt_name(s))
        sym_addr[s] = a
        const_entries.append((a, stub_body))

    # Genuine RHS constant in §2 (anonymous content-addressed!)
    carrier_refs = list(CARRIER_CTOR_NAMES)
    carrier_ref_idx = {nm: i for i, nm in enumerate(carrier_refs)}
    gen_expr = _encode_ixe_bytelist(genuine, carrier_ref_idx)
    gen_body = (
        _put_tag_n(4, 0xD, 0)
        + bytes([0x01])  # kind=0 (defn), safety=1 (safe)
        + _put_tag0(0)  # lvls=0
        + _put_tag_n(4, 0x0, 0)  # typ (unused for rhs defn)
        + gen_expr
        + _put_tag0(0)  # n_sharing
        + _put_tag0(len(carrier_refs))
        + b"".join(sym_addr[nm] for nm in carrier_refs)
    )
    gen_addr = haddr("const:genuine_rhs")
    const_entries.append((gen_addr, gen_body))

    # Trojan constant in §2
    troj_expr = _encode_ixe_bytelist(trojan, carrier_ref_idx)
    troj_body = (
        _put_tag_n(4, 0xD, 0)
        + bytes([0x01])
        + _put_tag0(0)
        + _put_tag_n(4, 0x0, 0)
        + troj_expr
        + _put_tag0(0)
        + _put_tag0(len(carrier_refs))
        + b"".join(sym_addr[nm] for nm in carrier_refs)
    )
    troj_addr = haddr("const:trojan_rhs")
    const_entries.append((troj_addr, troj_body))

    # Genuine theorem `IxCC.Bootstrap.a1_elf_eq` in §2
    # refs = [Eq, ByteTree, emitStaticElf, a1Prog, gen_addr]
    def rref(i: int) -> bytes:
        return _put_tag_n(4, 0x2, 0) + _put_tag0(i)

    lhs_e = _put_tag_n(4, 0x7, 1) + rref(2) + rref(3)
    thm_typ_e = _put_tag_n(4, 0x7, 3) + rref(0) + rref(1) + lhs_e + rref(4)
    thm_body = (
        _put_tag_n(4, 0xD, 0)
        + bytes([(2 << 2) | 1])  # kind=2 (thm), safety=1 (safe)
        + _put_tag0(0)
        + thm_typ_e
        + _put_tag_n(4, 0x0, 0)
        + _put_tag0(0)
        + _put_tag0(5)
        + sym_addr[EQ_NAME]
        + sym_addr[BYTETREE_NAME]
        + sym_addr[EMIT_STATIC_ELF_NAME]
        + sym_addr[A1_PROG_NAME]
        + gen_addr
    )
    thm_addr = haddr("const:a1_elf_eq")
    if include_theorem:
        const_entries.append((thm_addr, thm_body))

    # Trojan theorem pointing to troj_addr (to bind under guillemet name)
    troj_thm_body = (
        _put_tag_n(4, 0xD, 0)
        + bytes([(2 << 2) | 1])
        + _put_tag0(0)
        + thm_typ_e
        + _put_tag_n(4, 0x0, 0)
        + _put_tag0(0)
        + _put_tag0(5)
        + sym_addr[EQ_NAME]
        + sym_addr[BYTETREE_NAME]
        + sym_addr[EMIT_STATIC_ELF_NAME]
        + sym_addr[A1_PROG_NAME]
        + troj_addr
    )
    troj_thm_addr = haddr("const:troj_thm")
    if add_guillemet_collisions:
        const_entries.append((troj_thm_addr, troj_thm_body))

    addr_to_rank = {a: i for i, (a, _) in enumerate(const_entries)}

    # Build §4 Names
    s4_names: List[Tuple[bytes, int, bytes, str]] = []  # (addr, tag, parent_addr, comp)
    nm_to_s4_addr: Dict[LeanName, bytes] = {}
    nm_to_s4_idx: Dict[LeanName, int] = {}

    def ensure_name(nm: LeanName) -> int:
        if nm in nm_to_s4_idx:
            return nm_to_s4_idx[nm]
        if nm == ():
            a = haddr("name:<anon>")
            idx = len(s4_names)
            s4_names.append((a, 0, b"", ""))
            nm_to_s4_addr[nm] = a
            nm_to_s4_idx[nm] = idx
            return idx
        parent = nm[:-1]
        ensure_name(parent)
        paddr = nm_to_s4_addr[parent]
        kind, val = nm[-1]
        assert kind == "str"
        a = haddr("name:" + repr(nm))
        idx = len(s4_names)
        s4_names.append((a, 1, paddr, str(val)))
        nm_to_s4_addr[nm] = a
        nm_to_s4_idx[nm] = idx
        return idx

    named_pairs: List[Tuple[LeanName, bytes]] = [(s, sym_addr[s]) for s in base_syms]
    if not omit_rhs_name_in_s5:
        named_pairs.append((mk_str_name("IxCC", "Bootstrap", "A1Compiler", "a1ElfBytes"), gen_addr))
    if include_theorem:
        named_pairs.append((DEFAULT_THEOREM, thm_addr))
    if add_guillemet_collisions:
        named_pairs.append((mk_str_name("IxCC.Bootstrap.A1Compiler.a1ElfBytes"), troj_addr))
        named_pairs.append((mk_str_name("IxCC.Bootstrap.a1_elf_eq"), troj_thm_addr))
    if duplicate_s5_name:
        named_pairs.append((DEFAULT_THEOREM, troj_addr))

    for nm, _ in named_pairs:
        ensure_name(nm)

    # Assemble .ixe v5 buffer
    buf = bytearray()
    buf += _put_tag_n(4, 0xE, 5)  # v5
    buf += haddr("root")
    buf += bytes([0])  # no main
    buf += _put_tag0(0)  # 0 assumptions
    buf += haddr("rb") + _put_tag0(0)  # empty role binding
    buf += _put_tag0(0)  # §1: 0 blobs
    # §2 Consts
    buf += _put_tag0(len(const_entries))
    for a, body in const_entries:
        buf += a + _put_tag0(len(body)) + body
    # §3 anon_hints
    buf += _put_tag0(0)
    # §4 Names
    buf += _put_tag0(len(s4_names))
    for a, tag, paddr, comp in s4_names:
        buf += a + bytes([tag])
        if tag == 1:
            cb = comp.encode("utf-8")
            buf += paddr + _put_tag0(len(cb)) + cb
    # §5 Named
    buf += _put_tag0(len(named_pairs))
    for nm, caddr in named_pairs:
        buf += _put_tag0(nm_to_s4_idx[nm])
        buf += _put_tag0(addr_to_rank[caddr])
        buf += _put_tag0(0)  # opt_hint
        buf += _put_tag0(0)  # meta_len
    # §6 Comms
    buf += _put_tag0(0)
    # Optional trailing garbage for negative test
    buf += trailing_garbage
    return bytes(buf)


def run_self_test() -> int:
    genuine = b"\x7fELF" + bytes(range(60))
    trojan = b"\x7fELF" + bytes([0xDE, 0xAD, 0xBE, 0xEF]) * 15

    # 1. lean4export: guillemet-escaped collisions for BOTH a1ElfBytes and a1_elf_eq
    nd_col = _build_synthetic_ndjson(genuine, trojan, add_guillemet_collisions=True)
    got = extract_from_lean4export(nd_col)
    if got != genuine:
        raise AssertionError(f"lean4export guillemet collision extracted wrong bytes: {got[:8]!r}")

    # 2. .ixe v5: guillemet-escaped collisions AND omitted §5 name for a1ElfBytes (direct §2 RHS!)
    ixe_col = _build_synthetic_ixe(
        genuine, trojan, add_guillemet_collisions=True, omit_rhs_name_in_s5=True
    )
    got_ixe, alen = extract_from_ixe(ixe_col)
    if got_ixe != genuine or alen != 64:
        raise AssertionError(f"ixe guillemet collision extracted wrong bytes (alen={alen})")

    # 3. Unanchored (missing a1_elf_eq theorem) MUST fail closed in both formats
    for label, fn in (
        ("lean4export_unanchored", lambda: extract_from_lean4export(_build_synthetic_ndjson(genuine, trojan, include_theorem=False))),
        ("ixe_unanchored", lambda: extract_from_ixe(_build_synthetic_ixe(genuine, trojan, include_theorem=False))),
        ("lean4export_tampered_lhs", lambda: extract_from_lean4export(_build_synthetic_ndjson(genuine, trojan, tamper_lhs=True))),
        ("lean4export_dup_thm", lambda: extract_from_lean4export(_build_synthetic_ndjson(genuine, trojan, duplicate_theorem=True))),
        ("ixe_dup_s5_name", lambda: extract_from_ixe(_build_synthetic_ixe(genuine, trojan, duplicate_s5_name=True))),
        ("ixe_trailing_garbage", lambda: extract_from_ixe(_build_synthetic_ixe(genuine, trojan, trailing_garbage=b"\x00"))),
        ("lean4export_guillemet_ctor", lambda: extract_from_lean4export(_build_synthetic_ndjson(genuine, trojan, guillemet_ctor=True))),
    ):
        try:
            fn()
        except (ValueError, KeyError):
            pass
        else:
            raise AssertionError(f"self-test {label} unexpectedly succeeded instead of failing closed!")

    print(
        "PASS: extract_rung1.py --self-test (9/9: lean4export & .ixe guillemet-collision immunity, "
        "§2-direct RHS extraction without §5 a1ElfBytes, unanchored/LHS/dup/EOF/ctor fail-closed rejects)"
    )
    return 0


def main(argv: List[str]) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Theorem-anchored Rung-1 static ELF64 extractor from compiled .ixe or "
            "lean4export 3.1.0 NDJSON AST."
        )
    )
    ap.add_argument("input", nargs="?", help="Path to compiled .ixe or lean4export 3.1.0 NDJSON file")
    ap.add_argument("output", nargs="?", help="Destination path for extracted ELF64 binary")
    ap.add_argument(
        "--theorem",
        default=DEFAULT_THEOREM_STR,
        help=f"Anchor theorem name (default: {DEFAULT_THEOREM_STR})",
    )
    ap.add_argument(
        "--chmod-x",
        action="store_true",
        help="Mark the extracted output file executable (0755)",
    )
    ap.add_argument(
        "--addr-size",
        type=int,
        choices=(32, 64),
        default=None,
        help="Override .ixe address byte width (default: auto-detect 64B B2M16 then 32B legacy)",
    )
    ap.add_argument("--quiet", action="store_true", help="Suppress summary line on stdout")
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in adversarial guillemet-collision & fail-closed unit tests and exit",
    )
    args = ap.parse_args(argv)

    if args.self_test:
        return run_self_test()

    if not args.input or not args.output:
        ap.error("input and output paths are required unless --self-test is specified")

    theorem_name = parse_dotted_name(args.theorem)

    with open(args.input, "rb") as f:
        raw = f.read()

    if not raw:
        raise ValueError("input file is empty")

    # Auto-detect format: lean4export NDJSON starts with '{' (after optional whitespace)
    stripped = raw.lstrip()
    if stripped.startswith(b"{"):
        fmt = "lean4export"
        elf_bytes = extract_from_lean4export(raw.decode("utf-8"), theorem_name)
    else:
        elf_bytes, alen = extract_from_ixe(raw, theorem_name, args.addr_size)
        fmt = f"ixe-v5/{alen}B"

    if len(elf_bytes) < 64 or elf_bytes[:4] != b"\x7fELF":
        raise ValueError(
            f"extracted {len(elf_bytes)} bytes do not begin with ELF magic (got {elf_bytes[:4]!r})"
        )

    out_dir = os.path.dirname(os.path.abspath(args.output))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(args.output, "wb") as f:
        f.write(elf_bytes)
    if args.chmod_x:
        os.chmod(args.output, stat.S_IRWXU | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)

    if not args.quiet:
        digest = hashlib.sha256(elf_bytes).hexdigest()
        print(
            f"extracted {len(elf_bytes)} bytes ({fmt}, theorem={fmt_name(theorem_name)}, sha256={digest}) -> {args.output}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
