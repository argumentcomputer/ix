#!/usr/bin/env python3
"""Auditable, zero-dependency Rung-1 AST extractor for IxCC Kernel Bootstrap Ladder 3.

Reads `IxCC.Bootstrap.A1Compiler.a1ElfBytes` (a pure-constructor `ByteTree` /
`ByteList` / `SByte` / `Nib` term) directly from either:
  1. A compiled Ixon v5 `.ixe` environment (`0xE4`/`0xE5` envelope, verified by `ixck check`), OR
  2. A `lean4export` 3.1.0 NDJSON environment export.

Zero external dependencies (Python 3 standard library only), fail-closed on any
malformed input or unexpected AST node.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import stat
import sys
from typing import Any, Dict, List, Tuple

DEFAULT_CONST = "IxCC.Bootstrap.A1Compiler.a1ElfBytes"

NIB_VALUE: Dict[str, int] = {
    f"x{h}": i for i, h in enumerate("0123456789ABCDEF")
}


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


def decode_ixon_defn_constant(body: bytes, addr_len: int) -> Tuple[Any, List[Any], List[bytes]]:
    """Decode an Ixon v5 `Constant` whose info is a `.defn` and return (value_expr, sharing, refs)."""
    r = Reader(body)
    flag, variant = r.tag_n(4)
    # Constant.FLAG = 0xD, CONST_DEFN = 0
    if flag != 0xD or variant != 0:
        raise ValueError(f"target constant is not an Ixon defn (flag=0x{flag:x}, variant={variant})")
    dflags = r.u8()
    hi = dflags >> 4
    if hi & 8:
        r.u8()  # DefAsserts extension byte
    _lvls = r.tag0()
    _typ = decode_ixon_expr(r)
    val_expr = decode_ixon_expr(r)

    n_sharing = r.tag0()
    sharing = [decode_ixon_expr(r) for _ in range(n_sharing)]
    n_refs = r.tag0()
    refs = [r.addr(addr_len) for _ in range(n_refs)]
    return val_expr, sharing, refs


def parse_ixe_v5(data: bytes, addr_len: int) -> Tuple[Dict[bytes, bytes], Dict[str, bytes], Dict[bytes, str]]:
    """Parse an Ixon v5 `.ixe` envelope (`0xE4`/`0xE5`, 64 B `B2M16` or 32 B legacy BLAKE3), returning:
      - consts:       addr -> raw Constant bytes
      - name_to_addr: dotted Lean name -> const addr
      - addr_to_name: const addr -> dotted Lean name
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
        const_order.append(addr)
        consts[addr] = body

    # §3 anon_hints
    n_hints = r.tag0()
    for _ in range(n_hints):
        _delta = r.tag0()
        _hint = r.tag0()

    # §4 Names
    n_names = r.tag0()
    name_by_addr: Dict[bytes, str] = {}
    name_arr: List[str] = []
    for _ in range(n_names):
        naddr = r.addr(addr_len)
        ntag = r.u8()
        if ntag == 0:
            full = ""
        elif ntag == 1:
            paddr = r.addr(addr_len)
            slen = r.tag0()
            comp = r.take(slen).decode("utf-8")
            parent = name_by_addr.get(paddr, "")
            full = f"{parent}.{comp}" if parent else comp
        elif ntag == 2:
            paddr = r.addr(addr_len)
            nlen = r.tag0()
            num = int.from_bytes(r.take(nlen), "little")
            parent = name_by_addr.get(paddr, "")
            full = f"{parent}.{num}" if parent else str(num)
        else:
            raise ValueError(f"invalid §4 name tag {ntag}")
        name_by_addr[naddr] = full
        name_arr.append(full)

    # §5 Named
    n_named = r.tag0()
    name_to_addr: Dict[str, bytes] = {}
    addr_to_name: Dict[bytes, str] = {}
    for _ in range(n_named):
        name_idx = r.tag0()
        const_rank = r.tag0()
        _opt_hint = r.tag0()
        meta_len = r.tag0()
        r.skip(meta_len)
        nm = name_arr[name_idx]
        caddr = const_order[const_rank]
        name_to_addr[nm] = caddr
        # Preserve canonical/Bootstrap constructor name for reverse lookup
        if caddr not in addr_to_name or nm.startswith("IxCC.Bootstrap."):
            addr_to_name[caddr] = nm

    return consts, name_to_addr, addr_to_name


def extract_from_ixe(data: bytes, const_name: str, addr_len: int | None = None) -> Tuple[bytes, int]:
    candidates = [addr_len] if addr_len is not None else [64, 32]
    last_err: Exception | None = None
    for alen in candidates:
        try:
            consts, name_to_addr, addr_to_name = parse_ixe_v5(data, alen)
            if const_name not in name_to_addr:
                raise KeyError(f"constant {const_name!r} not found in .ixe (§5 named table)")
            caddr = name_to_addr[const_name]
            val_expr, sharing, refs = decode_ixon_defn_constant(consts[caddr], alen)

            # Resolve exact content addresses of the ByteCarrier constructors directly from §5
            # so alpha-equivalent enums (e.g., 16-ctor `Nib` vs 16-ctor `Reg4`) never collide!
            canonical_by_addr: Dict[bytes, str] = {}
            for cname in (
                "IxCC.Bootstrap.ByteTree.empty",
                "IxCC.Bootstrap.ByteTree.leaf",
                "IxCC.Bootstrap.ByteTree.node",
                "IxCC.Bootstrap.ByteList.nil",
                "IxCC.Bootstrap.ByteList.cons",
                "IxCC.Bootstrap.SByte.mk",
            ):
                if cname in name_to_addr:
                    canonical_by_addr[name_to_addr[cname]] = cname
            for h in "0123456789ABCDEF":
                cname = f"IxCC.Bootstrap.Nib.x{h}"
                if cname in name_to_addr:
                    canonical_by_addr[name_to_addr[cname]] = cname

            def resolve(e: Any) -> Any:
                while isinstance(e, tuple) and e[0] == "share":
                    e = sharing[e[1]]
                return e

            def head_and_args(e: Any) -> Tuple[str, List[Any]]:
                args: List[Any] = []
                cur = resolve(e)
                while isinstance(cur, tuple) and cur[0] == "app":
                    args = list(cur[2]) + args
                    cur = resolve(cur[1])
                if not (isinstance(cur, tuple) and cur[0] == "ref"):
                    raise ValueError(f"expected constructor ref, got {cur!r}")
                ref_addr = refs[cur[1]]
                ref_name = canonical_by_addr.get(ref_addr) or addr_to_name.get(ref_addr)
                if ref_name is None:
                    raise ValueError(f"unresolved ref address {ref_addr.hex()[:16]}...")
                return ref_name, args

            return walk_byte_carrier(val_expr, head_and_args), alen
        except Exception as exc:
            last_err = exc
    assert last_err is not None
    raise last_err


# ---------------------------------------------------------------------------
# `lean4export` 3.1.0 NDJSON reader (mirrors Ix/LeanExport.lean)
# ---------------------------------------------------------------------------

def extract_from_lean4export(raw_text: str, const_name: str) -> bytes:
    names: List[str] = [""]
    exprs: List[Any] = []
    target_val_idx: int | None = None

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
                pre = names[obj["str"]["pre"]]
                comp = obj["str"]["str"]
                names.append(f"{pre}.{comp}" if pre else comp)
            elif "num" in obj:
                pre = names[obj["num"]["pre"]]
                num = obj["num"]["i"]
                names.append(f"{pre}.{num}" if pre else str(num))
            else:
                raise ValueError(f"line {line_no}: unknown name record")
        elif "ie" in obj:
            idx = obj["ie"]
            if idx != len(exprs):
                raise ValueError(f"line {line_no}: expr index {idx} != {len(exprs)}")
            if "const" in obj:
                exprs.append(("const", names[obj["const"]["name"]]))
            elif "app" in obj:
                exprs.append(("app", obj["app"]["fn"], obj["app"]["arg"]))
            elif "mdata" in obj:
                exprs.append(("mdata", obj["mdata"]["expr"]))
            else:
                exprs.append(("other",))
        elif "def" in obj:
            d = obj["def"]
            if names[d["name"]] == const_name:
                target_val_idx = d["value"]

    if target_val_idx is None:
        raise KeyError(f"definition {const_name!r} not found in lean4export NDJSON")

    def head_and_args(e_idx: int) -> Tuple[str, List[int]]:
        args: List[int] = []
        cur = e_idx
        while True:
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
                raise ValueError(f"expected const/app in byte carrier AST, got {node!r}")

    return walk_byte_carrier(target_val_idx, head_and_args)


# ---------------------------------------------------------------------------
# Pure constructor walker (`ByteTree` / `ByteList` / `SByte` / `Nib`)
# ---------------------------------------------------------------------------

def walk_byte_carrier(root: Any, head_and_args: Any) -> bytes:
    """Iteratively extract raw ELF bytes from `ByteTree` or `ByteList` constructor AST."""
    out = bytearray()

    def decode_nib(node: Any) -> int:
        nm, args = head_and_args(node)
        if args:
            raise ValueError(f"Nib constructor {nm!r} unexpectedly has {len(args)} args")
        leaf = nm.rsplit(".", 1)[-1]
        if leaf not in NIB_VALUE:
            raise ValueError(f"unexpected Nib constructor {nm!r}")
        return NIB_VALUE[leaf]

    def decode_sbyte(node: Any) -> int:
        nm, args = head_and_args(node)
        if not nm.endswith(".SByte.mk") or len(args) != 2:
            raise ValueError(f"expected SByte.mk(hi, lo), got {nm!r} ({len(args)} args)")
        hi = decode_nib(args[0])
        lo = decode_nib(args[1])
        return (hi << 4) | lo

    def drain_bytelist(node: Any) -> None:
        cur = node
        while True:
            nm, args = head_and_args(cur)
            if nm.endswith(".ByteList.nil") and len(args) == 0:
                return
            if nm.endswith(".ByteList.cons") and len(args) == 2:
                out.append(decode_sbyte(args[0]))
                cur = args[1]
            else:
                raise ValueError(f"expected ByteList.nil/cons, got {nm!r} ({len(args)} args)")

    # Explicit stack for `ByteTree` (supports both `ByteTree` and flat `ByteList` roots)
    stack: List[Any] = [root]
    while stack:
        cur = stack.pop()
        nm, args = head_and_args(cur)
        if nm.endswith(".ByteTree.empty") and len(args) == 0:
            continue
        if nm.endswith(".ByteTree.leaf") and len(args) == 1:
            drain_bytelist(args[0])
        elif nm.endswith(".ByteTree.node") and len(args) == 2:
            stack.append(args[1])
            stack.append(args[0])
        elif nm.endswith(".ByteList.nil") or nm.endswith(".ByteList.cons"):
            drain_bytelist(cur)
        else:
            raise ValueError(f"expected ByteTree/ByteList constructor, got {nm!r} ({len(args)} args)")

    return bytes(out)


def main(argv: List[str]) -> int:
    ap = argparse.ArgumentParser(
        description="Extract Rung-1 static ELF64 bytes directly from a compiled .ixe or lean4export AST."
    )
    ap.add_argument("input", help="Path to compiled .ixe or lean4export 3.1.0 NDJSON file")
    ap.add_argument("output", help="Destination path for extracted ELF64 binary")
    ap.add_argument(
        "--const",
        default=DEFAULT_CONST,
        help=f"Target Lean constant name (default: {DEFAULT_CONST})",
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
    args = ap.parse_args(argv)

    with open(args.input, "rb") as f:
        raw = f.read()

    if not raw:
        raise ValueError("input file is empty")

    # Auto-detect format: lean4export NDJSON starts with '{' (after optional whitespace)
    stripped = raw.lstrip()
    if stripped.startswith(b"{"):
        fmt = "lean4export"
        elf_bytes = extract_from_lean4export(raw.decode("utf-8"), args.const)
    else:
        elf_bytes, alen = extract_from_ixe(raw, args.const, args.addr_size)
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
        print(f"extracted {len(elf_bytes)} bytes ({fmt}, const={args.const}, sha256={digest}) -> {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
