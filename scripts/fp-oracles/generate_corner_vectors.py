#!/usr/bin/env python3
"""Generate deterministic IEEE-754 / ML FP corner-case oracle vectors.

Covers:
  - F32 & F64 (±0, subnormals, normals, ±Inf, sNaN vs qNaN, canonical qNaN,
    RNE ties, fma(0, Inf, qNaN), exact cancellation, no intermediate overflow)
  - cvttsd2si / cvttss2si boundaries (±0, ±0.999..., ±2^63, ±2^31, ±Inf, NaN)
  - BF16 (canonical qNaN 0x7FC0, rejected sNaN/non-canonical qNaN)
  - FP8 E4M3FN (exhaustive 256 byte values; 0x7F canonical, 0xFF rejected)
  - FP8 E5M2 (exhaustive 256 byte values; 0x7E canonical, sNaN/Inf/non-canon)
  - MX E8M0 (exhaustive 256 byte values; 0xFF NaN)
  - NVFP4 E2M1 (exhaustive 16 nibble values + odd-length high-nibble checks)
  - QuireI32 (INT8 x INT8 -> Int32 exact Z dot products & associativity)
  - QuireI64 (FP8 E4M3FN x FP8 E4M3FN -> Int64 scaled by 2^18 exact Z sums)
  - Out-of-tree hooks for FloatLib §9.2 and softfloat-lean-code (no Lake dep)

Pure Python 3 stdlib only.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import struct
import sys

BIN_MAGIC = b"IXFPORAC"
BIN_VERSION = 1

# Exact canonical +qNaN bit patterns from Ix/TensorBlobV1.lean.
F32_CANON_QNAN = 0x7FC0_0000
F64_CANON_QNAN = 0x7FF8_0000_0000_0000
BF16_CANON_QNAN = 0x7FC0
F16_CANON_QNAN = 0x7E00
E4M3_CANON_QNAN = 0x7F
E5M2_CANON_QNAN = 0x7E


def frac_str(v: Fraction | None) -> str | None:
    if v is None:
        return None
    return f"{v.numerator}/{v.denominator}"


def f32_hex(bits: int) -> str:
    return f"0x{bits & 0xFFFF_FFFF:08x}"


def f64_hex(bits: int) -> str:
    return f"0x{bits & 0xFFFF_FFFF_FFFF_FFFF:016x}"


def f32_classify(w: int) -> str:
    exp = (w >> 23) & 0xFF
    frac = w & 0x7F_FFFF
    if exp == 0xFF:
        if frac == 0:
            return "neg_inf" if (w >> 31) else "pos_inf"
        return "qnan" if (frac & 0x40_0000) else "snan"
    if exp == 0:
        if frac == 0:
            return "neg_zero" if (w >> 31) else "pos_zero"
        return "subnormal"
    return "normal"


def f64_classify(w: int) -> str:
    exp = (w >> 52) & 0x7FF
    frac = w & 0xF_FFFF_FFFF_FFFF
    if exp == 0x7FF:
        if frac == 0:
            return "neg_inf" if (w >> 63) else "pos_inf"
        return "qnan" if (frac & 0x8_0000_0000_0000) else "snan"
    if exp == 0:
        if frac == 0:
            return "neg_zero" if (w >> 63) else "pos_zero"
        return "subnormal"
    return "normal"


def bf16_entry(w: int) -> dict:
    exp = w & 0x7F80
    frac = w & 0x007F
    if exp == 0x7F80:
        if frac == 0:
            cls = "neg_inf" if (w & 0x8000) else "pos_inf"
            accept_nonfinite = True
            accept_finite = False
        elif (w & 0x0040) == 0:
            cls = "snan"
            accept_nonfinite = False
            accept_finite = False
        elif w == BF16_CANON_QNAN:
            cls = "canonical_qnan"
            accept_nonfinite = True
            accept_finite = False
        else:
            cls = "noncanonical_qnan"
            accept_nonfinite = False
            accept_finite = False
        val = None
    else:
        sign = -1 if (w & 0x8000) else 1
        e = (w >> 7) & 0xFF
        if e == 0:
            cls = "zero" if frac == 0 else "subnormal"
            val = Fraction(sign * frac, 1 << 133)
        else:
            cls = "normal"
            m = (1 << 7) + frac
            shift = e - 134
            val = Fraction(sign * m) * (Fraction(1 << shift) if shift >= 0 else Fraction(1, 1 << (-shift)))
        accept_nonfinite = True
        accept_finite = True
    return {
        "bits": f"0x{w:04x}",
        "class": cls,
        "exact": frac_str(val),
        "tensor_blob_accept_nonfinite": accept_nonfinite,
        "tensor_blob_accept_finite": accept_finite,
    }


def decode_e4m3fn(b: int) -> tuple[str, Fraction | None, bool, bool]:
    sign = -1 if (b & 0x80) else 1
    exp = (b >> 3) & 0x0F
    frac = b & 0x07
    if exp == 0x0F and frac == 0x07:
        if b == E4M3_CANON_QNAN:
            return "canonical_qnan", None, True, False
        return "noncanonical_qnan", None, False, False
    if exp == 0:
        cls = "zero" if frac == 0 else "subnormal"
        return cls, Fraction(sign * frac, 1 << 9), True, True
    shift = exp - 10
    val = Fraction(sign * (8 + frac)) * (Fraction(1 << shift) if shift >= 0 else Fraction(1, 1 << (-shift)))
    return "normal", val, True, True


def decode_e5m2(b: int) -> tuple[str, Fraction | None, bool, bool]:
    sign = -1 if (b & 0x80) else 1
    exp = (b >> 2) & 0x1F
    frac = b & 0x03
    if exp == 0x1F:
        if frac == 0:
            return ("neg_inf" if sign < 0 else "pos_inf"), None, True, False
        if (frac & 0x02) == 0:
            return "snan", None, False, False
        if b == E5M2_CANON_QNAN:
            return "canonical_qnan", None, True, False
        return "noncanonical_qnan", None, False, False
    if exp == 0:
        cls = "zero" if frac == 0 else "subnormal"
        return cls, Fraction(sign * frac, 1 << 16), True, True
    shift = exp - 17
    val = Fraction(sign * (4 + frac)) * (Fraction(1 << shift) if shift >= 0 else Fraction(1, 1 << (-shift)))
    return "normal", val, True, True


def decode_mx_e8m0(b: int) -> tuple[str, int | None, bool]:
    if b == 0xFF:
        return "nan", None, False
    return "power_of_two", b - 127, True


def decode_nvfp4_e2m1(nib: int) -> tuple[str, Fraction]:
    sign = -1 if (nib & 0x08) else 1
    exp = (nib >> 1) & 0x03
    frac = nib & 0x01
    if exp == 0:
        cls = "zero" if frac == 0 else "subnormal"
        return cls, Fraction(sign * frac, 2)
    shift = exp - 2
    val = Fraction(sign * (2 + frac)) * (Fraction(1 << shift) if shift >= 0 else Fraction(1, 1 << (-shift)))
    return "normal", val


def build_vectors() -> dict:
    f32_corners = [
        0x0000_0000, 0x8000_0000,  # ±0
        0x0000_0001, 0x8000_0001,  # ±min subnormal
        0x007F_FFFF, 0x807F_FFFF,  # ±max subnormal
        0x0080_0000, 0x8080_0000,  # ±min normal
        0x3F80_0000, 0xBF80_0000,  # ±1.0
        0x3F80_0001,               # 1 + eps
        0x4F00_0000, 0xCF00_0000,  # ±2^31
        0x4EFF_FFFF, 0xCF00_0001,  # max in i32 range, below -2^31
        0x7F7F_FFFF, 0xFF7F_FFFF,  # ±max finite
        0x7F80_0000, 0xFF80_0000,  # ±Inf
        F32_CANON_QNAN, 0xFFC0_0000, 0x7FC0_0123,  # canon +qNaN, -qNaN, payload qNaN
        0x7F80_0001, 0xFF80_0042,  # ±sNaN
    ]
    f64_corners = [
        0x0000_0000_0000_0000, 0x8000_0000_0000_0000,  # ±0
        0x0000_0000_0000_0001, 0x8000_0000_0000_0001,  # ±min subnormal
        0x000F_FFFF_FFFF_FFFF, 0x800F_FFFF_FFFF_FFFF,  # ±max subnormal
        0x0010_0000_0000_0000, 0x8010_0000_0000_0000,  # ±min normal
        0x3FF0_0000_0000_0000, 0xBFF0_0000_0000_0000,  # ±1.0
        0x3FF0_0000_0000_0001, 0x3FEF_FFFF_FFFF_FFFF,  # 1+2^-52, 1-2^-53
        0x43DF_FFFF_FFFF_FFFF, 0x43E0_0000_0000_0000,  # 2^63-1024, +2^63
        0xC3E0_0000_0000_0000, 0xC3E0_0000_0000_0001,  # -2^63, nextafter(-2^63,-Inf)
        0x7FEF_FFFF_FFFF_FFFF, 0xFFEF_FFFF_FFFF_FFFF,  # ±max finite
        0x7FF0_0000_0000_0000, 0xFFF0_0000_0000_0000,  # ±Inf
        F64_CANON_QNAN, 0xFFF8_0000_0000_0000, 0x7FF8_0000_0000_0123,
        0x7FF0_0000_0000_0001, 0xFFF0_0000_0000_0042,
    ]

    fma_f64_cases = [
        {"name": "zero_inf_qnan_payload", "a": f64_hex(0), "b": f64_hex(0x7FF0_0000_0000_0000),
         "c": f64_hex(0x7FF8_0000_0000_0123), "x86_expected": f64_hex(0x7FF8_0000_0000_0123)},
        {"name": "zero_inf_zero", "a": f64_hex(0), "b": f64_hex(0x7FF0_0000_0000_0000),
         "c": f64_hex(0), "x86_expected": f64_hex(0xFFF8_0000_0000_0000)},
        {"name": "exact_cancel_eps", "a": f64_hex(0x3FF0_0000_0000_0001),
         "b": f64_hex(0x3FEF_FFFF_FFFF_FFFF), "c": f64_hex(0xBFF0_0000_0000_0000),
         "x86_expected": f64_hex(0x3C9F_FFFF_FFFF_FFFE)},
        {"name": "no_intermediate_overflow", "a": f64_hex(0x7FEF_FFFF_FFFF_FFFF),
         "b": f64_hex(0x4000_0000_0000_0000), "c": f64_hex(0xFFEF_FFFF_FFFF_FFFF),
         "x86_expected": f64_hex(0x7FEF_FFFF_FFFF_FFFF)},
        {"name": "snan_quiet", "a": f64_hex(0x7FF0_0000_0000_0001),
         "b": f64_hex(0x3FF0_0000_0000_0000), "c": f64_hex(0x4000_0000_0000_0000),
         "x86_expected": f64_hex(0x7FF8_0000_0000_0001)},
    ]

    cvttsd2si_cases = [
        {"name": "pos_zero", "in": f64_hex(0), "out_i64": 0, "invalid": False},
        {"name": "neg_zero", "in": f64_hex(0x8000_0000_0000_0000), "out_i64": 0, "invalid": False},
        {"name": "just_below_one", "in": f64_hex(0x3FEF_FFFF_FFFF_FFFF), "out_i64": 0, "invalid": False},
        {"name": "neg_1_999", "in": f64_hex(0xBFFF_FFFF_FFFF_FFFF), "out_i64": -1, "invalid": False},
        {"name": "max_in_range", "in": f64_hex(0x43DF_FFFF_FFFF_FFFF), "out_i64": (1 << 63) - 1024, "invalid": False},
        {"name": "pos_2p63_ovf", "in": f64_hex(0x43E0_0000_0000_0000), "out_i64": -(1 << 63), "invalid": True},
        {"name": "neg_2p63_exact", "in": f64_hex(0xC3E0_0000_0000_0000), "out_i64": -(1 << 63), "invalid": False},
        {"name": "below_neg_2p63_ovf", "in": f64_hex(0xC3E0_0000_0000_0001), "out_i64": -(1 << 63), "invalid": True},
        {"name": "pos_inf", "in": f64_hex(0x7FF0_0000_0000_0000), "out_i64": -(1 << 63), "invalid": True},
        {"name": "neg_inf", "in": f64_hex(0xFFF0_0000_0000_0000), "out_i64": -(1 << 63), "invalid": True},
        {"name": "qnan", "in": f64_hex(F64_CANON_QNAN), "out_i64": -(1 << 63), "invalid": True},
        {"name": "snan", "in": f64_hex(0x7FF0_0000_0000_0001), "out_i64": -(1 << 63), "invalid": True},
    ]

    bf16_corners = [
        0x0000, 0x8000, 0x0001, 0x8001, 0x007F, 0x0080, 0x3F80, 0xBF80,
        0x7F7F, 0xFF7F, 0x7F80, 0xFF80, BF16_CANON_QNAN, 0x7FC1, 0xFFC0,
        0x7F81, 0xFF81,
    ]

    e4m3_table = []
    for b in range(256):
        cls, val, acc_nf, acc_f = decode_e4m3fn(b)
        e4m3_table.append({
            "byte": f"0x{b:02x}",
            "class": cls,
            "exact": frac_str(val),
            "tensor_blob_accept_nonfinite": acc_nf,
            "tensor_blob_accept_finite": acc_f,
        })

    e5m2_table = []
    for b in range(256):
        cls, val, acc_nf, acc_f = decode_e5m2(b)
        e5m2_table.append({
            "byte": f"0x{b:02x}",
            "class": cls,
            "exact": frac_str(val),
            "tensor_blob_accept_nonfinite": acc_nf,
            "tensor_blob_accept_finite": acc_f,
        })

    mx_e8m0_table = []
    for b in range(256):
        cls, exp_unbiased, acc_f = decode_mx_e8m0(b)
        mx_e8m0_table.append({
            "byte": f"0x{b:02x}",
            "class": cls,
            "unbiased_exp": exp_unbiased,
            "tensor_blob_accept_finite": acc_f,
        })

    nvfp4_table = []
    for nib in range(16):
        cls, val = decode_nvfp4_e2m1(nib)
        nvfp4_table.append({"nibble": f"0x{nib:x}", "class": cls, "exact": frac_str(val)})

    nvfp4_odd_packing = [
        {"name": "odd_len_3_valid_hi0", "num_elems": 3, "bytes_hex": "3205", "accept": True},
        {"name": "odd_len_3_reject_hi_nonzero", "num_elems": 3, "bytes_hex": "3215", "accept": False},
        {"name": "odd_len_1_valid_hi0", "num_elems": 1, "bytes_hex": "0f", "accept": True},
        {"name": "odd_len_1_reject_hi8", "num_elems": 1, "bytes_hex": "8f", "accept": False},
    ]

    # QuireI32: exact INT8 x INT8 -> Int32 (max K = 2^17; (-128)*(-128)*K <= 2^31)
    q32_cases = []
    for name, xs, ys in [
        ("neg128_square", [-128, -128, -128, -128], [-128, -128, -128, -128]),
        ("mixed_cancel", [127, -128, 1, -127, 128 - 1], [127, 127, -128, 127, -127]),
        ("zero_sum", [127, -127, -128, 127], [1, 1, 1, 1]),
    ]:
        fwd = sum(x * y for x, y in zip(xs, ys))
        rev = sum(x * y for x, y in zip(reversed(xs), reversed(ys)))
        assert fwd == rev
        q32_cases.append({"name": name, "a": xs, "b": ys, "exact_i32": fwd, "perm_invariant": True})
    q32_cases.append({
        "name": "boundary_k_2p17_neg128_sq_minus_one",
        "k": 1 << 17,
        "a_const": -128,
        "b_const": -128,
        "exact_i32_unsigned_bound": (1 << 17) * (-128) * (-128),  # 2^31
        "note": "fits Goldilocks p/2 (2^63 - 2^31); signed i32 holds up to 2^31 - 1",
    })

    # QuireI64: exact FP8 E4M3FN x FP8 E4M3FN scaled by 2^18 in Z
    scale = 1 << 18
    q64_cases = []
    for name, ab, bb in [
        ("subnorm_x_subnorm", [0x01], [0x01]),
        ("max_x_max", [0x7E, 0xFE], [0x7E, 0xFE]),
        ("catastrophic_cancel_exact", [0x7E, 0x01, 0xFE], [0x7E, 0x01, 0x7E]),
        ("neg_subnorm_mix", [0x81, 0x07, 0x7E, 0xFE], [0x01, 0x87, 0x7E, 0x7E]),
    ]:
        terms = []
        for a_byte, b_byte in zip(ab, bb):
            _, av, _, af = decode_e4m3fn(a_byte)
            _, bv, _, bf = decode_e4m3fn(b_byte)
            assert af and bf and av is not None and bv is not None
            p = av * bv * scale
            assert p.denominator == 1
            terms.append(p.numerator)
        fwd = sum(terms)
        rev = sum(reversed(terms))
        assert fwd == rev
        q64_cases.append({
            "name": name,
            "a_hex": [f"0x{x:02x}" for x in ab],
            "b_hex": [f"0x{x:02x}" for x in bb],
            "scale": "2^18",
            "exact_scaled_i64": fwd,
            "perm_invariant": True,
        })
    q64_nan_reject = [
        {"name": "reject_0x7f", "a_hex": "0x7f", "b_hex": "0x38", "accept": False},
        {"name": "reject_0xff", "a_hex": "0x38", "b_hex": "0xff", "accept": False},
    ]

    return {
        "schema": "ix-fp-corner-oracles-v1",
        "f32_corners": [
            {"bits": f32_hex(w), "class": f32_classify(w),
             "tensor_blob_accept_nonfinite": (f32_classify(w) != "snan") and (f32_classify(w) != "qnan" or w == F32_CANON_QNAN)}
            for w in f32_corners
        ],
        "f64_corners": [
            {"bits": f64_hex(w), "class": f64_classify(w),
             "tensor_blob_accept_nonfinite": (f64_classify(w) != "snan") and (f64_classify(w) != "qnan" or w == F64_CANON_QNAN)}
            for w in f64_corners
        ],
        "fma_f64_cases": fma_f64_cases,
        "cvttsd2si_cases": cvttsd2si_cases,
        "bf16_corners": [bf16_entry(w) for w in bf16_corners],
        "fp8_e4m3fn_exhaustive_256": e4m3_table,
        "fp8_e5m2_exhaustive_256": e5m2_table,
        "mx_e8m0_exhaustive_256": mx_e8m0_table,
        "nvfp4_e2m1_exhaustive_16": nvfp4_table,
        "nvfp4_odd_packing": nvfp4_odd_packing,
        "quire_i32_cases": q32_cases,
        "quire_i64_e4m3fn_cases": q64_cases,
        "quire_i64_nan_reject": q64_nan_reject,
        "_raw": {
            "f32_corners": f32_corners,
            "f64_corners": f64_corners,
            "bf16_corners": bf16_corners,
        },
    }


def pack_binary(data: dict) -> bytes:
    """Compact deterministic little-endian binary pack."""
    out = bytearray()
    out += BIN_MAGIC
    out += struct.pack("<II", BIN_VERSION, 7)  # 7 sections
    raw = data["_raw"]
    # Section 1: F32 corners
    out += struct.pack("<BI", 1, len(raw["f32_corners"]))
    for w in raw["f32_corners"]:
        out += struct.pack("<I", w)
    # Section 2: F64 corners
    out += struct.pack("<BI", 2, len(raw["f64_corners"]))
    for w in raw["f64_corners"]:
        out += struct.pack("<Q", w)
    # Section 3: BF16 corners
    out += struct.pack("<BI", 3, len(raw["bf16_corners"]))
    for w in raw["bf16_corners"]:
        out += struct.pack("<H", w)
    # Section 4: E4M3FN all 256 bytes + flags (bit0=accept_nf, bit1=accept_f)
    out += struct.pack("<BI", 4, 256)
    for i, e in enumerate(data["fp8_e4m3fn_exhaustive_256"]):
        flags = (1 if e["tensor_blob_accept_nonfinite"] else 0) | (2 if e["tensor_blob_accept_finite"] else 0)
        out += struct.pack("<BB", i, flags)
    # Section 5: E5M2 all 256 bytes + flags
    out += struct.pack("<BI", 5, 256)
    for i, e in enumerate(data["fp8_e5m2_exhaustive_256"]):
        flags = (1 if e["tensor_blob_accept_nonfinite"] else 0) | (2 if e["tensor_blob_accept_finite"] else 0)
        out += struct.pack("<BB", i, flags)
    # Section 6: MX E8M0 all 256 bytes + accept_f
    out += struct.pack("<BI", 6, 256)
    for i, e in enumerate(data["mx_e8m0_exhaustive_256"]):
        out += struct.pack("<BB", i, 1 if e["tensor_blob_accept_finite"] else 0)
    # Section 7: NVFP4 all 16 nibbles (encoded as numerator*2 + 128 bias? store i8 numerator/2 -> num)
    out += struct.pack("<BI", 7, 16)
    for nib in range(16):
        _, val = decode_nvfp4_e2m1(nib)
        twice = val * 2
        assert twice.denominator == 1
        out += struct.pack("<Bb", nib, twice.numerator)
    return bytes(out)


def probe_external_hooks(floatlib_dir: Path, softfloat_dir: Path) -> dict:
    """Inspect out-of-tree FloatLib §9.2 and softfloat-lean-code repos (zero Lake dep)."""
    fl_entrypoints = [
        "tests/oracles/mpfr.sh",
        "tests/oracles/ieee2019.sh",
        "tests/oracles/ofp8.py",
        "tests/oracles/mx_standard.py",
        "tests/oracles/nvfp4.py",
        "tests/oracles/block_formats.py",
        "FloatLib/Floats/Formats/OCP",
        "FloatLib/Floats/Formats/Block",
    ]
    sf_entrypoints = [
        "Makefile",
        "core-operators/SoftFloat/Core",
        "floatlib-operators/SoftFloat/FloatLib/Operators/Specialization.lean",
    ]
    fl_found = [p for p in fl_entrypoints if (floatlib_dir / p).exists()]
    sf_found = [p for p in sf_entrypoints if (softfloat_dir / p).exists()]
    return {
        "floatlib": {
            "path": str(floatlib_dir),
            "present": floatlib_dir.is_dir(),
            "entrypoints_found": fl_found,
            "recommended_cmd": (
                f"bash {floatlib_dir}/tests/oracles/mpfr.sh all"
                if (floatlib_dir / "tests/oracles/mpfr.sh").is_file()
                else None
            ),
        },
        "softfloat_lean_code": {
            "path": str(softfloat_dir),
            "present": softfloat_dir.is_dir(),
            "entrypoints_found": sf_found,
            "recommended_cmd": (
                f"make -C {softfloat_dir} floatlib-operators"
                if (softfloat_dir / "Makefile").is_file()
                else None
            ),
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True, help="Output directory for JSON and binary vectors")
    floatlib_env = os.environ.get("FLOATLIB_DIR")
    softfloat_env = os.environ.get("SOFTFLOAT_LEAN_DIR") or os.environ.get("SOFTFLOAT_DIR")
    parser.add_argument(
        "--floatlib-dir",
        type=Path,
        default=Path(floatlib_env) if floatlib_env else None,
        help="Path to out-of-tree FloatLib checkout (or set FLOATLIB_DIR)",
    )
    parser.add_argument(
        "--softfloat-lean-dir",
        "--softfloat-dir",
        dest="softfloat_dir",
        type=Path,
        default=Path(softfloat_env) if softfloat_env else None,
        help="Path to out-of-tree softfloat-lean-code checkout (or set SOFTFLOAT_LEAN_DIR)",
    )
    args = parser.parse_args(argv)

    missing = []
    if args.floatlib_dir is None:
        missing.append("--floatlib-dir / FLOATLIB_DIR")
    if args.softfloat_dir is None:
        missing.append("--softfloat-lean-dir / SOFTFLOAT_LEAN_DIR")
    if missing:
        parser.error("missing required external oracle path(s): " + ", ".join(missing))

    args.out_dir.mkdir(parents=True, exist_ok=True)
    data = build_vectors()
    blob = pack_binary(data)
    del data["_raw"]

    bin_sha = hashlib.sha256(blob).hexdigest()
    data["binary_file"] = "corner_vectors.bin"
    data["binary_bytes"] = len(blob)
    data["binary_sha256"] = bin_sha
    data["external_hooks"] = probe_external_hooks(args.floatlib_dir, args.softfloat_dir)

    bin_path = args.out_dir / "corner_vectors.bin"
    json_path = args.out_dir / "corner_vectors.json"
    bin_path.write_bytes(blob)
    json_path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"wrote {bin_path} ({len(blob)} bytes, sha256={bin_sha})")
    print(f"wrote {json_path}")
    print(f"counts: f32={len(data['f32_corners'])} f64={len(data['f64_corners'])} "
          f"bf16={len(data['bf16_corners'])} e4m3={len(data['fp8_e4m3fn_exhaustive_256'])} "
          f"e5m2={len(data['fp8_e5m2_exhaustive_256'])} e8m0={len(data['mx_e8m0_exhaustive_256'])} "
          f"nvfp4={len(data['nvfp4_e2m1_exhaustive_16'])} q32={len(data['quire_i32_cases'])} "
          f"q64={len(data['quire_i64_e4m3fn_cases'])}")
    for k, v in data["external_hooks"].items():
        print(f"hook {k}: present={v['present']} entrypoints={len(v['entrypoints_found'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
