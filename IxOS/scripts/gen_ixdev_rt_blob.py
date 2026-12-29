#!/usr/bin/env python3
"""
Generate freestanding `ixdev_rt_blob.h` from compiled `ixdev_rt.o`.

Verifies fail-closed invariants:
  1. Valid 64-bit little-endian x86-64 ET_REL object.
  2. ZERO non-empty `.rodata`, `.data`, or `.bss` sections (100% pure `.text`).
  3. ZERO indirect branches (`call/jmp *reg/*mem`) and ZERO `syscall` instructions (D20 clean).
  4. Resolves all internal `.text` PC32/PLT32 relocations directly in the byte blob.
  5. Exports exact `.text` offsets for `cx_init`, `cx_drop`, `ixdev_unwind`,
     `ixdev_alloc_slow_slab`, all 79 `RtCallId`s, plus patch lists for
     `ixdev_dispatch`, `ixos_slab_alloc`, and internal `ixdev_alloc_slow` calls.
"""

import struct
import subprocess
import sys

RT_SYMBOLS = [
    "ixdev_alloc_slow",      # 0  rtAllocSlow
    "ixdev_trap",            # 1  rtTrap
    "ixdev_mk_pap",          # 2  rtMkPap
    "ixdev_apply1",          # 3  rtApply1
    "ixdev_apply2",          # 4  rtApply2
    "ixdev_apply3",          # 5  rtApply3
    "ixdev_apply4",          # 6  rtApply4
    "ixdev_apply_n",         # 7  rtApplyN
    "ixdev_nat_add",         # 8  rtNatAdd
    "ixdev_nat_sub",         # 9  rtNatSub
    "ixdev_nat_mul",         # 10 rtNatMul
    "ixdev_nat_div",         # 11 rtNatDiv
    "ixdev_nat_mod",         # 12 rtNatMod
    "ixdev_nat_pow",         # 13 rtNatPow
    "ixdev_nat_gcd",         # 14 rtNatGcd
    "ixdev_nat_beq",         # 15 rtNatBeq
    "ixdev_nat_ble",         # 16 rtNatBle
    "ixdev_nat_blt",         # 17 rtNatBlt
    "ixdev_nat_land",        # 18 rtNatLand
    "ixdev_nat_lor",         # 19 rtNatLor
    "ixdev_nat_xor",         # 20 rtNatXor
    "ixdev_nat_shl",         # 21 rtNatShl
    "ixdev_nat_shr",         # 22 rtNatShr
    "ixdev_nat_pred",        # 23 rtNatPred
    "ixdev_nat_succ",        # 24 rtNatSucc
    "ixdev_word_of_nat",     # 25 rtWordOfNat
    "ixdev_word_to_nat",     # 26 rtWordToNat
    "ixdev_word_add",        # 27 rtWordAdd
    "ixdev_word_sub",        # 28 rtWordSub
    "ixdev_word_mul",        # 29 rtWordMul
    "ixdev_word_div",        # 30 rtWordDiv
    "ixdev_word_mod",        # 31 rtWordMod
    "ixdev_word_land",       # 32 rtWordLand
    "ixdev_word_lor",        # 33 rtWordLor
    "ixdev_word_xor",        # 34 rtWordXor
    "ixdev_word_shl",        # 35 rtWordShl
    "ixdev_word_shr",        # 36 rtWordShr
    "ixdev_word_comp",       # 37 rtWordComp
    "ixdev_word_neg",        # 38 rtWordNeg
    "ixdev_word_beq",        # 39 rtWordBeq
    "ixdev_word_blt",        # 40 rtWordBlt
    "ixdev_word_ble",        # 41 rtWordBle
    "ixdev_arr_mk",          # 42 rtArrMk
    "ixdev_arr_to_list",     # 43 rtArrToList
    "ixdev_arr_empty_cap",   # 44 rtArrEmptyCap
    "ixdev_arr_size",        # 45 rtArrSize
    "ixdev_arr_get",         # 46 rtArrGet
    "ixdev_arr_get_d",       # 47 rtArrGetD
    "ixdev_arr_set",         # 48 rtArrSet
    "ixdev_arr_push",        # 49 rtArrPush
    "ixdev_arr_pop",         # 50 rtArrPop
    "ixdev_arr_extract",     # 51 rtArrExtract
    "ixdev_arr_swap",        # 52 rtArrSwap
    "ixdev_bytes_mk",        # 53 rtBytesMk
    "ixdev_bytes_data",      # 54 rtBytesData
    "ixdev_bytes_empty_cap", # 55 rtBytesEmptyCap
    "ixdev_bytes_size",      # 56 rtBytesSize
    "ixdev_bytes_get",       # 57 rtBytesGet
    "ixdev_bytes_set",       # 58 rtBytesSet
    "ixdev_bytes_push",      # 59 rtBytesPush
    "ixdev_bytes_extract",   # 60 rtBytesExtract
    "ixdev_bytes_copy_slice",# 61 rtBytesCopySlice
    "ixdev_str_of_list",     # 62 rtStrOfList
    "ixdev_str_to_list",     # 63 rtStrToList
    "ixdev_bytes_size",      # 64 rtStrUtf8Size
    "ixdev_bytes_get",       # 65 rtStrGetUtf8
    "ixdev_str_push",        # 66 rtStrPush
    "ixdev_str_append",      # 67 rtStrAppend
    "ixdev_str_beq",         # 68 rtStrBeq
    "ixdev_char_of_nat",     # 69 rtCharOfNat
    None,                    # 70 rtIxosYield (external stub)
    None,                    # 71 rtIxosSlabAlloc (external stub)
    "ixdev_nat_beq",         # 72 rtNatDecEq
    "ixdev_nat_ble",         # 73 rtNatDecLe
    "ixdev_nat_blt",         # 74 rtNatDecLt
    "ixdev_str_id",          # 75 rtStrOfByteArray
    "ixdev_str_id",          # 76 rtStrToByteArray
    "ixdev_bytes_empty",     # 77 rtByteArrayEmpty
    "ixdev_list_length",     # 78 rtListLength
]

assert len(RT_SYMBOLS) == 79

R_X86_64_PC32 = 2
R_X86_64_PLT32 = 4


def cstr(buf: bytes, off: int) -> str:
    end = buf.index(0, off)
    return buf[off:end].decode("utf-8")


def check_d20_clean(obj_path: str) -> None:
    out = subprocess.check_output(["objdump", "-d", obj_path], text=True)
    for line in out.splitlines():
        if "\t" not in line:
            continue
        parts = line.split("\t")
        if len(parts) < 3:
            continue
        insn = parts[2].strip()
        if insn.startswith("syscall") or insn.startswith("sysenter") or insn.startswith("int "):
            raise SystemExit(f"FAIL: forbidden syscall/trap instruction in {obj_path}: {insn}")
        if (insn.startswith("call") or insn.startswith("jmp")) and "*" in insn:
            raise SystemExit(f"FAIL: D20 violation (indirect branch) in {obj_path}: {insn}")


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit(f"Usage: {sys.argv[0]} <ixdev_rt.o> <ixdev_rt_blob.h>")

    obj_path, out_path = sys.argv[1], sys.argv[2]
    check_d20_clean(obj_path)

    with open(obj_path, "rb") as f:
        data = f.read()

    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise SystemExit(f"FAIL: {obj_path} is not ELF64 little-endian")
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    if e_type != 1 or e_machine != 62:
        raise SystemExit(f"FAIL: {obj_path} is not x86-64 ET_REL")

    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    assert e_shentsize == 64

    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * 64
        sh = struct.unpack_from("<IIQQQQIIQQ", data, off)
        shdrs.append({
            "idx": i, "name_off": sh[0], "type": sh[1], "flags": sh[2],
            "addr": sh[3], "offset": sh[4], "size": sh[5],
            "link": sh[6], "info": sh[7], "align": sh[8], "entsize": sh[9],
        })

    shstr = data[shdrs[e_shstrndx]["offset"]:shdrs[e_shstrndx]["offset"] + shdrs[e_shstrndx]["size"]]
    by_name = {}
    for sh in shdrs:
        sh["name"] = cstr(shstr, sh["name_off"])
        by_name[sh["name"]] = sh
        if (sh["name"].startswith(".rodata") or sh["name"].startswith(".data") or
                sh["name"].startswith(".bss")) and sh["size"] > 0:
            raise SystemExit(f"FAIL: {obj_path} has non-empty section {sh['name']} ({sh['size']}B)")

    text_sh = by_name[".text"]
    sym_sh = by_name[".symtab"]
    str_sh = by_name[".strtab"]
    rela_sh = by_name.get(".rela.text")

    text = bytearray(data[text_sh["offset"]:text_sh["offset"] + text_sh["size"]])
    strtab = data[str_sh["offset"]:str_sh["offset"] + str_sh["size"]]

    syms = []
    sym_by_name = {}
    nsyms = sym_sh["size"] // 24
    for i in range(nsyms):
        off = sym_sh["offset"] + i * 24
        st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
        name = cstr(strtab, st_name) if st_name != 0 else ""
        sym = {
            "idx": i, "name": name, "info": st_info, "shndx": st_shndx,
            "value": st_value, "size": st_size,
        }
        syms.append(sym)
        if name and st_shndx == text_sh["idx"]:
            sym_by_name[name] = sym

    dispatch_patches = []
    slab_patches = []
    alloc_slow_patches = []

    if rela_sh is not None:
        nrel = rela_sh["size"] // 24
        for i in range(nrel):
            off = rela_sh["offset"] + i * 24
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, off)
            r_sym = r_info >> 32
            r_type = r_info & 0xFFFFFFFF
            if r_type not in (R_X86_64_PC32, R_X86_64_PLT32):
                raise SystemExit(f"FAIL: unsupported reloc type {r_type} at +0x{r_offset:x}")
            sym = syms[r_sym]
            if sym["shndx"] == text_sh["idx"]:
                target = sym["value"]
                disp = target + r_addend - r_offset
                struct.pack_into("<i", text, r_offset, disp)
                if sym["name"] == "ixdev_alloc_slow":
                    alloc_slow_patches.append((r_offset, r_addend))
            elif sym["shndx"] == 0:
                if sym["name"] == "ixdev_dispatch":
                    dispatch_patches.append((r_offset, r_addend))
                elif sym["name"] == "ixos_slab_alloc":
                    slab_patches.append((r_offset, r_addend))
                else:
                    raise SystemExit(f"FAIL: forbidden external symbol '{sym['name']}' in {obj_path}")
            else:
                raise SystemExit(f"FAIL: reloc against non-.text section {sym['shndx']} ({sym['name']})")

    # Pad text to 16-byte alignment with NOP (0x90)
    while len(text) % 16 != 0:
        text.append(0x90)

    def req_off(name: str) -> int:
        if name not in sym_by_name:
            raise SystemExit(f"FAIL: missing required symbol '{name}' in {obj_path}")
        return sym_by_name[name]["value"]

    rt_offsets = []
    for s in RT_SYMBOLS:
        if s is None:
            rt_offsets.append(0xFFFFFFFF)
        else:
            rt_offsets.append(req_off(s))

    cx_init_off = req_off("cx_init")
    cx_drop_off = req_off("cx_drop")
    unwind_off = req_off("ixdev_unwind")
    alloc_slab_off = req_off("ixdev_alloc_slow_slab")
    mat_ret_off = req_off("ixdev_materialize_ret")

    with open(out_path, "w", encoding="utf-8") as out:
        out.write("/* Auto-generated by IxOS/scripts/gen_ixdev_rt_blob.py — DO NOT EDIT */\n")
        out.write("#ifndef IXDEV_RT_BLOB_H\n#define IXDEV_RT_BLOB_H\n\n")
        out.write("#include <stdint.h>\n#include <stddef.h>\n\n")
        out.write(f"#define IXDEV_RT_TEXT_LEN      {len(text)}u\n")
        out.write(f"#define IXDEV_RT_CX_INIT_OFF   {cx_init_off}u\n")
        out.write(f"#define IXDEV_RT_CX_DROP_OFF   {cx_drop_off}u\n")
        out.write(f"#define IXDEV_RT_UNWIND_OFF    {unwind_off}u\n")
        out.write(f"#define IXDEV_RT_ALLOC_SLAB_OFF {alloc_slab_off}u\n")
        out.write(f"#define IXDEV_RT_MAT_RET_OFF   {mat_ret_off}u\n")
        out.write(f"#define IXDEV_RT_COUNT         {len(rt_offsets)}u\n\n")

        out.write("static const uint32_t IXDEV_RT_OFFSETS[IXDEV_RT_COUNT] = {\n")
        for i, off in enumerate(rt_offsets):
            label = RT_SYMBOLS[i] or "external"
            out.write(f"    0x{off:08X}u, /* [{i:2d}] {label} */\n")
        out.write("};\n\n")

        out.write("typedef struct { uint32_t offset; int32_t addend; } IxdevRtPatch;\n\n")

        def emit_patch_arr(name: str, items):
            out.write(f"#define {name}_COUNT {len(items)}u\n")
            out.write(f"static const IxdevRtPatch {name}[{max(1, len(items))}] = {{\n")
            if not items:
                out.write("    { 0u, 0 }\n")
            else:
                for off, addend in items:
                    out.write(f"    {{ 0x{off:08X}u, {addend} }},\n")
            out.write("};\n\n")

        emit_patch_arr("IXDEV_RT_DISPATCH_PATCHES", dispatch_patches)
        emit_patch_arr("IXDEV_RT_SLAB_PATCHES", slab_patches)
        emit_patch_arr("IXDEV_RT_ALLOC_SLOW_PATCHES", alloc_slow_patches)

        out.write("static const uint8_t IXDEV_RT_TEXT[IXDEV_RT_TEXT_LEN] = {\n")
        for i in range(0, len(text), 16):
            chunk = ", ".join(f"0x{b:02X}u" for b in text[i:i + 16])
            out.write(f"    {chunk},\n")
        out.write("};\n\n#endif /* IXDEV_RT_BLOB_H */\n")

    print(f"gen_ixdev_rt_blob: wrote {out_path} (text={len(text)}B, "
          f"dispatch_patches={len(dispatch_patches)}, slab_patches={len(slab_patches)}, "
          f"alloc_slow_patches={len(alloc_slow_patches)})")


if __name__ == "__main__":
    main()
