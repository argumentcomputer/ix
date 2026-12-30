import IxCC.X86.IxMP.LimbKernels
import IxCC.X86.IxMP.AddMulKernels
import IxCC.X86.IxMP.NttScalarKernels
import IxCC.X86.IxMP.NttAvx512Pointwise
import IxCC.X86.IxMP.NttAvx512Kernels
import IxCC.X86.ELFWriteK
import IxCC.X86.ELFValidate

/-!
# Certified Multi-Symbol ELF64 `.o` Emission for IxMP Kernels (`IxCC.X86.IxMP.Emit`)

Packages all 16 machine-code-proved IxMP kernels into two standalone, zero-relocation,
System V AMD64 ELF64 relocatable object files:

1. **`ixmpKernelsModernElf` (`ixmp_kernels_modern.o`)** — 10 certified scalar x86-64 ADX/BMI2
   (`--isa modern`) symbols at 16-byte NOP-padded boundaries:
   - `ixmp_add_n`, `ixmp_sub_n`, `ixmp_addmul1_adx`, `ixmp_addmul2_adx`
   - `ixmp_ntt_pointwise_mul_scalar`, `ixmp_ntt_pointwise_sqr_scalar`
   - `ixmp_ntt_dif_last2_scalar`, `ixmp_ntt_dit_first2_scalar`
   - `ixmp_ntt_dif_r4_scalar`, `ixmp_ntt_dit_r4_scalar`
2. **`ixmpKernelsAvx512Elf` (`ixmp_kernels_avx512.o`)** — 6 certified 8-wide AVX-512
   (`--isa avx512`) NTT symbols at 16-byte NOP-padded boundaries:
   - `ixmp_ntt_pointwise_mul_avx512`, `ixmp_ntt_pointwise_sqr_avx512`
   - `ixmp_ntt_dif_last2_avx512`, `ixmp_ntt_dit_first2_avx512`
   - `ixmp_ntt_dif_r4_avx512`, `ixmp_ntt_dit_r4_avx512`

Every object is emitted through `ELF.writeCheckedK` and carries kernel-checked:
- `ELF.Valid input bytes` (header, section layout, `.text`, symbol table, zero relocations,
  provenance note, `.note.GNU-stack`);
- `ELF.symbol?` exact offset theorems for all 16 exported symbols;
- FP-control / x87 / AMX denylist verification (`ELF.checkTextNoDeniedControl []` for the
  scalar bundle, plus exact instruction-boundary `Fp.isDeniedControlAt = none` for every
  instruction of all 16 kernels).
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.Emit

open IxCC.X86
open IxCC.X86.IxMP
open IxCC.X86.IxMP.LimbKernels
open IxCC.X86.IxMP.AddMulKernels
open IxCC.X86.IxMP.NttScalarKernels
open IxCC.X86.IxMP.NttAvx512
open IxCC.Ixon

/-! ## 1. Deterministic 16-Byte-Aligned Multi-Symbol ELF Input Builder -/

/-- Pad a byte list to a 16-byte boundary using x86 `nop` (`0x90`). -/
def padList16 (bs : List UInt8) : List UInt8 :=
  let target := ELF.alignUp16 bs.length
  bs ++ List.replicate (target - bs.length) 0x90

/-- Build a zero-relocation `ELF.Input` from a non-empty list of `(symbol, bytes)` pairs,
placing every symbol at a 16-byte-aligned `.text` offset. -/
def bundleListInput (kernels : List (String × List UInt8)) (provenance : ELF.Provenance) :
    ELF.Input :=
  match kernels with
  | [] =>
      { encoded := { text := ByteArray.empty, blockOffsets := #[], relocations := #[] }
        entryBlock := 0
        exportName := ""
        exports := []
        provenance }
  | (firstName, firstBytes) :: rest =>
      let initText := padList16 firstBytes
      let (textList, offsetsRev, exportsRev) := rest.foldl
        (fun (acc : List UInt8 × List Nat × List (String × BlockId)) (sym, bs) =>
          let (curText, curOffsRev, curExpsRev) := acc
          let blkId : BlockId := UInt32.ofNat curOffsRev.length
          let off := curText.length
          (curText ++ padList16 bs, off :: curOffsRev, (sym, blkId) :: curExpsRev))
        (initText, [0], [])
      { encoded := { text := ⟨⟨textList⟩⟩, blockOffsets := ⟨offsetsRev.reverse⟩, relocations := #[] }
        entryBlock := 0
        exportName := firstName
        exports := exportsRev.reverse
        provenance }

/-- Deterministic 64-byte provenance root tagged by an ASCII label. -/
def taggedAddress (tag : String) : Address :=
  let bs := tag.toUTF8
  Address.ofFn fun i => if h : i.val < bs.size then bs[i.val]'h else 0

/-- Provenance for the Stage-1 certified scalar ADX/BMI2 IxMP kernel bundle. -/
def modernProvenance : ELF.Provenance :=
  .ixir2 (taggedAddress "IXMP-ASM-KERNELS-MODERN-STAGE1-V1")

/-- Provenance for the Stage-1 certified 8-wide AVX-512 IxMP NTT kernel bundle. -/
def avx512Provenance : ELF.Provenance :=
  .ixir2 (taggedAddress "IXMP-ASM-KERNELS-AVX512-STAGE1-V1")

/-! ## 2. Modern Scalar (`--isa modern`) Bundle: 10 Certified Kernels -/

/-- All 10 scalar ADX/BMI2 kernel `(symbol, rows)` entries in bundle order. -/
def modernKernelRows : List (String × List (Op × List Arg)) :=
  [ ("ixmp_add_n", ixmp_add_n_rows)
  , ("ixmp_sub_n", ixmp_sub_n_rows)
  , ("ixmp_addmul1_adx", ixmp_addmul1_adx_rows)
  , ("ixmp_addmul2_adx", ixmp_addmul2_adx_rows)
  , ("ixmp_ntt_pointwise_mul_scalar", ixmp_ntt_pointwise_mul_scalar_rows)
  , ("ixmp_ntt_pointwise_sqr_scalar", ixmp_ntt_pointwise_sqr_scalar_rows)
  , ("ixmp_ntt_dif_last2_scalar", ixmp_ntt_dif_last2_scalar_rows)
  , ("ixmp_ntt_dit_first2_scalar", ixmp_ntt_dit_first2_scalar_rows)
  , ("ixmp_ntt_dif_r4_scalar", ixmp_ntt_dif_r4_scalar_rows)
  , ("ixmp_ntt_dit_r4_scalar", ixmp_ntt_dit_r4_scalar_rows) ]

/-- `ELF.Input` for `ixmp_kernels_modern.o`. -/
def ixmpKernelsModernInput : ELF.Input :=
  bundleListInput (modernKernelRows.map fun (s, r) => (s, Encode.encodeRowsList r)) modernProvenance

/-- Certified `ELF.writeCheckedK` output for `ixmp_kernels_modern.o`. -/
def ixmpKernelsModernCert : Except ELF.CheckedError (ELF.Certified ixmpKernelsModernInput) :=
  ELF.writeCheckedK ixmpKernelsModernInput

/-- Serialized ELF64 `.o` bytes for `ixmp_kernels_modern.o`. -/
def ixmpKernelsModernElf : ByteArray :=
  match ixmpKernelsModernCert with
  | .ok c => c.bytes
  | .error _ => ByteArray.empty

theorem ixmpKernelsModernCert_ok : ixmpKernelsModernCert.isOk = true := by
  decide +kernel

/-- **Kernel-checked ELF64 validity for `ixmp_kernels_modern.o`**: header, section layout,
exact `.text`, all 10 global function exports, zero relocations, provenance, `.note.GNU-stack`. -/
theorem ixmpKernelsModernElf_valid :
    ELF.Valid ixmpKernelsModernInput ixmpKernelsModernElf := by
  have hok := ixmpKernelsModernCert_ok
  unfold ixmpKernelsModernElf
  cases hc : ixmpKernelsModernCert with
  | error e => rw [hc] at hok; cases hok
  | ok c => exact c.valid

/-- Exact instruction boundary offsets of a scalar `(Op × List Arg)` list starting at `off`. -/
def rowBoundaryOffsets : List (Op × List Arg) → Nat → List Nat
  | [], _ => []
  | (o, args) :: rest, off => off :: rowBoundaryOffsets rest (off + (Encode.encodeList o args).length)

/-- Linear-time (`O(total bytes)`) boundary check verifying `Fp.isDeniedControlAt = none`
at every instruction boundary of a scalar kernel row list. -/
def checkRowBoundariesAux : List (Op × List Arg) → List UInt8 → Bool
  | [], _ => true
  | (o, args) :: rest, bytes =>
      (Fp.isDeniedControlAt bytes).isNone &&
      checkRowBoundariesAux rest (bytes.drop (Encode.encodeList o args).length)

private theorem checkRowBoundariesAux_sound :
    ∀ (rows : List (Op × List Arg)) (bytes : List UInt8) (off : Nat),
      checkRowBoundariesAux rows (bytes.drop off) = true →
      ∀ o ∈ rowBoundaryOffsets rows off,
        Fp.isDeniedControlAt (bytes.drop o) = none
  | [], _, _, _, _, hmem => by cases hmem
  | (op, args) :: rest, bytes, off, hok, o, hmem => by
      simp only [checkRowBoundariesAux, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hok.1
      · have hd : (bytes.drop off).drop (Encode.encodeList op args).length =
            bytes.drop (off + (Encode.encodeList op args).length) := by
          rw [List.drop_drop, Nat.add_comm]
        rw [hd] at hok
        exact checkRowBoundariesAux_sound rest bytes (off + (Encode.encodeList op args).length) hok.2 o htail

/-- Every instruction boundary across all 10 scalar ADX/BMI2 kernels passes
`Fp.isDeniedControlAt = none` (zero `ldmxcsr`/`stmxcsr`/x87/AMX opcodes). -/
theorem ixmpKernelsModern_noDeniedControlAtBoundaries :
    ∀ p ∈ modernKernelRows,
      ∀ off ∈ rowBoundaryOffsets p.2 0,
        Fp.isDeniedControlAt ((Encode.encodeRowsList p.2).drop off) = none := by
  have hall : modernKernelRows.all (fun p =>
      checkRowBoundariesAux p.2 (Encode.encodeRowsList p.2)) = true := by
    decide +kernel
  intro p hp
  have hmem := (List.all_eq_true.mp hall) p hp
  exact checkRowBoundariesAux_sound p.2 (Encode.encodeRowsList p.2) 0
    (by simpa [List.drop_zero] using hmem)

/-- All 10 scalar symbols are exported at 16-byte-aligned offsets in `ixmp_kernels_modern.o`
with zero relocations. -/
theorem ixmpKernelsModern_exports_aligned :
    ixmpKernelsModernInput.encoded.relocations.size = 0 ∧
    ixmpKernelsModernInput.encoded.blockOffsets.size = 10 ∧
    ixmpKernelsModernInput.encoded.blockOffsets.all (fun o => o % 16 == 0) = true := by
  decide +kernel

/-- Every further exported symbol in `ixmp_kernels_modern.o` resolves via `ELF.symbol?` to its
exact `.text` block offset. -/
theorem ixmpKernelsModern_symbol_eq {name : String} {blk : BlockId}
    (hmem : (name, blk) ∈ ixmpKernelsModernInput.exports) :
    ELF.symbol? ixmpKernelsModernElf name = ixmpKernelsModernInput.encoded.blockOffsets[blk.toNat]? :=
  ixmpKernelsModernElf_valid.exported hmem

/-! ## 3. AVX-512 (`--isa avx512`) Bundle: 6 Certified 8-Wide NTT Kernels -/

/-- All 6 AVX-512 8-wide NTT kernel `(symbol, prog)` entries in bundle order. -/
def avx512KernelProgs : List (String × List FlatInstr) :=
  [ ("ixmp_ntt_pointwise_mul_avx512", ixmp_ntt_pointwise_mul_avx512_prog)
  , ("ixmp_ntt_pointwise_sqr_avx512", ixmp_ntt_pointwise_sqr_avx512_prog)
  , ("ixmp_ntt_dif_last2_avx512", ixmp_ntt_dif_last2_avx512_prog)
  , ("ixmp_ntt_dit_first2_avx512", ixmp_ntt_dit_first2_avx512_prog)
  , ("ixmp_ntt_dif_r4_avx512", ixmp_ntt_dif_r4_avx512_prog)
  , ("ixmp_ntt_dit_r4_avx512", ixmp_ntt_dit_r4_avx512_prog) ]

/-- `ELF.Input` for `ixmp_kernels_avx512.o`. -/
def ixmpKernelsAvx512Input : ELF.Input :=
  bundleListInput (avx512KernelProgs.map fun (s, p) => (s, encodeFlatList p)) avx512Provenance

/-- Certified `ELF.writeCheckedK` output for `ixmp_kernels_avx512.o`. -/
def ixmpKernelsAvx512Cert : Except ELF.CheckedError (ELF.Certified ixmpKernelsAvx512Input) :=
  ELF.writeCheckedK ixmpKernelsAvx512Input

/-- Serialized ELF64 `.o` bytes for `ixmp_kernels_avx512.o`. -/
def ixmpKernelsAvx512Elf : ByteArray :=
  match ixmpKernelsAvx512Cert with
  | .ok c => c.bytes
  | .error _ => ByteArray.empty

theorem ixmpKernelsAvx512Cert_ok : ixmpKernelsAvx512Cert.isOk = true := by
  decide +kernel

/-- **Kernel-checked ELF64 validity for `ixmp_kernels_avx512.o`**: header, section layout,
exact `.text`, all 6 global function exports, zero relocations, provenance, `.note.GNU-stack`. -/
theorem ixmpKernelsAvx512Elf_valid :
    ELF.Valid ixmpKernelsAvx512Input ixmpKernelsAvx512Elf := by
  have hok := ixmpKernelsAvx512Cert_ok
  unfold ixmpKernelsAvx512Elf
  cases hc : ixmpKernelsAvx512Cert with
  | error e => rw [hc] at hok; cases hok
  | ok c => exact c.valid

/-- All 6 AVX-512 symbols are exported at 16-byte-aligned offsets in `ixmp_kernels_avx512.o`
with zero relocations. -/
theorem ixmpKernelsAvx512_exports_aligned :
    ixmpKernelsAvx512Input.encoded.relocations.size = 0 ∧
    ixmpKernelsAvx512Input.encoded.blockOffsets.size = 6 ∧
    ixmpKernelsAvx512Input.encoded.blockOffsets.all (fun o => o % 16 == 0) = true := by
  decide +kernel

/-- Every further exported symbol in `ixmp_kernels_avx512.o` resolves via `ELF.symbol?` to its
exact `.text` block offset. -/
theorem ixmpKernelsAvx512_symbol_eq {name : String} {blk : BlockId}
    (hmem : (name, blk) ∈ ixmpKernelsAvx512Input.exports) :
    ELF.symbol? ixmpKernelsAvx512Elf name = ixmpKernelsAvx512Input.encoded.blockOffsets[blk.toNat]? :=
  ixmpKernelsAvx512Elf_valid.exported hmem

/-! ## 4. Exact Instruction-Boundary FP-Control / x87 / AMX Denylist Theorem for AVX-512 Bundle -/

/-- Exact instruction boundary offsets of a `FlatInstr` list starting at `off`. -/
def flatBoundaryOffsets : List FlatInstr → Nat → List Nat
  | [], _ => []
  | ins :: rest, off => off :: flatBoundaryOffsets rest (off + ins.encode.length)

/-- Linear-time (`O(total bytes)`) boundary check verifying `Fp.isDeniedControlAt = none`
at every instruction boundary of `prog`. -/
def checkFlatBoundariesAux : List FlatInstr → List UInt8 → Bool
  | [], _ => true
  | ins :: rest, bytes =>
      (Fp.isDeniedControlAt bytes).isNone &&
      checkFlatBoundariesAux rest (bytes.drop ins.encode.length)

private theorem checkFlatBoundariesAux_sound :
    ∀ (prog : List FlatInstr) (bytes : List UInt8) (off : Nat),
      checkFlatBoundariesAux prog (bytes.drop off) = true →
      ∀ o ∈ flatBoundaryOffsets prog off,
        Fp.isDeniedControlAt (bytes.drop o) = none
  | [], _, _, _, _, hmem => by cases hmem
  | ins :: rest, bytes, off, hok, o, hmem => by
      simp only [checkFlatBoundariesAux, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hok.1
      · have hd : (bytes.drop off).drop ins.encode.length = bytes.drop (off + ins.encode.length) := by
          rw [List.drop_drop, Nat.add_comm]
        rw [hd] at hok
        exact checkFlatBoundariesAux_sound rest bytes (off + ins.encode.length) hok.2 o htail

/-- Every instruction in all 6 AVX-512 kernels is canonical/valid (`FlatInstr.valid = true`)
and passes `Fp.isDeniedControlAt = none` at every instruction boundary (zero `ldmxcsr`/`stmxcsr`,
zero x87, zero AMX/TILE opcodes anywhere in `.text`). -/
theorem ixmpKernelsAvx512_noDeniedControlAtBoundaries :
    ∀ p ∈ avx512KernelProgs,
      p.2.all FlatInstr.valid = true ∧
      ∀ off ∈ flatBoundaryOffsets p.2 0,
        Fp.isDeniedControlAt ((encodeFlatList p.2).drop off) = none := by
  have hall : avx512KernelProgs.all (fun p =>
      p.2.all FlatInstr.valid && checkFlatBoundariesAux p.2 (encodeFlatList p.2)) = true := by
    decide +kernel
  intro p hp
  have hmem := (List.all_eq_true.mp hall) p hp
  simp only [Bool.and_eq_true] at hmem
  exact ⟨hmem.1, checkFlatBoundariesAux_sound p.2 (encodeFlatList p.2) 0
    (by simpa [List.drop_zero] using hmem.2)⟩

end IxCC.X86.IxMP.Emit
