import IxCC.X86.Avx2.Avx512.Proof
import IxCC.X86.Fp.Proof
import IxCC.X86.ELFValidate
import IxCC.Crypto.B2M16

/-!
# ABI-Verified Static `zmm0..zmm31` Leaf Kernels (`IxCC.X86.Avx2.Avx512.LeafKernel`)

Closes Wave 5D Gap **G1** (Carbon Blueprint §B.2): emits standalone System V AMD64
ABI-compliant static `.text` leaf symbols using our already-proved `Avx512.Encode` and
`X86.Fp.Encode` encoders + `vzeroupper` + `ret` (zero rewrite of `Xv.Alloc`, zero stack
spills, zero GPR mutation, preserving all callee-saved GPRs and condition flags via
`Avx512.execInstr_preserves_gprs_flags` and `Fp.execFpInstr_preserves_gprs_perms`):

1. **`blake2b512_compress_8way_zmm`** (plus `blake2b512_g_8way_zmm`):
   - Full 12-round RFC 7693 8-way vertical `BLAKE2b-512` compression function fitting
     all 16 working state vectors (`v[0..15]` in `zmm0..zmm15`) and all 16 message word
     vectors (`m[0..15]` in `zmm16..zmm31`) simultaneously in registers with zero spills,
     lowering every quarter-round `G` to `vpaddq` / `vpxorq` / single-instruction `vprorqImm`.
   - Proves `blake2bG8Way_sound`: exact lane-by-lane equivalence with `IxCC.Crypto.B2M16.mix`
     across all 8 `UInt64` lanes `k : Fin 8`.
2. **`goldilocks_butterfly_8way_zmm`**:
   - Branchless, mask-free 8-way canonical Goldilocks ($p = 2^{64} - 2^{32} + 1$) NTT
     Cooley–Tukey butterfly $(u', v') = ((u + v \cdot w) \bmod p,\; (u - v \cdot w) \bmod p)$
     over `zmm0..zmm31` using 32-bit limb splitting (`vpmullq`) and exact 128-bit Goldilocks
     reduction ($\varepsilon = 2^{32} - 1$).
3. **`f32_fma_tree16_zmm`**:
   - 16-lane `FP32` explicit FMA + balanced binary-tree reduction tile matching `IxNN`
     (`K_TILE = 16`, `4 × 16 = 64` lanes) using `X86.Fp` `vfmadd213ps512` and `vaddps512`
     (explicit single-round FMA, zero implicit contraction, zero MXCSR mutation).
   - Proves `f32_fma_tree16_elf_no_denied_control`: passes `ELF.checkTextNoDeniedControl []`.

All theorems are 100% pure Lean (`Init`-only + `IxCC.*`), zero `sorry`, zero `native_decide`,
zero custom axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512.LeafKernel

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## 1. Unified Static Leaf-Kernel Instruction Vocabulary & Encoding -/

/-- A single 512-bit SIMD body instruction inside a static `zmm0..zmm31` leaf kernel:
either an integer/crypto `Avx512Instr` or an explicit 512-bit AVX-512 `FpInstr`. -/
inductive LeafOp where
  | avx512 (instr : Avx512Instr)
  | fp (instr : Fp.FpInstr)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode one `LeafOp` using the verified `Avx512.encode` or `Fp.encode` encoder. -/
def LeafOp.encode : LeafOp → List UInt8
  | .avx512 i => Avx512.encode i
  | .fp i => Fp.encode i

/-- Canonical addressing check for a `LeafOp`. -/
def LeafOp.canonical : LeafOp → Bool
  | .avx512 i => i.canonical
  | .fp i => i.canonical

/-- Restrict `LeafOp.fp` strictly to the 512-bit EVEX AVX-512 FP subset (banning `ldmxcsr`,
`stmxcsr`, x87, AMX, and non-EVEX legacy/VEX forms inside leaf kernels). -/
def isAvx512FpOp : Fp.FpInstr → Bool
  | .vaddps512 .. | .vaddpd512 .. | .vmulps512 .. | .vmulpd512 ..
  | .vfmadd213ps512 .. | .vfmadd213pd512 ..
  | .vmovups512Load .. | .vmovups512Store .. => true
  | _ => false

/-- Admissible leaf-body instruction predicate: canonical addressing, never `vzeroupper`
(which is emitted solely in the kernel epilogue), and any `fp` op must lie in `isAvx512FpOp`
(hence never `ldmxcsr`/`stmxcsr`). -/
def LeafOp.valid : LeafOp → Bool
  | .avx512 .vzeroupper => false
  | .avx512 i => i.canonical
  | .fp i => isAvx512FpOp i && i.canonical

/-- Independent decoder for one `LeafOp` (tries `Avx512.decode`, then `Fp.decode`). -/
def decodeLeafOp : Decode.Parser LeafOp := fun bytes =>
  match Avx512.decode bytes with
  | some (i, rest) => some (.avx512 i, rest)
  | none =>
      match Fp.decode bytes with
      | some (i, rest) => some (.fp i, rest)
      | none => none

/-- Independently decode a complete static leaf kernel: zero or more `LeafOp`s terminating
strictly in `vzeroupper` (`C5 F8 77`) followed by `ret` (`C3`). -/
def decodeLeafBody : Nat → List UInt8 → Option (List LeafOp × List UInt8)
  | 0, _ => none
  | fuel + 1, bytes =>
      match bytes with
      | 0xC5 :: 0xF8 :: 0x77 :: 0xC3 :: rest => some ([], rest)
      | _ =>
          match decodeLeafOp bytes with
          | some (op, rest) =>
              match decodeLeafBody fuel rest with
              | some (ops, finalRest) => some (op :: ops, finalRest)
              | none => none
          | none => none

/-- Static `zmm0..zmm31` leaf kernel descriptor with guaranteed `vzeroupper; ret` epilogue. -/
structure Kernel where
  /-- Exported System V AMD64 ELF symbol name. -/
  symbol : String
  /-- Statically register-allocated zero-spill `zmm0..zmm31` body instructions. -/
  body : List LeafOp
  /-- Number of pointer/scalar arguments received in SysV GPRs (`rdi, rsi, rdx, rcx, r8, r9`). -/
  argCount : Nat
  /-- Whether the kernel executes hardware FP (`true` for `f32_fma_tree16_zmm`). -/
  usesHwFp : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Epilogue bytes appended unconditionally to every `Kernel`: `vzeroupper` (`C5 F8 77`) + `ret` (`C3`). -/
def epilogueBytes : List UInt8 :=
  Avx512.encode .vzeroupper ++ [0xC3]

theorem epilogueBytes_eq : epilogueBytes = [0xC5, 0xF8, 0x77, 0xC3] := rfl

/-- Emit exact x86-64 machine code for `k`: `body ++ vzeroupper ++ ret`. -/
def Kernel.emitList (k : Kernel) : List UInt8 :=
  k.body.flatMap LeafOp.encode ++ epilogueBytes

/-- Emit exact x86-64 machine code `ByteArray` for `k`. -/
def Kernel.emitBytes (k : Kernel) : ByteArray :=
  ⟨k.emitList.toArray⟩

/-- Kernel body well-formedness: every instruction is valid (`LeafOp.valid`) and
hardware FP ops appear only when `k.usesHwFp = true`. -/
def Kernel.wellFormed (k : Kernel) : Bool :=
  k.body.all fun op =>
    op.valid && (k.usesHwFp || match op with | .avx512 _ => true | .fp _ => false)

/-- Package any `Kernel` as a standalone ELF64 relocatable object (`ELF.Input`) exporting
`k.symbol` at `.text` offset `0`, ready for `ELF.write` / `ELF.writeChecked` or linking
directly into `ThreadShell` / `ProverShell`. -/
def Kernel.toElfInput (k : Kernel) (provenance : ELF.Provenance) : ELF.Input :=
  { encoded := {
      text := k.emitBytes
      blockOffsets := #[0]
      relocations := #[]
    }
    entryBlock := 0
    exportName := k.symbol
    exports := []
    provenance }

/-! ## 2. Exact Encoding Round-Trip & Denied-Control Disjointness Proofs -/

private theorem avx512_encode_starts_0x62 {i : Avx512Instr} (hne : i ≠ .vzeroupper) :
    ∃ p0 p1 p2 tail, Avx512.encode i = 0x62 :: p0 :: p1 :: p2 :: tail := by
  cases i with
  | vzeroupper => exact absurd rfl hne
  | _ => exact ⟨_, _, _, _, rfl⟩

private theorem avx512Fp_encode_starts_0x62 {i : Fp.FpInstr} (hfp : isAvx512FpOp i = true) :
    ∃ p0 p1 p2 tail, Fp.encode i = 0x62 :: p0 :: p1 :: p2 :: tail := by
  cases i <;> simp only [isAvx512FpOp, Bool.false_eq_true] at hfp
  all_goals exact ⟨_, _, _, _, rfl⟩

/-- Any byte sequence beginning with EVEX prefix `0x62` is NEVER flagged by `Fp.isDeniedControlAt`. -/
theorem isDeniedControlAt_evex_none (p0 p1 p2 : UInt8) (tail : List UInt8) :
    Fp.isDeniedControlAt (0x62 :: p0 :: p1 :: p2 :: tail) = none := rfl

/-- `vzeroupper` (`C5 F8 77`) is NEVER flagged by `Fp.isDeniedControlAt`. -/
theorem isDeniedControlAt_vzeroupper_none (rest : List UInt8) :
    Fp.isDeniedControlAt (0xC5 :: 0xF8 :: 0x77 :: rest) = none := rfl

/-- `ret` (`C3`) is NEVER flagged by `Fp.isDeniedControlAt`. -/
theorem isDeniedControlAt_ret_none (rest : List UInt8) :
    Fp.isDeniedControlAt (0xC3 :: rest) = none := rfl

/-- Every valid `LeafOp` emits bytes whose head is never flagged by `Fp.isDeniedControlAt`. -/
theorem leafOp_encode_not_denied {op : LeafOp} (hv : op.valid = true) (rest : List UInt8) :
    Fp.isDeniedControlAt (op.encode ++ rest) = none := by
  cases op with
  | avx512 i =>
      have hne : i ≠ .vzeroupper := by
        intro heq; subst heq; simp [LeafOp.valid] at hv
      obtain ⟨p0, p1, p2, tail, heq⟩ := avx512_encode_starts_0x62 hne
      simp only [LeafOp.encode, heq, List.cons_append]
      exact isDeniedControlAt_evex_none p0 p1 p2 (tail ++ rest)
  | fp i =>
      simp only [LeafOp.valid, Bool.and_eq_true] at hv
      obtain ⟨p0, p1, p2, tail, heq⟩ := avx512Fp_encode_starts_0x62 hv.1
      simp only [LeafOp.encode, heq, List.cons_append]
      exact isDeniedControlAt_evex_none p0 p1 p2 (tail ++ rest)

/-- `Avx512.parseEvex` parses `Fp.encodeFpEvex` identically (both follow Intel SDM 4-byte EVEX). -/
private theorem parseEvex_encodeFpEvex (e : Fp.FpEvex) (rest : List UInt8)
    (hmap : e.map = 1 ∨ e.map = 2 ∨ e.map = 3) (hpp : e.pp < 4) (hvv : e.vvvv < 16) :
    Avx512.parseEvex (Fp.encodeFpEvex e ++ rest) =
      some ({
        map := e.map, pp := e.pp, w := e.w, ll := 2, z := false, bcast := false,
        r := e.r, rp := e.rp, x := e.x, b := e.b, vvvv := e.vvvv, vp := e.vp, aaa := 0
      }, rest) := by
  let emap : EvexMap := match e.map with | 1 => .m0F | 2 => .m0F38 | _ => .m0F3A
  let epp : EvexPP := match e.pp with | 0 => .none | 1 => .p66 | 2 => .pF3 | _ => .pF2
  have hmc : emap.code = e.map := by
    rcases hmap with h | h | h <;> simp [emap, h, EvexMap.code]
  have hpc : epp.code = e.pp := by
    have : e.pp = 0 ∨ e.pp = 1 ∨ e.pp = 2 ∨ e.pp = 3 := by omega
    rcases this with h | h | h | h <;> simp [epp, h, EvexPP.code]
  have heq : Fp.encodeFpEvex e =
      Avx512.encodeEvex {
        map := emap, pp := epp, w := e.w, ll := 2, z := false, bcast := false,
        r := e.r, rp := e.rp, x := e.x, b := e.b, vvvv := e.vvvv, vp := e.vp, aaa := 0
      } := by
    simp [Fp.encodeFpEvex, Avx512.encodeEvex, hmc, hpc]
  rw [heq]
  have hp := Avx512.parseEvex_encodeEvex
    { map := emap, pp := epp, w := e.w, ll := 2, z := false, bcast := false,
      r := e.r, rp := e.rp, x := e.x, b := e.b, vvvv := e.vvvv, vp := e.vp, aaa := 0 }
    rest (show (2 : Nat) < 4 by decide) hvv (show (0 : Nat) < 8 by decide)
  simpa [hmc, hpc] using hp

private theorem fpEvexMemTail_first_mode_ne3 (regField : Nat) (addr : MemAddr) :
    ∃ modrm more, (Fp.fpEvexMemTail regField addr).bytes = modrm :: more ∧
      Decode.modMode modrm ≠ 3 := by
  have hdisp_ne3 : ∀ baseLow d, (Fp.fpEvexDispMode baseLow d).1 < 4 ∧ (Fp.fpEvexDispMode baseLow d).1 ≠ 3 := by
    intro baseLow d; unfold Fp.fpEvexDispMode; split
    · exact ⟨by decide, by decide⟩
    · cases Fp.fpEvexDisp8? d <;> (dsimp only; exact ⟨by decide, by decide⟩)
  have hmod : ∀ m reg rm, m < 4 → Decode.modMode (Encode.modRM m reg rm) = m := by
    intro m reg rm hm; simp only [Decode.modMode, Encode.modRM, UInt8.toNat_ofNat']; omega
  rcases addr with ⟨base, index, scale, disp⟩
  cases base with
  | none =>
      refine ⟨Encode.modRM 0 regField 4, _, by dsimp only [Fp.fpEvexMemTail]; rfl, ?_⟩
      rw [hmod 0 _ _ (by decide)]; decide
  | some g =>
      have ⟨hlt, hne⟩ := hdisp_ne3 (Encode.registerLow (Encode.gprCode g)) disp
      by_cases hs : index.isSome || Encode.registerLow (Encode.gprCode g) == 4
      · refine ⟨Encode.modRM (Fp.fpEvexDispMode (Encode.registerLow (Encode.gprCode g)) disp).1 regField 4,
          _, by simp only [Fp.fpEvexMemTail, hs]; rfl, ?_⟩
        rw [hmod _ _ _ hlt]; exact hne
      · refine ⟨Encode.modRM (Fp.fpEvexDispMode (Encode.registerLow (Encode.gprCode g)) disp).1 regField
          (Encode.registerLow (Encode.gprCode g)), _, by simp only [Fp.fpEvexMemTail, hs]; rfl, ?_⟩
        rw [hmod _ _ _ hlt]; exact hne

/-- `Avx512.decode` strictly rejects all 8 AVX-512 FP opcodes (`0x10`/`0x11`/`0x58`/`0x59`/`0xA8`
under FP map/pp), ensuring unambiguous dispatch in `decodeLeafOp`. -/
theorem avx512_decode_none_of_avx512Fp {i : Fp.FpInstr} (hfp : isAvx512FpOp i = true)
    (rest : List UInt8) :
    Avx512.decode (Fp.encode i ++ rest) = none := by
  have hmod3 : ∀ reg rm, Decode.modMode (Encode.modRM 3 reg rm) = 3 := by
    intro reg rm; simp only [Decode.modMode, Encode.modRM, UInt8.toNat_ofNat']; omega
  cases i with
  | vaddps512 d s1 s2 =>
      simp only [Fp.encode, Fp.encodeEvexZmmRR, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inl rfl) (show (0 : Nat) < 4 by decide) s1.vvvv4_lt]
      simp [Decode.byte, hmod3, Decode.lift, Decode.fail, bind, StateT.bind, pure]
  | vaddpd512 d s1 s2 =>
      simp only [Fp.encode, Fp.encodeEvexZmmRR, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inl rfl) (show (1 : Nat) < 4 by decide) s1.vvvv4_lt]
      simp [Decode.byte, hmod3, Decode.lift, Decode.fail, bind, StateT.bind, pure]
  | vmulps512 d s1 s2 =>
      simp only [Fp.encode, Fp.encodeEvexZmmRR, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inl rfl) (show (0 : Nat) < 4 by decide) s1.vvvv4_lt]
      simp [Decode.byte, hmod3, Decode.lift, Decode.fail, bind, StateT.bind, pure]
  | vmulpd512 d s1 s2 =>
      simp only [Fp.encode, Fp.encodeEvexZmmRR, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inl rfl) (show (1 : Nat) < 4 by decide) s1.vvvv4_lt]
      simp [Decode.byte, hmod3, Decode.lift, Decode.fail, bind, StateT.bind, pure]
  | vfmadd213ps512 d s1 s2 =>
      simp only [Fp.encode, Fp.encodeEvexZmmRR, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) s1.vvvv4_lt]
      simp [Decode.byte, hmod3, Decode.lift, Decode.fail, bind, StateT.bind, pure]
  | vfmadd213pd512 d s1 s2 =>
      simp only [Fp.encode, Fp.encodeEvexZmmRR, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) s1.vvvv4_lt]
      simp [Decode.byte, hmod3, Decode.lift, Decode.fail, bind, StateT.bind, pure]
  | vmovups512Load d a =>
      obtain ⟨modrm, more, hbytes, hne3⟩ := fpEvexMemTail_first_mode_ne3 d.loBit a
      have hne3b : (Decode.modMode modrm == 3) = false := beq_false_of_ne hne3
      simp only [Fp.encode, Fp.encodeEvexZmmMem, hbytes, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inl rfl) (show (0 : Nat) < 4 by decide) (show (0 : Nat) < 16 by decide)]
      simp only [Option.bind_some, bind, StateT.bind, pure, Decode.byte, hne3b,
        Bool.false_eq_true, ↓reduceIte, Bool.or_false,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl,
        Decode.lift, Decode.fail]
      cases Zmm.ofBits d.extBit d.hiBit (Decode.modReg modrm) <;> rfl
  | vmovups512Store a s =>
      obtain ⟨modrm, more, hbytes, hne3⟩ := fpEvexMemTail_first_mode_ne3 s.loBit a
      have hne3b : (Decode.modMode modrm == 3) = false := beq_false_of_ne hne3
      simp only [Fp.encode, Fp.encodeEvexZmmMem, hbytes, List.append_assoc, List.cons_append, List.nil_append]
      change (Avx512.parseEvex _).bind _ = none
      rw [parseEvex_encodeFpEvex _ _ (Or.inl rfl) (show (0 : Nat) < 4 by decide) (show (0 : Nat) < 16 by decide)]
      simp only [Option.bind_some, bind, StateT.bind, pure, Decode.byte, hne3b,
        Bool.false_eq_true, ↓reduceIte, Bool.or_false,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl,
        Decode.lift, Decode.fail]
      cases Zmm.ofBits s.extBit s.hiBit (Decode.modReg modrm) <;> rfl
  | _ => simp [isAvx512FpOp] at hfp

/-- **Single-Instruction `LeafOp` Round-Trip**: every valid `LeafOp` decodes back losslessly. -/
theorem decodeLeafOp_encode {op : LeafOp} (hv : op.valid = true) (rest : List UInt8) :
    decodeLeafOp (op.encode ++ rest) = some (op, rest) := by
  cases op with
  | avx512 i =>
      have hcan : i.canonical = true := by
        cases i <;> simp [LeafOp.valid] at hv <;> exact hv
      unfold decodeLeafOp LeafOp.encode
      rw [Avx512.decode_encode i hcan rest]
  | fp i =>
      simp only [LeafOp.valid, Bool.and_eq_true] at hv
      unfold decodeLeafOp LeafOp.encode
      rw [avx512_decode_none_of_avx512Fp hv.1 rest, Fp.decode_encode i hv.2 rest]

private theorem decodeLeafBody_encode_aux :
    ∀ (ops : List LeafOp), (∀ op ∈ ops, op.valid = true) → ∀ rest : List UInt8,
      decodeLeafBody (ops.length + 1) (ops.flatMap LeafOp.encode ++ (epilogueBytes ++ rest)) =
        some (ops, rest)
  | [], _, rest => by
      simp [decodeLeafBody, epilogueBytes_eq]
  | op :: ops, hall, rest => by
      have hv : op.valid = true := hall op (List.mem_cons_self ..)
      have hrest : ∀ o ∈ ops, o.valid = true := fun o ho => hall o (List.mem_cons_of_mem _ ho)
      have h0x62 : ∃ p0 p1 p2 t, op.encode = 0x62 :: p0 :: p1 :: p2 :: t := by
        cases op with
        | avx512 i =>
            have hne : i ≠ .vzeroupper := by intro heq; subst heq; simp [LeafOp.valid] at hv
            exact avx512_encode_starts_0x62 hne
        | fp i =>
            simp only [LeafOp.valid, Bool.and_eq_true] at hv
            exact avx512Fp_encode_starts_0x62 hv.1
      obtain ⟨p0, p1, p2, t, heq⟩ := h0x62
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
      have hhead : decodeLeafBody (ops.length + 1 + 1)
          (op.encode ++ (ops.flatMap LeafOp.encode ++ (epilogueBytes ++ rest))) =
          match decodeLeafOp (op.encode ++ (ops.flatMap LeafOp.encode ++ (epilogueBytes ++ rest))) with
          | some (o, r) =>
              match decodeLeafBody (ops.length + 1) r with
              | some (os, fr) => some (o :: os, fr)
              | none => none
          | none => none := by
        rw [heq]; rfl
      rw [hhead, decodeLeafOp_encode hv]
      dsimp only
      rw [decodeLeafBody_encode_aux ops hrest rest]

/-- **Full Leaf-Kernel Encode/Decode Round-Trip (`leafKernel_decode_encode`)**:
for ANY well-formed `k : Kernel`, decoding `k.emitList ++ rest` recovers the exact `k.body`
instruction list followed by `vzeroupper; ret` with zero leftover corruption. -/
theorem leafKernel_decode_encode (k : Kernel) (hwf : k.wellFormed = true) (rest : List UInt8) :
    decodeLeafBody (k.body.length + 1) (k.emitList ++ rest) = some (k.body, rest) := by
  have hall : ∀ op ∈ k.body, op.valid = true := by
    intro op hmem
    simp only [Kernel.wellFormed, List.all_eq_true, Bool.and_eq_true] at hwf
    exact (hwf op hmem).1
  unfold Kernel.emitList
  rw [List.append_assoc]
  exact decodeLeafBody_encode_aux k.body hall rest

/-- Exact byte offsets of every instruction boundary in `k.emitList` (body instructions,
plus `vzeroupper` at `bodyLen` and `ret` at `bodyLen + 3`). -/
def instructionBoundaryOffsets (ops : List LeafOp) (base : Nat := 0) : List Nat :=
  match ops with
  | [] => [base, base + 3]
  | op :: rest => base :: instructionBoundaryOffsets rest (base + op.encode.length)

private theorem no_denied_at_boundaries :
    ∀ (ops : List LeafOp) (pre : List UInt8) (suf : List UInt8),
      (∀ op ∈ ops, op.valid = true) →
      ∀ off ∈ instructionBoundaryOffsets ops pre.length,
        Fp.isDeniedControlAt ((pre ++ ops.flatMap LeafOp.encode ++ epilogueBytes ++ suf).drop off) = none
  | [], pre, suf, _, off, hmem => by
      simp only [instructionBoundaryOffsets, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [List.flatMap_nil, List.append_nil, List.append_assoc, List.drop_left, epilogueBytes_eq]
        exact isDeniedControlAt_vzeroupper_none (0xC3 :: suf)
      · have heq : pre ++ ([] : List LeafOp).flatMap LeafOp.encode ++ epilogueBytes ++ suf =
            (pre ++ [0xC5, 0xF8, 0x77]) ++ (0xC3 :: suf) := by
          simp [epilogueBytes_eq, List.append_assoc]
        have hlen : (pre ++ [0xC5, 0xF8, 0x77]).length = pre.length + 3 := by simp
        rw [heq, ← hlen, List.drop_left]
        exact isDeniedControlAt_ret_none suf
  | op :: ops, pre, suf, hall, off, hmem => by
      simp only [instructionBoundaryOffsets, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · have h1 : pre ++ (op :: ops).flatMap LeafOp.encode ++ epilogueBytes ++ suf =
            pre ++ (op.encode ++ (ops.flatMap LeafOp.encode ++ epilogueBytes ++ suf)) := by
          simp [List.append_assoc]
        rw [h1, List.drop_left]
        exact leafOp_encode_not_denied (hall op (List.mem_cons_self ..)) _
      · have h1 : pre ++ (op :: ops).flatMap LeafOp.encode ++ epilogueBytes ++ suf =
            (pre ++ op.encode) ++ ops.flatMap LeafOp.encode ++ epilogueBytes ++ suf := by
          simp [List.append_assoc]
        have hlen : (pre ++ op.encode).length = pre.length + op.encode.length := List.length_append ..
        rw [h1]
        exact no_denied_at_boundaries ops (pre ++ op.encode) suf
          (fun o ho => hall o (List.mem_cons_of_mem _ ho)) off (by rw [hlen]; exact htail)

/-- **Denied-Control Safety Theorem (`leafKernel_no_denied_control`)**:
for ANY well-formed `k : Kernel`, at EVERY instruction boundary offset of `k.emitList`
(every body EVEX instruction, `vzeroupper`, and `ret`), `Fp.isDeniedControlAt` is `none`
(zero `ldmxcsr`, `stmxcsr`, `vldmxcsr`, `vstmxcsr`, `fldcw`, `fxrstor`, `xrstor`, x87, or AMX!). -/
theorem leafKernel_no_denied_control (k : Kernel) (hwf : k.wellFormed = true) :
    ∀ off ∈ instructionBoundaryOffsets k.body 0,
      Fp.isDeniedControlAt (k.emitList.drop off) = none := by
  have hall : ∀ op ∈ k.body, op.valid = true := by
    intro op hmem
    simp only [Kernel.wellFormed, List.all_eq_true, Bool.and_eq_true] at hwf
    exact (hwf op hmem).1
  have h := no_denied_at_boundaries k.body [] [] hall
  simpa [Kernel.emitList] using h

private theorem byteArray_toList_eq_data_lk (bs : ByteArray) : bs.toList = bs.data.toList := by
  have hloop : ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
        intro i r h
        unfold ByteArray.toList.loop
        rw [ite_eq_right (show ¬ i < bs.size by omega)]
        rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
          List.append_nil]
    | succ k ih =>
        intro i r h
        have hi : i < bs.size := by omega
        unfold ByteArray.toList.loop
        rw [ite_eq_left hi, ih (i + 1) _ (by omega),
          List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        congr 2
        simp [ByteArray.get!, getElem!_pos bs.data i hi]
  unfold ByteArray.toList
  rw [hloop _ 0 [] rfl]
  simp

/-- **Epilogue Theorem (`leafKernel_ends_vzeroupper_ret`)**:
for ANY `k : Kernel`, `k.emitBytes` has length `≥ 4`, its final 4 bytes are `[0xC5, 0xF8, 0x77, 0xC3]`,
`Avx512.decodeAt` decodes `.vzeroupper` (length 3) at `size - 4`, and `Decode.decodeAt` decodes
`Decode.Operation.ret` (length 1) at `size - 1`! -/
theorem leafKernel_ends_vzeroupper_ret (k : Kernel) :
    4 ≤ k.emitBytes.size ∧
    k.emitList.drop (k.emitList.length - 4) = [0xC5, 0xF8, 0x77, 0xC3] ∧
    Avx512.decodeAt k.emitBytes (k.emitBytes.size - 4) = some ⟨.vzeroupper, 3⟩ ∧
    Decode.decodeAt k.emitBytes (k.emitBytes.size - 1) = some ⟨Decode.Operation.ret, 1⟩ := by
  let pre := k.body.flatMap LeafOp.encode
  have hsz : k.emitBytes.size = pre.length + 4 := by
    simp [Kernel.emitBytes, Kernel.emitList, epilogueBytes_eq, ByteArray.size, pre]
  have hlen : k.emitList.length = pre.length + 4 := by
    simp [Kernel.emitList, epilogueBytes_eq, pre]
  have hdrop4 : k.emitList.drop (k.emitList.length - 4) = [0xC5, 0xF8, 0x77, 0xC3] := by
    rw [hlen, Nat.add_sub_cancel]
    simp [Kernel.emitList, epilogueBytes_eq, pre]
  refine ⟨by omega, hdrop4, ?_, ?_⟩
  · have hpre := Avx512.decodeAt_encode_prefix .vzeroupper rfl pre [0xC3]
    have heq : (⟨(pre ++ Avx512.encode .vzeroupper ++ [0xC3]).toArray⟩ : ByteArray) = k.emitBytes := by
      simp [Kernel.emitBytes, Kernel.emitList, epilogueBytes, List.append_assoc, pre]
    rw [hsz, Nat.add_sub_cancel, ← heq]
    exact hpre
  · unfold Decode.decodeAt
    have hnotge : ¬ (k.emitBytes.size - 1 ≥ k.emitBytes.size) := by omega
    have hdrop1 : k.emitBytes.data.toList.drop (k.emitBytes.size - 1) = [0xC3] := by
      have heq : k.emitBytes.data.toList = (pre ++ [0xC5, 0xF8, 0x77]) ++ [0xC3] := by
        simp [Kernel.emitBytes, Kernel.emitList, epilogueBytes_eq, List.append_assoc, pre]
      have hpos : k.emitBytes.size - 1 = (pre ++ [0xC5, 0xF8, 0x77]).length := by
        rw [hsz]; simp
      rw [heq, hpos, List.drop_left]
    simp only [hnotge, ↓reduceIte, hdrop1]
    decide

/-! ## 3. System V AMD64 Callee-Saved GPR & Flag Preservation Proofs -/

/-- The 6 System V AMD64 ABI callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) plus `rsp`. -/
def sysvCalleeSavedGprs : List GPR :=
  [.rbx, .rbp, .rsp, .r12, .r13, .r14, .r15]

/-- Execute a list of pure `Avx512Instr` instructions on `Avx512State`. -/
def execAvx512List : List Avx512Instr → Avx512State → Except Avx512Fault Avx512State
  | [], st => .ok st
  | i :: is, st => do
      let st' ← Avx512State.execInstr i st
      execAvx512List is st'

/-- Execute a list of `Fp.FpInstr` instructions on `Fp.FpState`. -/
def execFpList (sem : Fp.FpSemantics) : List Fp.FpInstr → Fp.FpState → Except MemoryFault Fp.FpState
  | [], st => .ok st
  | i :: is, st => do
      let st' ← Fp.execFpInstr sem i st
      execFpList sem is st'

/-- **Integer AVX-512 Leaf ABI Preservation (`execAvx512List_preserves_gprs_flags`)**:
executing ANY sequence of `Avx512Instr`s (including `vzeroupper`) preserves ALL 16 GPRs
(hence every SysV AMD64 callee-saved GPR `rbx, rbp, rsp, r12..r15`) AND all condition flags,
directly via `Avx512.execInstr_preserves_gprs_flags`! -/
theorem execAvx512List_preserves_gprs_flags :
    ∀ (is : List Avx512Instr) {st st' : Avx512State},
      execAvx512List is st = .ok st' →
      st'.core.registers = st.core.registers ∧ st'.flags = st.flags
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | i :: is, st, st', h => by
      simp only [execAvx512List, bind, Except.bind] at h
      cases h1 : Avx512State.execInstr i st with
      | error e => rw [h1] at h; cases h
      | ok mid =>
          rw [h1] at h
          have hp1 := Avx512.execInstr_preserves_gprs_flags h1
          have hp2 := execAvx512List_preserves_gprs_flags is h
          exact ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2.2⟩

/-- **FP AVX-512 Leaf ABI & MXCSR Preservation (`execFpList_preserves_gprs_mxcsr`)**:
executing ANY sequence of non-MXCSR-control `Fp.FpInstr`s preserves ALL 16 GPRs (hence every
SysV callee-saved GPR), all memory permissions, AND `FpState.mxcsr` (`0x1F80`), directly via
`Fp.execFpInstr_preserves_gprs_perms` and `Fp.execFpInstr_preserves_mxcsr`! -/
theorem execFpList_preserves_gprs_mxcsr (sem : Fp.FpSemantics) :
    ∀ (is : List Fp.FpInstr),
      (∀ i ∈ is, i.isMxcsrControl = false) →
      ∀ {st st' : Fp.FpState},
        execFpList sem is st = .ok st' →
        st'.gprs = st.gprs ∧
        st'.mxcsr = st.mxcsr ∧
        st'.mem.readable = st.mem.readable ∧
        st'.mem.writable = st.mem.writable
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  | i :: is, hnm, st, st', h => by
      simp only [execFpList, bind, Except.bind] at h
      cases h1 : Fp.execFpInstr sem i st with
      | error e => rw [h1] at h; cases h
      | ok mid =>
          rw [h1] at h
          have hi : i.isMxcsrControl = false := hnm i (List.mem_cons_self ..)
          have hne : ∀ addr, i ≠ .ldmxcsr addr := by
            intro addr heq; subst heq; simp [Fp.FpInstr.isMxcsrControl] at hi
          have hp1 := Fp.execFpInstr_preserves_gprs_perms sem i st mid h1
          have hmx1 := Fp.execFpInstr_preserves_mxcsr sem i st mid hne h1
          have hp2 := execFpList_preserves_gprs_mxcsr sem is (fun x hx => hnm x (List.mem_cons_of_mem _ hx)) h
          exact ⟨hp2.1.trans hp1.1, hp2.2.1.trans hmx1, hp2.2.2.1.trans hp1.2.1, hp2.2.2.2.trans hp1.2.2⟩

/-- Extract pure `Avx512Instr` body + `.vzeroupper` when `k.usesHwFp = false`. -/
def Kernel.avx512Seq (k : Kernel) : List Avx512Instr :=
  k.body.filterMap (fun | .avx512 i => some i | .fp _ => none) ++ [.vzeroupper]

/-- Extract pure `Fp.FpInstr` body for an FP leaf kernel. -/
def Kernel.fpSeq (k : Kernel) : List Fp.FpInstr :=
  k.body.filterMap (fun | .fp i => some i | .avx512 _ => none)

/-- **Callee-Saved GPR Preservation Theorem (`leafKernel_preserves_callee_saved`)**:
for ANY well-formed `k : Kernel`:
- Integer SIMD kernels (`k.usesHwFp = false`) preserve EVERY GPR `r ∈ sysvCalleeSavedGprs`
  (in fact all 16 GPRs) and all condition flags through `execAvx512List k.avx512Seq`;
- FP SIMD kernels (`k.usesHwFp = true`) preserve EVERY GPR `r ∈ sysvCalleeSavedGprs`, memory
  permissions, AND `mxcsr` (`0x1F80`) through `execFpList sem k.fpSeq` (and `vzeroupper`
  preserves all GPRs and flags). -/
theorem leafKernel_preserves_callee_saved (k : Kernel) (hwf : k.wellFormed = true) :
    (∀ {st st' : Avx512State}, execAvx512List k.avx512Seq st = .ok st' →
      (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧
      st'.flags = st.flags) ∧
    (∀ (sem : Fp.FpSemantics) {st st' : Fp.FpState}, execFpList sem k.fpSeq st = .ok st' →
      (∀ r ∈ sysvCalleeSavedGprs, st'.gprs r = st.gprs r) ∧
      st'.mxcsr = st.mxcsr) := by
  constructor
  · intro st st' h
    have hp := execAvx512List_preserves_gprs_flags k.avx512Seq h
    exact ⟨fun r _ => by simp [Core.readReg, hp.1], hp.2⟩
  · intro sem st st' h
    have hnm : ∀ i ∈ k.fpSeq, i.isMxcsrControl = false := by
      intro i hi
      simp only [Kernel.fpSeq, List.mem_filterMap] at hi
      obtain ⟨op, hmem, hop⟩ := hi
      cases op with
      | avx512 _ => cases hop
      | fp f =>
          cases hop
          simp only [Kernel.wellFormed, List.all_eq_true, Bool.and_eq_true] at hwf
          have hfv := (hwf (.fp i) hmem).1
          simp only [LeafOp.valid, Bool.and_eq_true] at hfv
          cases i <;> simp [isAvx512FpOp] at hfv <;> rfl
    have hp := execFpList_preserves_gprs_mxcsr sem k.fpSeq hnm h
    exact ⟨fun r _ => by rw [hp.1], hp.2.1⟩

/-! ## 4. Kernel 1: 8-Way Vertical `BLAKE2b-512` (`blake2b512_compress_8way_zmm`) -/

private def memBaseDisp (base : GPR) (disp : Nat) : MemAddr :=
  { base := some base, index := none, scale := .one, displacement := UInt32.ofNat disp }

private theorem memBaseDisp_canonical (base : GPR) (disp : Nat) :
    (memBaseDisp base disp).canonical = true := rfl

private def zmmOfNat (n : Nat) : Zmm :=
  (Zmm.ofCode? n).getD .zmm0

/-- 14-instruction RFC 7693 8-way vertical `BLAKE2b-512` quarter-round `G(a, b, c, d, x, y)`:
uses `vpaddq`, `vpxorq`, and single-instruction EVEX `vprorqImm` (`32, 24, 16, 63`) with
zero temporary registers and zero spills. -/
def blake2bG8Way (a b c d x y : Zmm) : List Avx512Instr :=
  [ .vpaddq a a b,
    .vpaddq a a x,
    .vpxorq d d a,
    .vprorqImm d d 32,
    .vpaddq c c d,
    .vpxorq b b c,
    .vprorqImm b b 24,
    .vpaddq a a b,
    .vpaddq a a y,
    .vpxorq d d a,
    .vprorqImm d d 16,
    .vpaddq c c d,
    .vpxorq b b c,
    .vprorqImm b b 63 ]

/-- **Exact RFC 7693 Quarter-Round `G` Soundness Theorem (`blake2bG8Way_sound`)**:
for any 6 pairwise distinct `Zmm` registers `(a, b, c, d, x, y)` and any `Avx512State`,
executing `blake2bG8Way a b c d x y` succeeds deterministically and transforms EVERY lane
`k : Fin 8` of `(a, b, c, d)` identically to `IxCC.Crypto.B2M16.mix`! -/
theorem blake2bG8Way_sound {a b c d x y : Zmm}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hax : a ≠ x) (hay : a ≠ y)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbx : b ≠ x) (hby : b ≠ y)
    (hcd : c ≠ d) (hcx : c ≠ x) (hcy : c ≠ y)
    (hdx : d ≠ x) (hdy : d ≠ y)
    (st : Avx512State) :
    ∃ st' : Avx512State,
      execAvx512List (blake2bG8Way a b c d x y) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧
      st'.flags = st.flags ∧
      (∀ k : Fin 8,
        (lane64_512 (st'.readZmm a) k,
         lane64_512 (st'.readZmm b) k,
         lane64_512 (st'.readZmm c) k,
         lane64_512 (st'.readZmm d) k) =
        IxCC.Crypto.B2M16.mix
          (lane64_512 (st.readZmm a) k)
          (lane64_512 (st.readZmm b) k)
          (lane64_512 (st.readZmm c) k)
          (lane64_512 (st.readZmm d) k)
          (lane64_512 (st.readZmm x) k)
          (lane64_512 (st.readZmm y) k)) := by
  have hrot32 : ∀ v k, lane64_512 (vec512Ror64 v 32) k = IxCC.Crypto.B2M16.rotR64 (lane64_512 v k) 32 :=
    fun v k => Avx512.lane64_vprorq_exact v 32 (by decide) (by decide) k
  have hrot24 : ∀ v k, lane64_512 (vec512Ror64 v 24) k = IxCC.Crypto.B2M16.rotR64 (lane64_512 v k) 24 :=
    fun v k => Avx512.lane64_vprorq_exact v 24 (by decide) (by decide) k
  have hrot16 : ∀ v k, lane64_512 (vec512Ror64 v 16) k = IxCC.Crypto.B2M16.rotR64 (lane64_512 v k) 16 :=
    fun v k => Avx512.lane64_vprorq_exact v 16 (by decide) (by decide) k
  have hrot63 : ∀ v k, lane64_512 (vec512Ror64 v 63) k = IxCC.Crypto.B2M16.rotR64 (lane64_512 v k) 63 :=
    fun v k => Avx512.lane64_vprorq_exact v 63 (by decide) (by decide) k
  have hread_set_eq : ∀ (s : Avx512State) r v, (s.setZmm r v).readZmm r = v := by
    intro s r v; simp [Avx512State.readZmm, Avx512State.setZmm]
  have hread_set_ne : ∀ (s : Avx512State) {r₁ r₂ : Zmm}, r₂ ≠ r₁ → ∀ v, (s.setZmm r₁ v).readZmm r₂ = s.readZmm r₂ := by
    intro s r₁ r₂ hne v; simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]
  have hba := hab.symm; have hca := hac.symm; have hda := had.symm; have hxa := hax.symm; have hya := hay.symm
  have hcb := hbc.symm; have hdb := hbd.symm; have hxb := hbx.symm; have hyb := hby.symm
  have hdc := hcd.symm; have hxc := hcx.symm; have hyc := hcy.symm
  have hxd := hdx.symm; have hyd := hdy.symm
  refine ⟨_, rfl, ?_, ?_, fun k => ?_⟩
  · exact (execAvx512List_preserves_gprs_flags (blake2bG8Way a b c d x y) rfl).1
  · exact (execAvx512List_preserves_gprs_flags (blake2bG8Way a b c d x y) rfl).2
  · simp only [hread_set_eq, hread_set_ne _ hab, hread_set_ne _ hac, hread_set_ne _ had,
      hread_set_ne _ hbc, hread_set_ne _ hbd, hread_set_ne _ hcd,
      hread_set_ne _ hba, hread_set_ne _ hca, hread_set_ne _ hda, hread_set_ne _ hxa,
      hread_set_ne _ hya, hread_set_ne _ hcb, hread_set_ne _ hdb,
      hread_set_ne _ hyb, hread_set_ne _ hdc, hread_set_ne _ hyc,
      hread_set_ne _ hyd,
      Avx512.lane64_vpaddq, Avx512.lane64_vpxorq, hrot32, hrot24, hrot16, hrot63,
      IxCC.Crypto.B2M16.mix]

/-- RFC 7693 §2.7 `SIGMA[r % 10]` message word permutation indices. -/
def blake2bSigmaIdx (r : Nat) : List Nat :=
  match r % 10 with
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | 1 => [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]
  | 2 => [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]
  | 3 => [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]
  | 4 => [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]
  | 5 => [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]
  | 6 => [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]
  | 7 => [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]
  | 8 => [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]
  | _ => [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]

/-- One full RFC 7693 round (`4` column `G`s + `4` diagonal `G`s) over `v[0..15] = zmm0..15`
and `m[0..15] = zmm16..31`. -/
def blake2bRound8Way (r : Nat) : List Avx512Instr :=
  let s := blake2bSigmaIdx r
  let m (i : Nat) : Zmm := zmmOfNat (16 + s.getD i 0)
  blake2bG8Way .zmm0 .zmm4 .zmm8  .zmm12 (m 0)  (m 1)  ++
  blake2bG8Way .zmm1 .zmm5 .zmm9  .zmm13 (m 2)  (m 3)  ++
  blake2bG8Way .zmm2 .zmm6 .zmm10 .zmm14 (m 4)  (m 5)  ++
  blake2bG8Way .zmm3 .zmm7 .zmm11 .zmm15 (m 6)  (m 7)  ++
  blake2bG8Way .zmm0 .zmm5 .zmm10 .zmm15 (m 8)  (m 9)  ++
  blake2bG8Way .zmm1 .zmm6 .zmm11 .zmm12 (m 10) (m 11) ++
  blake2bG8Way .zmm2 .zmm7 .zmm8  .zmm13 (m 12) (m 13) ++
  blake2bG8Way .zmm3 .zmm4 .zmm9  .zmm14 (m 14) (m 15)

/-- **Standalone 8-Way `BLAKE2b-512` Quarter-Round Leaf Kernel (`blake2b512_g_8way_zmm`)**:
System V AMD64 ABI `(state4_ptr : rdi, msg2_ptr : rsi)`:
- Loads `a, b, c, d` from `[rdi + 0..192]` (`4 × 64 B`) into `zmm0..zmm3`,
  `x, y` from `[rsi + 0..64]` (`2 × 64 B`) into `zmm4..zmm5`;
- Runs 14-instruction `blake2bG8Way`;
- Stores updated `a, b, c, d` back to `[rdi + 0..192]`; ends with `vzeroupper; ret`. -/
def blake2b512_g_8way_zmm : Kernel :=
  let loads : List Avx512Instr :=
    [ .vmovdqu64Load .zmm0 (memBaseDisp .rdi 0),
      .vmovdqu64Load .zmm1 (memBaseDisp .rdi 64),
      .vmovdqu64Load .zmm2 (memBaseDisp .rdi 128),
      .vmovdqu64Load .zmm3 (memBaseDisp .rdi 192),
      .vmovdqu64Load .zmm4 (memBaseDisp .rsi 0),
      .vmovdqu64Load .zmm5 (memBaseDisp .rsi 64) ]
  let stores : List Avx512Instr :=
    [ .vmovdqu64Store (memBaseDisp .rdi 0)   .zmm0,
      .vmovdqu64Store (memBaseDisp .rdi 64)  .zmm1,
      .vmovdqu64Store (memBaseDisp .rdi 128) .zmm2,
      .vmovdqu64Store (memBaseDisp .rdi 192) .zmm3 ]
  { symbol := "blake2b512_g_8way_zmm"
    body := (loads ++ blake2bG8Way .zmm0 .zmm1 .zmm2 .zmm3 .zmm4 .zmm5 ++ stores).map LeafOp.avx512
    argCount := 2
    usesHwFp := false }

/-- **Full 12-Round 8-Way Vertical `BLAKE2b-512` Compression Leaf Kernel (`blake2b512_compress_8way_zmm`)**:
System V AMD64 ABI `(v_init_ptr : rdi, m_ptr : rsi, h_out_ptr : rdx)`:
- `[rdi + 64*i]` (`i = 0..15`): 16 transposed working-state vectors `v[0..15]` (`v[0..7] = h[0..7]`,
  `v[8..15] = IV[0..7] ^ (tLo, tHi, f0, 0)`) for 8 independent instances;
- `[rsi + 64*i]` (`i = 0..15`): 16 transposed message-block vectors `m[0..15]`;
- Executes all **12 RFC 7693 rounds** entirely in `zmm0..zmm31` (zero stack spills, zero GPR writes);
- Finalizes `h_out[i] := h_in[i] ^ v[i] ^ v[i+8]` (`i = 0..7`) and stores to `[rdx + 64*i]`;
- Ends with `vzeroupper; ret`. -/
def blake2b512_compress_8way_zmm : Kernel :=
  let loadV : List Avx512Instr :=
    (List.range 16).map fun i => .vmovdqu64Load (zmmOfNat i) (memBaseDisp .rdi (64 * i))
  let loadM : List Avx512Instr :=
    (List.range 16).map fun i => .vmovdqu64Load (zmmOfNat (16 + i)) (memBaseDisp .rsi (64 * i))
  let rounds : List Avx512Instr :=
    (List.range 12).flatMap blake2bRound8Way
  let finalize : List Avx512Instr :=
    (List.range 8).flatMap fun i =>
      let vi := zmmOfNat i
      let vi8 := zmmOfNat (i + 8)
      let hi := zmmOfNat (16 + i)
      [ .vpxorq vi vi vi8,
        .vmovdqu64Load hi (memBaseDisp .rdi (64 * i)),
        .vpxorq vi vi hi,
        .vmovdqu64Store (memBaseDisp .rdx (64 * i)) vi ]
  { symbol := "blake2b512_compress_8way_zmm"
    body := (loadV ++ loadM ++ rounds ++ finalize).map LeafOp.avx512
    argCount := 3
    usesHwFp := false }

/-! ## 5. Kernel 2: 8-Way Canonical Goldilocks NTT Butterfly (`goldilocks_butterfly_8way_zmm`) -/

/-- Goldilocks prime $p = 2^{64} - 2^{32} + 1$. -/
def goldilocksP : UInt64 := 0xFFFFFFFF00000001
/-- Goldilocks reduction constant $\varepsilon = 2^{32} - 1$ ($2^{64} \equiv \varepsilon \pmod p$). -/
def goldilocksEps : UInt64 := 0x00000000FFFFFFFF

/-- Branchless 64-bit unsigned borrow correction: sets `out := (a - b) - borrow(a, b) * eps`,
using scratch registers `t0, t1, t2` (`allOnes` in `zmm31`, `eps` in `zmm29`). -/
private def goldilocksSubWithBorrowEps (out a b t0 t1 t2 zEps zOnes : Zmm) : List Avx512Instr :=
  [ .vpsubq out a b,
    .vpxorq t0 a zOnes,
    .vpandq t1 t0 b,
    .vporq  t2 t0 b,
    .vpandq t2 t2 out,
    .vporq  t1 t1 t2,
    .vpsrlqImm t1 t1 63,
    .vpmullq t1 t1 zEps,
    .vpsubq out out t1 ]

/-- Branchless 64-bit unsigned carry correction: sets `out := (a + b) + carry(a, b) * eps`,
using scratch registers `t0, t1, t2` (`allOnes` in `zmm31`, `eps` in `zmm29`). -/
private def goldilocksAddWithCarryEps (out a b t0 t1 t2 zEps zOnes : Zmm) : List Avx512Instr :=
  [ .vpaddq out a b,
    .vpandq t0 a b,
    .vporq  t1 a b,
    .vpxorq t2 out zOnes,
    .vpandq t1 t1 t2,
    .vporq  t0 t0 t1,
    .vpsrlqImm t0 t0 63,
    .vpmullq t0 t0 zEps,
    .vpaddq out out t0 ]

/-- Branchless canonical reduction `out := if x < p then x else x - p`,
using scratch registers `t0, t1, t2, t3` (`zero` in `zmm28`, `p` in `zmm30`, `allOnes` in `zmm31`). -/
private def goldilocksCanon (out x t0 t1 t2 t3 zZero zP zOnes : Zmm) : List Avx512Instr :=
  [ .vpsubq t0 x zP,
    .vpxorq t1 x zOnes,
    .vpandq t2 t1 zP,
    .vporq  t3 t1 zP,
    .vpandq t3 t3 t0,
    .vporq  t2 t2 t3,
    .vpsrlqImm t2 t2 63,
    .vpsubq t2 zZero t2,
    .vpxorq t3 x t0,
    .vpandq t3 t3 t2,
    .vpxorq out t0 t3 ]

/-- **8-Way Canonical Goldilocks NTT Cooley–Tukey Butterfly Leaf Kernel (`goldilocks_butterfly_8way_zmm`)**:
System V AMD64 ABI `(u_ptr : rdi, v_ptr : rsi, twiddle_ptr : rdx, consts_ptr : rcx)`:
- `[rdi + 0]`: 8×`UInt64` `u[0..7]` (`< p`, overwritten with `(u + v * w) % p`);
- `[rsi + 0]`: 8×`UInt64` `v[0..7]` (`< p`, overwritten with `(u - v * w) % p`);
- `[rdx + 0]`: 8×`UInt64` twiddle factors `w[0..7]` (`< p`);
- `[rcx + 0]`: `goldilocksEps = 0x00000000FFFFFFFF`, `[rcx + 8]`: `goldilocksP = 0xFFFFFFFF00000001`,
  `[rcx + 16]`: `allOnes = 0xFFFFFFFFFFFFFFFF`;
- 100% branchless, zero-spill, zero-mask-register, constant-time EVEX `zmm0..zmm31` kernel;
- Ends with `vzeroupper; ret`. -/
private def goldilocksPrelude : List Avx512Instr :=
  [ .vmovdqu64Load .zmm0 (memBaseDisp .rdi 0),       -- u
    .vmovdqu64Load .zmm1 (memBaseDisp .rsi 0),       -- v
    .vmovdqu64Load .zmm2 (memBaseDisp .rdx 0),       -- w
    .vpxorq .zmm28 .zmm28 .zmm28,                    -- 0
    .vpbroadcastqMem .zmm29 (memBaseDisp .rcx 0),    -- eps = 2^32 - 1
    .vpbroadcastqMem .zmm30 (memBaseDisp .rcx 8),    -- p   = 2^64 - 2^32 + 1
    .vpbroadcastqMem .zmm31 (memBaseDisp .rcx 16) ]  -- allOnes = ~0

/-- Exact 64×64 → 128-bit product (`hi = zmm11`, `lo = zmm10`) of `zmm1 * zmm2` via 32-bit limbs. -/
private def goldilocksMul128 : List Avx512Instr :=
  [ .vpandq .zmm3 .zmm1 .zmm29,       -- v0
    .vpsrlqImm .zmm4 .zmm1 32,        -- v1
    .vpandq .zmm5 .zmm2 .zmm29,       -- w0
    .vpsrlqImm .zmm6 .zmm2 32,        -- w1
    .vpmullq .zmm7  .zmm3 .zmm5,      -- p00 = v0 * w0
    .vpmullq .zmm8  .zmm3 .zmm6,      -- p01 = v0 * w1
    .vpmullq .zmm9  .zmm4 .zmm5,      -- p10 = v1 * w0
    .vpmullq .zmm11 .zmm4 .zmm6,      -- p11 = v1 * w1
    .vpsrlqImm .zmm12 .zmm7 32,       -- p00 >> 32
    .vpandq .zmm13 .zmm8 .zmm29,      -- p01 & eps
    .vpandq .zmm14 .zmm9 .zmm29,      -- p10 & eps
    .vpaddq .zmm12 .zmm12 .zmm13,
    .vpaddq .zmm12 .zmm12 .zmm14,     -- m0
    .vpandq .zmm13 .zmm7 .zmm29,      -- p00 & eps
    .vpsllqImm .zmm14 .zmm12 32,      -- m0 << 32
    .vporq .zmm10 .zmm13 .zmm14,      -- lo = (p00 & eps) | (m0 << 32)
    .vpsrlqImm .zmm13 .zmm8 32,       -- p01 >> 32
    .vpsrlqImm .zmm14 .zmm9 32,       -- p10 >> 32
    .vpsrlqImm .zmm15 .zmm12 32,      -- m0 >> 32
    .vpaddq .zmm11 .zmm11 .zmm13,
    .vpaddq .zmm11 .zmm11 .zmm14,
    .vpaddq .zmm11 .zmm11 .zmm15 ]    -- hi

/-- Exact Goldilocks reduction of `(hi = zmm11, lo = zmm10) mod p` → canonical `vw < p` in `zmm1`. -/
private def goldilocksReduce128 : List Avx512Instr :=
  [ .vpandq .zmm12 .zmm11 .zmm29,     -- hi0 = hi & eps
    .vpsrlqImm .zmm13 .zmm11 32 ] ++  -- hi1 = hi >> 32
  goldilocksSubWithBorrowEps .zmm14 .zmm10 .zmm13 .zmm15 .zmm16 .zmm17 .zmm29 .zmm31 ++ -- t0 = lo - hi1 (mod p)
  [ .vpmullq .zmm12 .zmm12 .zmm29 ] ++ -- t1 = hi0 * eps
  goldilocksAddWithCarryEps .zmm15 .zmm14 .zmm12 .zmm16 .zmm17 .zmm18 .zmm29 .zmm31 ++ -- s = t0 + t1 (mod p)
  goldilocksCanon .zmm1 .zmm15 .zmm16 .zmm17 .zmm18 .zmm19 .zmm28 .zmm30 .zmm31 -- canonical vw < p

/-- Register-level butterfly arithmetic: `u' = (u + vw) % p` in `zmm20`, `v' = (u - vw) % p` in `zmm21`. -/
private def goldilocksButterflyArith : List Avx512Instr :=
  goldilocksAddWithCarryEps .zmm22 .zmm0 .zmm1 .zmm16 .zmm17 .zmm18 .zmm29 .zmm31 ++
  goldilocksCanon .zmm20 .zmm22 .zmm16 .zmm17 .zmm18 .zmm19 .zmm28 .zmm30 .zmm31 ++
  goldilocksSubWithBorrowEps .zmm21 .zmm0 .zmm1 .zmm16 .zmm17 .zmm18 .zmm29 .zmm31

/-- Pure register-to-register 8-way Goldilocks butterfly core (`mul128 ++ reduce128 ++ butterflyArith`). -/
def goldilocksButterfly8WayCore : List Avx512Instr :=
  goldilocksMul128 ++ goldilocksReduce128 ++ goldilocksButterflyArith

private def goldilocksStores : List Avx512Instr :=
  [ .vmovdqu64Store (memBaseDisp .rdi 0) .zmm20,
    .vmovdqu64Store (memBaseDisp .rsi 0) .zmm21 ]

def goldilocks_butterfly_8way_zmm : Kernel :=
  { symbol := "goldilocks_butterfly_8way_zmm"
    body := (goldilocksPrelude ++ goldilocksButterfly8WayCore ++ goldilocksStores).map LeafOp.avx512
    argCount := 4
    usesHwFp := false }

/-! ### Machine-Checked Functional Correctness of `goldilocks_butterfly_8way_zmm` (`P1-4.B`) -/

private def allOnes64 : UInt64 := 0xFFFFFFFFFFFFFFFF

private theorem execAvx512List_append (xs ys : List Avx512Instr) (st : Avx512State) :
    execAvx512List (xs ++ ys) st = (execAvx512List xs st).bind (execAvx512List ys) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execAvx512List, bind, Except.bind]
      cases Avx512State.execInstr x st with
      | error e => rfl
      | ok mid => exact ih mid

private theorem execAvx512List_append_ok {xs ys : List Avx512Instr} {st st1 st2 : Avx512State}
    (h1 : execAvx512List xs st = .ok st1) (h2 : execAvx512List ys st1 = .ok st2) :
    execAvx512List (xs ++ ys) st = .ok st2 := by
  rw [execAvx512List_append, h1]; exact h2

private theorem lane64_xor_allOnes_testBit63 (x : UInt64) :
    (x ^^^ allOnes64).toNat.testBit 63 = !x.toNat.testBit 63 := by
  rw [UInt64.toNat_xor, Nat.testBit_xor]
  have h1 : allOnes64.toNat.testBit 63 = true := by decide
  rw [h1]
  cases x.toNat.testBit 63 <;> rfl

private theorem u64_testBit63_eq_decide (x : UInt64) :
    x.toNat.testBit 63 = decide (2 ^ 63 ≤ x.toNat) := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · have hdiv : x.toNat / 2 ^ 63 = 1 := by omega
    simp [h, hdiv]
  · have hdiv : x.toNat / 2 ^ 63 = 0 := by omega
    simp [h, hdiv]

private theorem shr64Lane_63_toNat (x : UInt64) :
    (shr64Lane x 63).toNat = if x.toNat.testBit 63 then 1 else 0 := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [u64_testBit63_eq_decide]
  unfold shr64Lane
  have hlt : (63 : UInt8).toNat < 64 := by decide
  simp only [hlt, ↓reduceIte, UInt64.toNat_shiftRight,
    show (63 : UInt8).toUInt64.toNat % 64 = 63 from rfl, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp [h]; omega
  · simp [h]; omega

private theorem shr64Lane_32_toNat (x : UInt64) :
    (shr64Lane x 32).toNat = x.toNat / 2 ^ 32 := by
  unfold shr64Lane
  have hlt : (32 : UInt8).toNat < 64 := by decide
  simp only [hlt, ↓reduceIte, UInt64.toNat_shiftRight,
    show (32 : UInt8).toUInt64.toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]

private theorem shl64Lane_32_toNat (x : UInt64) :
    (shl64Lane x 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := by
  unfold shl64Lane
  have hlt : (32 : UInt8).toNat < 64 := by decide
  simp only [hlt, ↓reduceIte, UInt64.toNat_shiftLeft,
    show (32 : UInt8).toUInt64.toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mul_mod_mul_right]

private theorem and_eps_toNat (x : UInt64) :
    (x &&& goldilocksEps).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show goldilocksEps.toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem or_disjoint32_toNat (lo32 hi32 : UInt64) (hlo : lo32.toNat < 2 ^ 32) :
    (lo32 ||| shl64Lane hi32 32).toNat = lo32.toNat + (hi32.toNat % 2 ^ 32) * 2 ^ 32 := by
  have hhi : (shl64Lane hi32 32).toNat = (hi32.toNat % 2 ^ 32) * 2 ^ 32 := shl64Lane_32_toNat hi32
  have hsum_lt : lo32.toNat + (hi32.toNat % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by
    have : hi32.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  rw [UInt64.toNat_or, hhi]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm (hi32.toNat % 2 ^ 32), Nat.add_comm lo32.toNat,
      Nat.testBit_two_pow_mul_add _ hlo, Nat.testBit_two_pow_mul]
  by_cases hi : i < 32
  · have hge : ¬ (32 ≤ i) := by omega
    simp [hi, hge]
  · have hge : 32 ≤ i := by omega
    have hlt2 : lo32.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge)
    simp [hi, hge, Nat.testBit_lt_two_pow hlt2]

private theorem u64_sub_toNat (a b : UInt64) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 + a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [UInt64.toNat_sub]
  change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = _
  by_cases h : b.toNat ≤ a.toNat
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

private theorem u64_add_toNat (a b : UInt64) :
    (a + b).toNat = if a.toNat + b.toNat < 2 ^ 64 then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ 64 := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [UInt64.toNat_add]
  change (a.toNat + b.toNat) % 2 ^ 64 = _
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

/-- Exact 64-bit unsigned borrow bit formula used by `goldilocksSubWithBorrowEps` and `goldilocksCanon`. -/
private theorem sub_borrow_bit63 (a b : UInt64) :
    let d := a - b
    let t0 := a ^^^ allOnes64
    let w := (t0 &&& b) ||| ((t0 ||| b) &&& d)
    shr64Lane w 63 = if a.toNat < b.toNat then 1 else 0 := by
  intro d t0 w
  apply UInt64.toNat_inj.mp
  rw [shr64Lane_63_toNat]
  have hw : w.toNat.testBit 63 =
      (((!a.toNat.testBit 63) && b.toNat.testBit 63) ||
       (((!a.toNat.testBit 63) || b.toNat.testBit 63) && d.toNat.testBit 63)) := by
    simp only [w, t0, UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and,
      lane64_xor_allOnes_testBit63]
  rw [hw, u64_testBit63_eq_decide a, u64_testBit63_eq_decide b, u64_testBit63_eq_decide d]
  have hd : d.toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 + a.toNat - b.toNat :=
    u64_sub_toNat a b
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases hlt : a.toNat < b.toNat
  · have hnotle : ¬ (b.toNat ≤ a.toNat) := by omega
    simp only [hnotle, ↓reduceIte] at hd
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · have hd63 : 2 ^ 63 ≤ d.toNat := by omega
      simp [hlt, ha63, hb63, hd63]
    · omega
    · simp [hlt, ha63, hb63]
    · have hd63 : 2 ^ 63 ≤ d.toNat := by omega
      simp [hlt, ha63, hb63, hd63]
  · have hle : b.toNat ≤ a.toNat := by omega
    simp only [hle, ↓reduceIte] at hd
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · have hd63 : ¬ (2 ^ 63 ≤ d.toNat) := by omega
      simp [hlt, ha63, hb63, hd63]
    · simp [hlt, ha63, hb63]
    · omega
    · have hd63 : ¬ (2 ^ 63 ≤ d.toNat) := by omega
      simp [hlt, ha63, hb63, hd63]

/-- Exact 64-bit unsigned carry bit formula used by `goldilocksAddWithCarryEps`. -/
private theorem add_carry_bit63 (a b : UInt64) :
    let s := a + b
    let w := (a &&& b) ||| ((a ||| b) &&& (s ^^^ allOnes64))
    shr64Lane w 63 = if 2 ^ 64 ≤ a.toNat + b.toNat then 1 else 0 := by
  intro s w
  apply UInt64.toNat_inj.mp
  rw [shr64Lane_63_toNat]
  have hw : w.toNat.testBit 63 =
      ((a.toNat.testBit 63 && b.toNat.testBit 63) ||
       ((a.toNat.testBit 63 || b.toNat.testBit 63) && !s.toNat.testBit 63)) := by
    simp only [w, UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and,
      lane64_xor_allOnes_testBit63]
  rw [hw, u64_testBit63_eq_decide a, u64_testBit63_eq_decide b, u64_testBit63_eq_decide s]
  have hs : s.toNat = if a.toNat + b.toNat < 2 ^ 64 then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ 64 :=
    u64_add_toNat a b
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases hge : 2 ^ 64 ≤ a.toNat + b.toNat
  · have hnotlt : ¬ (a.toNat + b.toNat < 2 ^ 64) := by omega
    simp only [hnotlt, ↓reduceIte] at hs
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · simp [hge, ha63, hb63]
    · have hs63 : ¬ (2 ^ 63 ≤ s.toNat) := by omega
      simp [hge, ha63, hb63, hs63]
    · have hs63 : ¬ (2 ^ 63 ≤ s.toNat) := by omega
      simp [hge, ha63, hb63, hs63]
    · omega
  · have hlt : a.toNat + b.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at hs
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · omega
    · have hs63 : 2 ^ 63 ≤ s.toNat := by omega
      simp [hge, ha63, hb63, hs63]
    · have hs63 : 2 ^ 63 ≤ s.toNat := by omega
      simp [hge, ha63, hb63, hs63]
    · simp [hge, ha63, hb63]

/-- Pure lane-wise model of `goldilocksSubWithBorrowEps`. -/
private def laneSubWithBorrowEps (a b : UInt64) : UInt64 :=
  let out := a - b
  let t0 := a ^^^ allOnes64
  let t1 := (t0 &&& b) ||| ((t0 ||| b) &&& out)
  out - shr64Lane t1 63 * goldilocksEps

/-- Pure lane-wise model of `goldilocksAddWithCarryEps`. -/
private def laneAddWithCarryEps (a b : UInt64) : UInt64 :=
  let out := a + b
  let t0 := (a &&& b) ||| ((a ||| b) &&& (out ^^^ allOnes64))
  out + shr64Lane t0 63 * goldilocksEps

/-- Pure lane-wise model of `goldilocksCanon`. -/
private def laneCanon (x : UInt64) : UInt64 :=
  let t0 := x - goldilocksP
  let t1 := x ^^^ allOnes64
  let b := shr64Lane ((t1 &&& goldilocksP) ||| ((t1 ||| goldilocksP) &&& t0)) 63
  let mask := (0 : UInt64) - b
  t0 ^^^ ((x ^^^ t0) &&& mask)

private theorem laneSubWithBorrowEps_eq (a b : UInt64) :
    laneSubWithBorrowEps a b =
      if a.toNat < b.toNat then (a - b) - goldilocksEps else a - b := by
  unfold laneSubWithBorrowEps; dsimp only
  rw [sub_borrow_bit63 a b]
  split <;> simp

private theorem laneAddWithCarryEps_eq (a b : UInt64) :
    laneAddWithCarryEps a b =
      if 2 ^ 64 ≤ a.toNat + b.toNat then (a + b) + goldilocksEps else a + b := by
  unfold laneAddWithCarryEps; dsimp only
  rw [add_carry_bit63 a b]
  split <;> simp

private theorem laneCanon_eq (x : UInt64) :
    laneCanon x = if x.toNat < goldilocksP.toNat then x else x - goldilocksP := by
  unfold laneCanon; dsimp only
  rw [sub_borrow_bit63 x goldilocksP]
  by_cases hlt : x.toNat < goldilocksP.toNat
  · simp only [hlt, ↓reduceIte]
    have hmask : (0 : UInt64) - 1 = allOnes64 := rfl
    rw [hmask]
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : allOnes64.toBitVec.getLsbD i = true := by
      have h0 : allOnes64.toBitVec = BitVec.allOnes 64 := rfl
      rw [h0, BitVec.getLsbD_allOnes]; simp [hi]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, Bool.and_true]
    cases x.toBitVec.getLsbD i <;> cases (x - goldilocksP).toBitVec.getLsbD i <;> rfl
  · simp only [hlt, ↓reduceIte]
    have hmask : (0 : UInt64) - 0 = 0 := rfl
    rw [hmask]
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp

private theorem laneCanon_toNat (x : UInt64) :
    (laneCanon x).toNat = x.toNat % goldilocksP.toNat ∧
    (laneCanon x).toNat < goldilocksP.toNat := by
  rw [laneCanon_eq]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hp : goldilocksP.toNat = 18446744069414584321 := rfl
  by_cases hlt : x.toNat < goldilocksP.toNat
  · rw [ite_eq_left hlt]
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · rw [ite_eq_right hlt, u64_sub_toNat]
    have hle : goldilocksP.toNat ≤ x.toNat := by omega
    rw [ite_eq_left hle]
    have hmod : x.toNat % goldilocksP.toNat = x.toNat - goldilocksP.toNat := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hmod.symm, by omega⟩

/-- Pure lane-wise model of `goldilocksMul128` returning `(lo, hi)`. -/
private def laneMul128 (v w : UInt64) : UInt64 × UInt64 :=
  let v0 := v &&& goldilocksEps
  let v1 := shr64Lane v 32
  let w0 := w &&& goldilocksEps
  let w1 := shr64Lane w 32
  let p00 := v0 * w0
  let p01 := v0 * w1
  let p10 := v1 * w0
  let p11 := v1 * w1
  let m0 := shr64Lane p00 32 + (p01 &&& goldilocksEps) + (p10 &&& goldilocksEps)
  let lo := (p00 &&& goldilocksEps) ||| shl64Lane m0 32
  let hi := p11 + shr64Lane p01 32 + shr64Lane p10 32 + shr64Lane m0 32
  (lo, hi)

/-- Exact 128-bit multiplication identity for `laneMul128` across ALL 64-bit `(v, w)`. -/
private theorem laneMul128_exact (v w : UInt64) :
    (laneMul128 v w).1.toNat + 2 ^ 64 * (laneMul128 v w).2.toNat = v.toNat * w.toNat := by
  unfold laneMul128
  dsimp only
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hw : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hv0 : (v &&& goldilocksEps).toNat = v.toNat % 2 ^ 32 := and_eps_toNat v
  have hv1 : (shr64Lane v 32).toNat = v.toNat / 2 ^ 32 := shr64Lane_32_toNat v
  have hw0 : (w &&& goldilocksEps).toNat = w.toNat % 2 ^ 32 := and_eps_toNat w
  have hw1 : (shr64Lane w 32).toNat = w.toNat / 2 ^ 32 := shr64Lane_32_toNat w
  let v0n := v.toNat % 2 ^ 32; let v1n := v.toNat / 2 ^ 32
  let w0n := w.toNat % 2 ^ 32; let w1n := w.toNat / 2 ^ 32
  have hv0_lt : v0n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hv1_lt : v1n < 2 ^ 32 := by omega
  have hw0_lt : w0n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hw1_lt : w1n < 2 ^ 32 := by omega
  have hmul_lt : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 → a * b < 2 ^ 64 := by
    intro a b ha hb
    have h1 : a * b < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    exact Nat.lt_of_lt_of_eq h1 (by decide)
  have hp00 : ((v &&& goldilocksEps) * (w &&& goldilocksEps)).toNat = v0n * w0n := by
    rw [UInt64.toNat_mul, hv0, hw0]
    exact Nat.mod_eq_of_lt (hmul_lt v0n w0n hv0_lt hw0_lt)
  have hp01 : ((v &&& goldilocksEps) * shr64Lane w 32).toNat = v0n * w1n := by
    rw [UInt64.toNat_mul, hv0, hw1]
    exact Nat.mod_eq_of_lt (hmul_lt v0n w1n hv0_lt hw1_lt)
  have hp10 : (shr64Lane v 32 * (w &&& goldilocksEps)).toNat = v1n * w0n := by
    rw [UInt64.toNat_mul, hv1, hw0]
    exact Nat.mod_eq_of_lt (hmul_lt v1n w0n hv1_lt hw0_lt)
  have hp11 : (shr64Lane v 32 * shr64Lane w 32).toNat = v1n * w1n := by
    rw [UInt64.toNat_mul, hv1, hw1]
    exact Nat.mod_eq_of_lt (hmul_lt v1n w1n hv1_lt hw1_lt)
  have hdiv_lt : ∀ x : Nat, x < 2 ^ 64 → x / 2 ^ 32 < 2 ^ 32 := fun x hx => by omega
  have hm0_nat :
      (shr64Lane ((v &&& goldilocksEps) * (w &&& goldilocksEps)) 32 +
        (((v &&& goldilocksEps) * shr64Lane w 32) &&& goldilocksEps) +
        ((shr64Lane v 32 * (w &&& goldilocksEps)) &&& goldilocksEps)).toNat =
      (v0n * w0n) / 2 ^ 32 + (v0n * w1n) % 2 ^ 32 + (v1n * w0n) % 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, shr64Lane_32_toNat, and_eps_toNat, and_eps_toNat,
        hp00, hp01, hp10]
    have h1 : (v0n * w0n) / 2 ^ 32 < 2 ^ 32 := hdiv_lt _ (hmul_lt v0n w0n hv0_lt hw0_lt)
    have h2 : (v0n * w1n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : (v1n * w0n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    change (((v0n * w0n) / 2 ^ 32 + (v0n * w1n) % 2 ^ 32) % 2 ^ 64 + (v1n * w0n) % 2 ^ 32) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let m0n := (v0n * w0n) / 2 ^ 32 + (v0n * w1n) % 2 ^ 32 + (v1n * w0n) % 2 ^ 32
  have hm0_lt : m0n < 3 * 2 ^ 32 := by
    have h1 : (v0n * w0n) / 2 ^ 32 < 2 ^ 32 := hdiv_lt _ (hmul_lt v0n w0n hv0_lt hw0_lt)
    have h2 : (v0n * w1n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : (v1n * w0n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hlo :
      ((((v &&& goldilocksEps) * (w &&& goldilocksEps)) &&& goldilocksEps) |||
        shl64Lane (shr64Lane ((v &&& goldilocksEps) * (w &&& goldilocksEps)) 32 +
          (((v &&& goldilocksEps) * shr64Lane w 32) &&& goldilocksEps) +
          ((shr64Lane v 32 * (w &&& goldilocksEps)) &&& goldilocksEps)) 32).toNat =
      (v0n * w0n) % 2 ^ 32 + (m0n % 2 ^ 32) * 2 ^ 32 := by
    rw [or_disjoint32_toNat _ _ (by rw [and_eps_toNat]; exact Nat.mod_lt _ (by decide)),
        and_eps_toNat, hp00, hm0_nat]
  have hhi :
      (shr64Lane v 32 * shr64Lane w 32 +
        shr64Lane ((v &&& goldilocksEps) * shr64Lane w 32) 32 +
        shr64Lane (shr64Lane v 32 * (w &&& goldilocksEps)) 32 +
        shr64Lane (shr64Lane ((v &&& goldilocksEps) * (w &&& goldilocksEps)) 32 +
          (((v &&& goldilocksEps) * shr64Lane w 32) &&& goldilocksEps) +
          ((shr64Lane v 32 * (w &&& goldilocksEps)) &&& goldilocksEps)) 32).toNat =
      v1n * w1n + (v0n * w1n) / 2 ^ 32 + (v1n * w0n) / 2 ^ 32 + m0n / 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        shr64Lane_32_toNat, shr64Lane_32_toNat, shr64Lane_32_toNat,
        hp11, hp01, hp10, hm0_nat]
    have hsq : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    have h11 : v1n * w1n ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h01m : v0n * w1n ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h10m : v1n * w0n ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h01d : (v0n * w1n) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have h10d : (v1n * w0n) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hm0d : m0n / 2 ^ 32 ≤ 2 := by omega
    have hbound : v1n * w1n + (v0n * w1n) / 2 ^ 32 + (v1n * w0n) / 2 ^ 32 + m0n / 2 ^ 32 < 2 ^ 64 := by
      omega
    change (((v1n * w1n + (v0n * w1n) / 2 ^ 32) % 2 ^ 64 + (v1n * w0n) / 2 ^ 32) % 2 ^ 64 + m0n / 2 ^ 32) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hlo, hhi]
  have hv_eq : v.toNat = v0n + v1n * 2 ^ 32 := by omega
  have hw_eq : w.toNat = w0n + w1n * 2 ^ 32 := by omega
  have hdm0 : v0n * w0n = (v0n * w0n) % 2 ^ 32 + ((v0n * w0n) / 2 ^ 32) * 2 ^ 32 := by omega
  have hdm1 : v0n * w1n = (v0n * w1n) % 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 32 := by omega
  have hdm2 : v1n * w0n = (v1n * w0n) % 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 32 := by omega
  have hdmm : m0n = m0n % 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 32 := by omega
  have h2_64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hv_eq, hw_eq]
  have hexp : (v0n + v1n * 2 ^ 32) * (w0n + w1n * 2 ^ 32) =
      v0n * w0n + (v0n * w1n + v1n * w0n) * 2 ^ 32 + (v1n * w1n) * 2 ^ 64 := by
    rw [h2_64]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have hc1 : v1n * (2 ^ 32 * w0n) = v1n * (w0n * 2 ^ 32) := by
      rw [Nat.mul_comm (2 ^ 32) w0n]
    have hc2 : v1n * (2 ^ 32 * (w1n * 2 ^ 32)) = v1n * (w1n * (2 ^ 32 * 2 ^ 32)) := by
      rw [← Nat.mul_assoc (2 ^ 32) w1n (2 ^ 32), Nat.mul_comm (2 ^ 32) w1n, Nat.mul_assoc]
    rw [hc1, hc2]; omega
  rw [hexp]
  have hmul_m0 : m0n * 2 ^ 32 = (m0n % 2 ^ 32) * 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 64 := by
    calc m0n * 2 ^ 32
      _ = (m0n % 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) hdmm
      _ = (m0n % 2 ^ 32) * 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hmul_01 : (v0n * w1n) * 2 ^ 32 = ((v0n * w1n) % 2 ^ 32) * 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 64 := by
    calc (v0n * w1n) * 2 ^ 32
      _ = ((v0n * w1n) % 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) hdm1
      _ = ((v0n * w1n) % 2 ^ 32) * 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hmul_10 : (v1n * w0n) * 2 ^ 32 = ((v1n * w0n) % 2 ^ 32) * 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 64 := by
    calc (v1n * w0n) * 2 ^ 32
      _ = ((v1n * w0n) % 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) hdm2
      _ = ((v1n * w0n) % 2 ^ 32) * 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hm0_times :
      ((v0n * w0n) / 2 ^ 32) * 2 ^ 32 + ((v0n * w1n) % 2 ^ 32) * 2 ^ 32 + ((v1n * w0n) % 2 ^ 32) * 2 ^ 32 =
      m0n * 2 ^ 32 := by
    simp only [m0n, Nat.add_mul]
  rw [Nat.add_mul (v0n * w1n) (v1n * w0n), hmul_01, hmul_10]
  rw [Nat.mul_comm (2 ^ 64)]
  simp only [Nat.add_mul]
  omega

/-- Pure lane-wise model of `goldilocksReduce128`. -/
private def laneReduce128 (lo hi : UInt64) : UInt64 :=
  let hi0 := hi &&& goldilocksEps
  let hi1 := shr64Lane hi 32
  let t0 := laneSubWithBorrowEps lo hi1
  let t1 := hi0 * goldilocksEps
  let s := laneAddWithCarryEps t0 t1
  laneCanon s

/-- Exact Goldilocks modular reduction for `laneReduce128` across ALL 128-bit `(lo, hi)`. -/
private theorem laneReduce128_exact (lo hi : UInt64) :
    (laneReduce128 lo hi).toNat = (lo.toNat + 2 ^ 64 * hi.toNat) % goldilocksP.toNat ∧
    (laneReduce128 lo hi).toNat < goldilocksP.toNat := by
  unfold laneReduce128
  dsimp only
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
  have hp : goldilocksP.toNat = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have heps : goldilocksEps.toNat = 2 ^ 32 - 1 := rfl
  have hhi0 : (hi &&& goldilocksEps).toNat = hi.toNat % 2 ^ 32 := and_eps_toNat hi
  have hhi1 : (shr64Lane hi 32).toNat = hi.toNat / 2 ^ 32 := shr64Lane_32_toNat hi
  let hi0n := hi.toNat % 2 ^ 32
  let hi1n := hi.toNat / 2 ^ 32
  have hhi0_lt : hi0n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi1_lt : hi1n < 2 ^ 32 := by omega
  -- Step 1: exact `t0.toNat` and relation `t0.toNat + hi1n = lo.toNat` or `lo.toNat + p`
  let t0 := laneSubWithBorrowEps lo (shr64Lane hi 32)
  have ht0_eq : (t0.toNat + hi1n = lo.toNat) ∨ (t0.toNat + hi1n = lo.toNat + goldilocksP.toNat) := by
    dsimp only [t0]
    rw [laneSubWithBorrowEps_eq, hhi1]
    by_cases hlt : lo.toNat < hi1n
    · right
      rw [ite_eq_left hlt, u64_sub_toNat, u64_sub_toNat, hhi1]
      have hnotle : ¬ (hi1n ≤ lo.toNat) := by omega
      rw [ite_eq_right hnotle]
      have hge_eps : goldilocksEps.toNat ≤ 2 ^ 64 + lo.toNat - hi1n := by omega
      rw [ite_eq_left hge_eps]
      omega
    · left
      rw [ite_eq_right hlt, u64_sub_toNat, hhi1]
      have hle : hi1n ≤ lo.toNat := by omega
      rw [ite_eq_left hle]
      omega
  -- Step 2: exact `t1.toNat = hi0n * (2^32 - 1)` (no overflow: ≤ (2^32 - 1)^2 < 2^64)
  let t1 := (hi &&& goldilocksEps) * goldilocksEps
  have ht1_nat : t1.toNat = hi0n * goldilocksEps.toNat := by
    dsimp only [t1]
    rw [UInt64.toNat_mul, hhi0]
    have hmul_le : hi0n * goldilocksEps.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    exact Nat.mod_eq_of_lt (by dsimp only [hi0n] at hmul_le; omega)
  have ht1_le : t1.toNat ≤ 2 ^ 64 - 2 ^ 33 + 1 := by
    rw [ht1_nat]
    have hmul_le : hi0n * goldilocksEps.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    omega
  -- Step 3: exact `s.toNat` (never overflows a second time because `t1 ≤ 2^64 - 2^33 + 1`)
  let s := laneAddWithCarryEps t0 t1
  have ht0_lt : t0.toNat < 2 ^ 64 := t0.toBitVec.isLt
  have hs_eq : (s.toNat = t0.toNat + t1.toNat) ∨ (s.toNat + goldilocksP.toNat = t0.toNat + t1.toNat) := by
    simp only [s, laneAddWithCarryEps_eq]
    by_cases hge : 2 ^ 64 ≤ t0.toNat + t1.toNat
    · right
      simp only [hge, ↓reduceIte, u64_add_toNat]
      have hnotlt : ¬ (t0.toNat + t1.toNat < 2 ^ 64) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hlt2 : t0.toNat + t1.toNat - 2 ^ 64 + goldilocksEps.toNat < 2 ^ 64 := by omega
      simp only [hlt2, ↓reduceIte]
      omega
    · left
      simp only [hge, ↓reduceIte, u64_add_toNat]
      have hlt : t0.toNat + t1.toNat < 2 ^ 64 := by omega
      simp only [hlt, ↓reduceIte]
  -- Step 4: combine with exact `Nat` Goldilocks identity
  -- `lo + 2^64 * hi + hi1 = lo + hi0 * eps + (hi0 + (2^32 + 1) * hi1) * p`
  have hid : lo.toNat + 2 ^ 64 * hi.toNat + hi1n =
      lo.toNat + hi0n * goldilocksEps.toNat + (hi0n + (2 ^ 32 + 1) * hi1n) * goldilocksP.toNat := by
    have hhi_eq : hi.toNat = hi0n + 2 ^ 32 * hi1n := by omega
    have h64 : (2 ^ 64 : Nat) = goldilocksP.toNat + goldilocksEps.toNat := by decide
    have h96 : (2 ^ 64 : Nat) * 2 ^ 32 + 1 = (2 ^ 32 + 1) * goldilocksP.toNat := by decide
    rw [hhi_eq, Nat.mul_add, ← Nat.mul_assoc (2 ^ 64) (2 ^ 32) hi1n]
    have hterm0 : 2 ^ 64 * hi0n = hi0n * goldilocksP.toNat + hi0n * goldilocksEps.toNat := by
      rw [h64, Nat.mul_comm _ hi0n, Nat.mul_add]
    have hterm1 : 2 ^ 64 * 2 ^ 32 * hi1n + hi1n = (2 ^ 32 + 1) * hi1n * goldilocksP.toNat := by
      have hfac : 2 ^ 64 * 2 ^ 32 * hi1n + hi1n = (2 ^ 64 * 2 ^ 32 + 1) * hi1n := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hfac, h96]
      rw [Nat.mul_assoc (2 ^ 32 + 1), Nat.mul_comm goldilocksP.toNat hi1n, ← Nat.mul_assoc]
    rw [Nat.add_mul hi0n ((2 ^ 32 + 1) * hi1n) goldilocksP.toNat]
    omega
  have hs_mod : s.toNat % goldilocksP.toNat = (lo.toNat + 2 ^ 64 * hi.toNat) % goldilocksP.toNat := by
    have hmod_add : ∀ a b k : Nat, a + k * goldilocksP.toNat = b → a % goldilocksP.toNat = b % goldilocksP.toNat := by
      intro a b k h; rw [← h, Nat.add_mul_mod_self_right]
    have hmod_cancel : ∀ a b c : Nat, (a + c) % goldilocksP.toNat = (b + c) % goldilocksP.toNat →
        a % goldilocksP.toNat = b % goldilocksP.toNat := by
      intro a b c h
      have hpPos : 0 < goldilocksP.toNat := by decide
      have ha_lt := Nat.mod_lt a hpPos
      have hb_lt := Nat.mod_lt b hpPos
      have hc_lt := Nat.mod_lt c hpPos
      rw [Nat.add_mod a c, Nat.add_mod b c] at h
      have hmodSub : ∀ x : Nat, goldilocksP.toNat ≤ x → x < 2 * goldilocksP.toNat →
          x % goldilocksP.toNat = x - goldilocksP.toNat := fun x h1 h2 => by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      by_cases h1 : a % goldilocksP.toNat + c % goldilocksP.toNat < goldilocksP.toNat <;>
      by_cases h2 : b % goldilocksP.toNat + c % goldilocksP.toNat < goldilocksP.toNat
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
      · have h2' := hmodSub (b % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        rw [Nat.mod_eq_of_lt h1, h2'] at h; omega
      · have h1' := hmodSub (a % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        rw [h1', Nat.mod_eq_of_lt h2] at h; omega
      · have h1' := hmodSub (a % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        have h2' := hmodSub (b % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        rw [h1', h2'] at h; omega
    apply hmod_cancel s.toNat (lo.toNat + 2 ^ 64 * hi.toNat) hi1n
    rw [hid]
    rw [Nat.add_mul_mod_self_right]
    rcases ht0_eq with ht0 | ht0 <;> rcases hs_eq with hs | hs
    · have : s.toNat + hi1n = lo.toNat + hi0n * goldilocksEps.toNat := by omega
      rw [this]
    · have : s.toNat + hi1n + 1 * goldilocksP.toNat = lo.toNat + hi0n * goldilocksEps.toNat := by omega
      exact hmod_add _ _ 1 this
    · have : lo.toNat + hi0n * goldilocksEps.toNat + 1 * goldilocksP.toNat = s.toNat + hi1n := by omega
      exact (hmod_add _ _ 1 this).symm
    · have : s.toNat + hi1n = lo.toNat + hi0n * goldilocksEps.toNat := by omega
      rw [this]
  have hcan := laneCanon_toNat s
  exact ⟨hcan.1.trans hs_mod, hcan.2⟩

/-- Exact lane-wise Goldilocks butterfly correctness for canonical `u, v, w < p`. -/
private theorem laneButterfly_exact (u v w : UInt64) (hu : u.toNat < goldilocksP.toNat) :
    let vw := laneReduce128 (laneMul128 v w).1 (laneMul128 v w).2
    let u' := laneCanon (laneAddWithCarryEps u vw)
    let v' := laneSubWithBorrowEps u vw
    u'.toNat < goldilocksP.toNat ∧
    v'.toNat < goldilocksP.toNat ∧
    u'.toNat = (u.toNat + v.toNat * w.toNat) % goldilocksP.toNat ∧
    v'.toNat = (u.toNat + goldilocksP.toNat - (v.toNat * w.toNat) % goldilocksP.toNat) % goldilocksP.toNat := by
  intro vw u' v'
  have hp : goldilocksP.toNat = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have heps : goldilocksEps.toNat = 2 ^ 32 - 1 := rfl
  have hmul := laneMul128_exact v w
  have hred := laneReduce128_exact (laneMul128 v w).1 (laneMul128 v w).2
  have hvw_eq : vw.toNat = (v.toNat * w.toNat) % goldilocksP.toNat := by
    simpa [vw, hmul] using hred.1
  have hvw_lt : vw.toNat < goldilocksP.toNat := hred.2
  -- u' = (u + vw) % p
  have hadd_toNat :
      (laneAddWithCarryEps u vw).toNat =
        if u.toNat + vw.toNat < 2 ^ 64 then u.toNat + vw.toNat else u.toNat + vw.toNat - goldilocksP.toNat := by
    rw [laneAddWithCarryEps_eq]
    by_cases hge : 2 ^ 64 ≤ u.toNat + vw.toNat
    · have hnotlt : ¬ (u.toNat + vw.toNat < 2 ^ 64) := by omega
      simp only [hge, hnotlt, ↓reduceIte, u64_add_toNat]
      have hlt2 : u.toNat + vw.toNat - 2 ^ 64 + goldilocksEps.toNat < 2 ^ 64 := by omega
      simp only [hlt2, ↓reduceIte]
      omega
    · have hlt : u.toNat + vw.toNat < 2 ^ 64 := by omega
      simp only [hge, hlt, ↓reduceIte, u64_add_toNat]
  have hu'_can := laneCanon_toNat (laneAddWithCarryEps u vw)
  have hu'_eq : u'.toNat = (u.toNat + v.toNat * w.toNat) % goldilocksP.toNat := by
    rw [hu'_can.1, hadd_toNat]
    have hmod_uv : (u.toNat + vw.toNat) % goldilocksP.toNat = (u.toNat + v.toNat * w.toNat) % goldilocksP.toNat := by
      rw [hvw_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← hmod_uv]
    by_cases hlt : u.toNat + vw.toNat < 2 ^ 64
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hge_p : goldilocksP.toNat ≤ u.toNat + vw.toNat := by omega
      have hsub_lt : u.toNat + vw.toNat - goldilocksP.toNat < goldilocksP.toNat := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hsub_lt]
  -- v' = (u - vw) mod p, ALREADY canonical `< p`!
  have hv'_eq_both : v'.toNat < goldilocksP.toNat ∧
      v'.toNat = (u.toNat + goldilocksP.toNat - (v.toNat * w.toNat) % goldilocksP.toNat) % goldilocksP.toNat := by
    simp only [v', laneSubWithBorrowEps_eq, ← hvw_eq]
    by_cases hlt : u.toNat < vw.toNat
    · simp only [hlt, ↓reduceIte, u64_sub_toNat]
      have hnotle : ¬ (vw.toNat ≤ u.toNat) := by omega
      simp only [hnotle, ↓reduceIte]
      have hge_eps : goldilocksEps.toNat ≤ 2 ^ 64 + u.toNat - vw.toNat := by omega
      simp only [hge_eps, ↓reduceIte]
      have hval : 2 ^ 64 + u.toNat - vw.toNat - goldilocksEps.toNat = u.toNat + goldilocksP.toNat - vw.toNat := by omega
      rw [hval]
      have hlt_p : u.toNat + goldilocksP.toNat - vw.toNat < goldilocksP.toNat := by omega
      exact ⟨hlt_p, (Nat.mod_eq_of_lt hlt_p).symm⟩
    · simp only [hlt, ↓reduceIte, u64_sub_toNat]
      have hle : vw.toNat ≤ u.toNat := by omega
      simp only [hle, ↓reduceIte]
      have hlt_p : u.toNat - vw.toNat < goldilocksP.toNat := by omega
      have hadd_p : u.toNat + goldilocksP.toNat - vw.toNat = (u.toNat - vw.toNat) + goldilocksP.toNat := by omega
      rw [hadd_p, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_p]
      exact ⟨hlt_p, rfl⟩
  exact ⟨hu'_can.2, hv'_eq_both.1, hu'_eq, hv'_eq_both.2⟩

private theorem exec_goldilocksSubWithBorrowEps {out a b t0 t1 t2 zEps zOnes : Zmm}
    (h_out_a : out ≠ a) (h_out_b : out ≠ b) (h_out_t0 : out ≠ t0) (h_out_t1 : out ≠ t1) (h_out_t2 : out ≠ t2)
    (h_out_eps : out ≠ zEps) (h_out_ones : out ≠ zOnes)
    (h_t0_b : t0 ≠ b) (h_t0_t1 : t0 ≠ t1) (h_t0_eps : t0 ≠ zEps)
    (h_t1_b : t1 ≠ b) (h_t1_t2 : t1 ≠ t2) (h_t1_eps : t1 ≠ zEps) (h_t2_eps : t2 ≠ zEps)
    (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm zEps) k = goldilocksEps)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = allOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (goldilocksSubWithBorrowEps out a b t0 t1 t2 zEps zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm out) k =
        laneSubWithBorrowEps (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → st'.readZmm r = st.readZmm r) := by
  have hEq : ∀ (s : Avx512State) r v, (s.setZmm r v).readZmm r = v := fun _ _ _ => by
    simp [Avx512State.readZmm, Avx512State.setZmm]
  have hNe : ∀ (s : Avx512State) {r₁ r₂ : Zmm}, r₂ ≠ r₁ → ∀ v, (s.setZmm r₁ v).readZmm r₂ = s.readZmm r₂ := by
    intro s r₁ r₂ hne v; simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]
  have hReg : ∀ (s : Avx512State) r v, (s.setZmm r v).core.registers = s.core.registers := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hMem : ∀ (s : Avx512State) r v, (s.setZmm r v).core.memory = s.core.memory := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hFl : ∀ (s : Avx512State) r v, (s.setZmm r v).flags = s.flags := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  refine ⟨_, rfl, by simp only [hReg], by simp only [hMem], by simp only [hFl],
    fun k => ?_, fun r hro hrt0 hrt1 hrt2 => ?_⟩
  · simp only [hEq, hNe _ h_out_a.symm, hNe _ h_out_b.symm, hNe _ h_out_t0, hNe _ h_out_t1, hNe _ h_out_t2,
      hNe _ h_out_eps.symm, hNe _ h_out_ones.symm,
      hNe _ h_t0_b.symm, hNe _ h_t0_t1, hNe _ h_t0_eps.symm,
      hNe _ h_t1_b.symm, hNe _ h_t1_t2, hNe _ h_t1_eps.symm, hNe _ h_t2_eps.symm,
      Avx512.lane64_vpsubq, Avx512.lane64_vpxorq, Avx512.lane64_vpandq, Avx512.lane64_vporq,
      Avx512.lane64_vpsrlq, Avx512.lane64_vpmullq, hEps, hOnes, laneSubWithBorrowEps]
  · simp only [hNe _ hro, hNe _ hrt0, hNe _ hrt1, hNe _ hrt2]

private theorem exec_goldilocksAddWithCarryEps {out a b t0 t1 t2 zEps zOnes : Zmm}
    (h_out_a : out ≠ a) (h_out_b : out ≠ b) (h_out_t0 : out ≠ t0) (h_out_t1 : out ≠ t1) (h_out_t2 : out ≠ t2)
    (h_out_eps : out ≠ zEps) (h_out_ones : out ≠ zOnes)
    (h_t0_a : t0 ≠ a) (h_t0_b : t0 ≠ b) (h_t0_t1 : t0 ≠ t1) (h_t0_t2 : t0 ≠ t2) (h_t0_eps : t0 ≠ zEps) (h_t0_ones : t0 ≠ zOnes)
    (h_t1_t2 : t1 ≠ t2) (h_t1_eps : t1 ≠ zEps) (h_t1_ones : t1 ≠ zOnes) (h_t2_eps : t2 ≠ zEps)
    (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm zEps) k = goldilocksEps)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = allOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (goldilocksAddWithCarryEps out a b t0 t1 t2 zEps zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm out) k =
        laneAddWithCarryEps (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → st'.readZmm r = st.readZmm r) := by
  have hEq : ∀ (s : Avx512State) r v, (s.setZmm r v).readZmm r = v := fun _ _ _ => by
    simp [Avx512State.readZmm, Avx512State.setZmm]
  have hNe : ∀ (s : Avx512State) {r₁ r₂ : Zmm}, r₂ ≠ r₁ → ∀ v, (s.setZmm r₁ v).readZmm r₂ = s.readZmm r₂ := by
    intro s r₁ r₂ hne v; simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]
  have hReg : ∀ (s : Avx512State) r v, (s.setZmm r v).core.registers = s.core.registers := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hMem : ∀ (s : Avx512State) r v, (s.setZmm r v).core.memory = s.core.memory := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hFl : ∀ (s : Avx512State) r v, (s.setZmm r v).flags = s.flags := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  refine ⟨_, rfl, by simp only [hReg], by simp only [hMem], by simp only [hFl],
    fun k => ?_, fun r hro hrt0 hrt1 hrt2 => ?_⟩
  · simp only [hEq, hNe _ h_out_a.symm, hNe _ h_out_b.symm, hNe _ h_out_t0, hNe _ h_out_t1, hNe _ h_out_t2,
      hNe _ h_out_eps.symm, hNe _ h_out_ones.symm,
      hNe _ h_t0_a.symm, hNe _ h_t0_b.symm, hNe _ h_t0_t1, hNe _ h_t0_t2, hNe _ h_t0_eps.symm, hNe _ h_t0_ones.symm,
      hNe _ h_t1_t2, hNe _ h_t1_eps.symm, hNe _ h_t1_ones.symm, hNe _ h_t2_eps.symm,
      Avx512.lane64_vpaddq, Avx512.lane64_vpxorq, Avx512.lane64_vpandq, Avx512.lane64_vporq,
      Avx512.lane64_vpsrlq, Avx512.lane64_vpmullq, hEps, hOnes, laneAddWithCarryEps]
  · simp only [hNe _ hro, hNe _ hrt0, hNe _ hrt1, hNe _ hrt2]

private theorem exec_goldilocksCanon {out x t0 t1 t2 t3 zZero zP zOnes : Zmm}
    (h_t0_x : t0 ≠ x) (h_t0_t1 : t0 ≠ t1) (h_t0_t2 : t0 ≠ t2) (h_t0_t3 : t0 ≠ t3)
    (h_t0_z : t0 ≠ zZero) (h_t0_p : t0 ≠ zP) (h_t0_o : t0 ≠ zOnes)
    (h_t1_x : t1 ≠ x) (h_t1_t2 : t1 ≠ t2) (h_t1_z : t1 ≠ zZero) (h_t1_p : t1 ≠ zP)
    (h_t2_x : t2 ≠ x) (h_t2_t3 : t2 ≠ t3) (h_t2_z : t2 ≠ zZero) (h_t2_p : t2 ≠ zP)
    (h_t3_x : t3 ≠ x) (h_t3_z : t3 ≠ zZero)
    (st : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (st.readZmm zZero) k = 0)
    (hP : ∀ k : Fin 8, lane64_512 (st.readZmm zP) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = allOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (goldilocksCanon out x t0 t1 t2 t3 zZero zP zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm out) k = laneCanon (lane64_512 (st.readZmm x) k)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → st'.readZmm r = st.readZmm r) := by
  have hEq : ∀ (s : Avx512State) r v, (s.setZmm r v).readZmm r = v := fun _ _ _ => by
    simp [Avx512State.readZmm, Avx512State.setZmm]
  have hNe : ∀ (s : Avx512State) {r₁ r₂ : Zmm}, r₂ ≠ r₁ → ∀ v, (s.setZmm r₁ v).readZmm r₂ = s.readZmm r₂ := by
    intro s r₁ r₂ hne v; simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]
  have hReg : ∀ (s : Avx512State) r v, (s.setZmm r v).core.registers = s.core.registers := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hMem : ∀ (s : Avx512State) r v, (s.setZmm r v).core.memory = s.core.memory := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hFl : ∀ (s : Avx512State) r v, (s.setZmm r v).flags = s.flags := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  refine ⟨_, rfl, by simp only [hReg], by simp only [hMem], by simp only [hFl],
    fun k => ?_, fun r hro hrt0 hrt1 hrt2 hrt3 => ?_⟩
  · simp only [hEq, hNe _ h_t0_x.symm, hNe _ h_t0_t1, hNe _ h_t0_t2, hNe _ h_t0_t3,
      hNe _ h_t0_z.symm, hNe _ h_t0_p.symm, hNe _ h_t0_o.symm,
      hNe _ h_t1_x.symm, hNe _ h_t1_t2, hNe _ h_t1_z.symm, hNe _ h_t1_p.symm,
      hNe _ h_t2_x.symm, hNe _ h_t2_t3, hNe _ h_t2_z.symm, hNe _ h_t2_p.symm,
      hNe _ h_t3_x.symm, hNe _ h_t3_z.symm,
      Avx512.lane64_vpsubq, Avx512.lane64_vpxorq, Avx512.lane64_vpandq, Avx512.lane64_vporq,
      Avx512.lane64_vpsrlq, hZero, hP, hOnes, laneCanon]
  · simp only [hNe _ hro, hNe _ hrt0, hNe _ hrt1, hNe _ hrt2, hNe _ hrt3]

private theorem exec_goldilocksMul128 (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm29) k = goldilocksEps) :
    ∃ st' : Avx512State,
      execAvx512List goldilocksMul128 st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        lane64_512 (st'.readZmm .zmm10) k = (laneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).1 ∧
        lane64_512 (st'.readZmm .zmm11) k = (laneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).2) ∧
      (st'.readZmm .zmm0 = st.readZmm .zmm0 ∧
       st'.readZmm .zmm28 = st.readZmm .zmm28 ∧
       st'.readZmm .zmm29 = st.readZmm .zmm29 ∧
       st'.readZmm .zmm30 = st.readZmm .zmm30 ∧
       st'.readZmm .zmm31 = st.readZmm .zmm31) := by
  have hEps' : ∀ k : Fin 8, lane64_512 (st.zmms .zmm29) k = goldilocksEps := hEps
  have hReg : ∀ (s : Avx512State) r v, (s.setZmm r v).core.registers = s.core.registers := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hMem : ∀ (s : Avx512State) r v, (s.setZmm r v).core.memory = s.core.memory := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hFl : ∀ (s : Avx512State) r v, (s.setZmm r v).flags = s.flags := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  refine ⟨_, rfl, by simp only [hReg], by simp only [hMem], by simp only [hFl],
    fun k => ?_, ?_⟩
  · constructor <;>
      simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set,
        Avx512.lane64_vpandq, Avx512.lane64_vporq, Avx512.lane64_vpaddq, Avx512.lane64_vpmullq,
        Avx512.lane64_vpsrlq, Avx512.lane64_vpsllq, hEps', laneMul128]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]

private theorem zmm_ne {a b : Zmm} (h : (a.code == b.code) = false) : a ≠ b :=
  fun heq => by subst heq; simp at h

private theorem setZmm_read_eq (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).readZmm r = v := by
  simp [Avx512State.readZmm, Avx512State.setZmm]

private theorem setZmm_read_ne (s : Avx512State) {r₁ r₂ : Zmm} (hne : r₂ ≠ r₁) (v : Vec512) :
    (s.setZmm r₁ v).readZmm r₂ = s.readZmm r₂ := by
  simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]

private theorem setZmm_reg (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).core.registers = s.core.registers := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

private theorem setZmm_mem (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).core.memory = s.core.memory := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

private theorem setZmm_flags (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).flags = s.flags := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

private theorem exec_goldilocksReduce128 (s1 : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (s1.readZmm .zmm28) k = 0)
    (hEps  : ∀ k : Fin 8, lane64_512 (s1.readZmm .zmm29) k = goldilocksEps)
    (hP    : ∀ k : Fin 8, lane64_512 (s1.readZmm .zmm30) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (s1.readZmm .zmm31) k = allOnes64) :
    ∃ s6 : Avx512State,
      execAvx512List goldilocksReduce128 s1 = .ok s6 ∧
      s6.core.registers = s1.core.registers ∧ s6.core.memory = s1.core.memory ∧ s6.flags = s1.flags ∧
      (∀ k : Fin 8, lane64_512 (s6.readZmm .zmm1) k =
        laneReduce128 (lane64_512 (s1.readZmm .zmm10) k) (lane64_512 (s1.readZmm .zmm11) k)) ∧
      (s6.readZmm .zmm0  = s1.readZmm .zmm0  ∧
       s6.readZmm .zmm28 = s1.readZmm .zmm28 ∧
       s6.readZmm .zmm29 = s1.readZmm .zmm29 ∧
       s6.readZmm .zmm30 = s1.readZmm .zmm30 ∧
       s6.readZmm .zmm31 = s1.readZmm .zmm31) := by
  let s2a := s1.setZmm .zmm12 (vec512And (s1.readZmm .zmm11) (s1.readZmm .zmm29))
  let s2 := s2a.setZmm .zmm13 (vec512Shr64 (s2a.readZmm .zmm11) 32)
  have hs2_ne : ∀ r : Zmm, r ≠ .zmm12 → r ≠ .zmm13 → s2.readZmm r = s1.readZmm r := fun r h12 h13 => by
    rw [setZmm_read_ne _ h13, setZmm_read_ne _ h12]
  have hs2_eps : ∀ k, lane64_512 (s2.readZmm .zmm29) k = goldilocksEps := fun k => by
    rw [hs2_ne .zmm29 (zmm_ne rfl) (zmm_ne rfl)]; exact hEps k
  have hs2_ones : ∀ k, lane64_512 (s2.readZmm .zmm31) k = allOnes64 := fun k => by
    rw [hs2_ne .zmm31 (zmm_ne rfl) (zmm_ne rfl)]; exact hOnes k
  obtain ⟨s3, hs3, hreg3, hmem3, hfl3, hsub3, hkeep3⟩ :=
    exec_goldilocksSubWithBorrowEps (out := .zmm14) (a := .zmm10) (b := .zmm13)
      (t0 := .zmm15) (t1 := .zmm16) (t2 := .zmm17) (zEps := .zmm29) (zOnes := .zmm31)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      s2 hs2_eps hs2_ones
  let s4 := s3.setZmm .zmm12 (vec512Mul64 (s3.readZmm .zmm12) (s3.readZmm .zmm29))
  have hs4_eps : ∀ k, lane64_512 (s4.readZmm .zmm29) k = goldilocksEps := fun k => by
    rw [setZmm_read_ne _ (zmm_ne rfl), hkeep3 .zmm29 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hs2_eps k
  have hs4_ones : ∀ k, lane64_512 (s4.readZmm .zmm31) k = allOnes64 := fun k => by
    rw [setZmm_read_ne _ (zmm_ne rfl), hkeep3 .zmm31 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hs2_ones k
  obtain ⟨s5, hs5, hreg5, hmem5, hfl5, hadd5, hkeep5⟩ :=
    exec_goldilocksAddWithCarryEps (out := .zmm15) (a := .zmm14) (b := .zmm12)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (zEps := .zmm29) (zOnes := .zmm31)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) s4 hs4_eps hs4_ones
  have hs5_zero : ∀ k, lane64_512 (s5.readZmm .zmm28) k = 0 := fun k => by
    rw [hkeep5 .zmm28 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        setZmm_read_ne _ (zmm_ne rfl),
        hkeep3 .zmm28 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hs2_ne .zmm28 (zmm_ne rfl) (zmm_ne rfl)]; exact hZero k
  have hs5_p : ∀ k, lane64_512 (s5.readZmm .zmm30) k = goldilocksP := fun k => by
    rw [hkeep5 .zmm30 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        setZmm_read_ne _ (zmm_ne rfl),
        hkeep3 .zmm30 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hs2_ne .zmm30 (zmm_ne rfl) (zmm_ne rfl)]; exact hP k
  have hs5_ones : ∀ k, lane64_512 (s5.readZmm .zmm31) k = allOnes64 := fun k => by
    rw [hkeep5 .zmm31 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hs4_ones k
  obtain ⟨s6, hs6, hreg6, hmem6, hfl6, hcan6, hkeep6⟩ :=
    exec_goldilocksCanon (out := .zmm1) (x := .zmm15)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (t3 := .zmm19)
      (zZero := .zmm28) (zP := .zmm30) (zOnes := .zmm31)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) s5 hs5_zero hs5_p hs5_ones
  have hs2_exec : execAvx512List [.vpandq .zmm12 .zmm11 .zmm29, .vpsrlqImm .zmm13 .zmm11 32] s1 = .ok s2 := rfl
  have hs4_exec : execAvx512List [.vpmullq .zmm12 .zmm12 .zmm29] s3 = .ok s4 := rfl
  have hexec : execAvx512List goldilocksReduce128 s1 = .ok s6 :=
    execAvx512List_append_ok
      (execAvx512List_append_ok
        (execAvx512List_append_ok
          (execAvx512List_append_ok hs2_exec hs3)
          hs4_exec)
        hs5)
      hs6
  have hkeepAll : ∀ r : Zmm, r ≠ .zmm1 → r ≠ .zmm12 → r ≠ .zmm13 → r ≠ .zmm14 →
      r ≠ .zmm15 → r ≠ .zmm16 → r ≠ .zmm17 → r ≠ .zmm18 → r ≠ .zmm19 →
      s6.readZmm r = s1.readZmm r := fun r h1 h12 h13 h14 h15 h16 h17 h18 h19 => by
    rw [hkeep6 r h1 h16 h17 h18 h19, hkeep5 r h15 h16 h17 h18, setZmm_read_ne _ h12,
        hkeep3 r h14 h15 h16 h17, hs2_ne r h12 h13]
  refine ⟨s6, hexec,
    by rw [hreg6, hreg5, setZmm_reg, hreg3, setZmm_reg, setZmm_reg],
    by rw [hmem6, hmem5, setZmm_mem, hmem3, setZmm_mem, setZmm_mem],
    by rw [hfl6, hfl5, setZmm_flags, hfl3, setZmm_flags, setZmm_flags],
    fun k => ?_,
    ⟨hkeepAll .zmm0  (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
     hkeepAll .zmm28 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
     hkeepAll .zmm29 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
     hkeepAll .zmm30 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
     hkeepAll .zmm31 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)⟩⟩
  rw [hcan6 k, hadd5 k]
  have h14 : lane64_512 (s4.readZmm .zmm14) k =
      laneSubWithBorrowEps (lane64_512 (s1.readZmm .zmm10) k) (shr64Lane (lane64_512 (s1.readZmm .zmm11) k) 32) := by
    rw [setZmm_read_ne _ (zmm_ne rfl), hsub3 k,
        hs2_ne .zmm10 (zmm_ne rfl) (zmm_ne rfl)]
    have h13 : s2.readZmm .zmm13 = vec512Shr64 (s1.readZmm .zmm11) 32 := by
      rw [setZmm_read_eq, setZmm_read_ne _ (zmm_ne rfl)]
    rw [h13, Avx512.lane64_vpsrlq]
  have h12 : lane64_512 (s4.readZmm .zmm12) k =
      (lane64_512 (s1.readZmm .zmm11) k &&& goldilocksEps) * goldilocksEps := by
    rw [setZmm_read_eq, Avx512.lane64_vpmullq,
        hkeep3 .zmm12 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hkeep3 .zmm29 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hs2_eps k, setZmm_read_ne _ (zmm_ne rfl), setZmm_read_eq,
        Avx512.lane64_vpandq, hEps k]
  rw [h14, h12]; rfl

private theorem exec_goldilocksButterflyArith (s6 : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (s6.readZmm .zmm28) k = 0)
    (hEps  : ∀ k : Fin 8, lane64_512 (s6.readZmm .zmm29) k = goldilocksEps)
    (hP    : ∀ k : Fin 8, lane64_512 (s6.readZmm .zmm30) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (s6.readZmm .zmm31) k = allOnes64) :
    ∃ s9 : Avx512State,
      execAvx512List goldilocksButterflyArith s6 = .ok s9 ∧
      s9.core.registers = s6.core.registers ∧ s9.core.memory = s6.core.memory ∧ s9.flags = s6.flags ∧
      (∀ k : Fin 8,
        lane64_512 (s9.readZmm .zmm20) k =
          laneCanon (laneAddWithCarryEps (lane64_512 (s6.readZmm .zmm0) k) (lane64_512 (s6.readZmm .zmm1) k)) ∧
        lane64_512 (s9.readZmm .zmm21) k =
          laneSubWithBorrowEps (lane64_512 (s6.readZmm .zmm0) k) (lane64_512 (s6.readZmm .zmm1) k)) := by
  obtain ⟨s7, hs7, hreg7, hmem7, hfl7, hadd7, hkeep7⟩ :=
    exec_goldilocksAddWithCarryEps (out := .zmm22) (a := .zmm0) (b := .zmm1)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (zEps := .zmm29) (zOnes := .zmm31)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) s6 hEps hOnes
  have hs7_zero : ∀ k, lane64_512 (s7.readZmm .zmm28) k = 0 := fun k => by
    rw [hkeep7 .zmm28 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hZero k
  have hs7_p : ∀ k, lane64_512 (s7.readZmm .zmm30) k = goldilocksP := fun k => by
    rw [hkeep7 .zmm30 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hP k
  have hs7_ones : ∀ k, lane64_512 (s7.readZmm .zmm31) k = allOnes64 := fun k => by
    rw [hkeep7 .zmm31 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hOnes k
  obtain ⟨s8, hs8, hreg8, hmem8, hfl8, hcan8, hkeep8⟩ :=
    exec_goldilocksCanon (out := .zmm20) (x := .zmm22)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (t3 := .zmm19)
      (zZero := .zmm28) (zP := .zmm30) (zOnes := .zmm31)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) s7 hs7_zero hs7_p hs7_ones
  have hs8_eps : ∀ k, lane64_512 (s8.readZmm .zmm29) k = goldilocksEps := fun k => by
    rw [hkeep8 .zmm29 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hkeep7 .zmm29 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hEps k
  have hs8_ones : ∀ k, lane64_512 (s8.readZmm .zmm31) k = allOnes64 := fun k => by
    rw [hkeep8 .zmm31 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]; exact hs7_ones k
  obtain ⟨s9, hs9, hreg9, hmem9, hfl9, hsub9, hkeep9⟩ :=
    exec_goldilocksSubWithBorrowEps (out := .zmm21) (a := .zmm0) (b := .zmm1)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (zEps := .zmm29) (zOnes := .zmm31)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)
      s8 hs8_eps hs8_ones
  have hexec : execAvx512List goldilocksButterflyArith s6 = .ok s9 :=
    execAvx512List_append_ok (execAvx512List_append_ok hs7 hs8) hs9
  refine ⟨s9, hexec,
    by rw [hreg9, hreg8, hreg7], by rw [hmem9, hmem8, hmem7], by rw [hfl9, hfl8, hfl7], fun k => ?_⟩
  constructor
  · rw [hkeep9 .zmm20 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hcan8 k, hadd7 k]
  · rw [hsub9 k,
        hkeep8 .zmm0 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hkeep7 .zmm0 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hkeep8 .zmm1 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl),
        hkeep7 .zmm1 (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl) (zmm_ne rfl)]

/-- **Register-Level 8-Way Goldilocks Butterfly Soundness (`goldilocksButterflyCore_8way_sound`)**:
for any state with constants `(0, eps, p, ~0)` in `(zmm28, zmm29, zmm30, zmm31)` and canonical
inputs `u, v, w < p` in `(zmm0, zmm1, zmm2)`, executing `goldilocksButterfly8WayCore` succeeds
deterministically and writes exact canonical outputs `u' = (u + v*w) mod p` in `zmm20` and
`v' = (u - v*w) mod p` in `zmm21` across ALL 8 lanes `k : Fin 8`! -/
theorem goldilocksButterflyCore_8way_sound (st : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = 0)
    (hEps  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm29) k = goldilocksEps)
    (hP    : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm30) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm31) k = allOnes64)
    (hCanon : ∀ k : Fin 8,
      (lane64_512 (st.readZmm .zmm0) k).toNat < goldilocksP.toNat ∧
      (lane64_512 (st.readZmm .zmm1) k).toNat < goldilocksP.toNat ∧
      (lane64_512 (st.readZmm .zmm2) k).toNat < goldilocksP.toNat) :
    ∃ st' : Avx512State,
      execAvx512List goldilocksButterfly8WayCore st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        let u := (lane64_512 (st.readZmm .zmm0) k).toNat
        let v := (lane64_512 (st.readZmm .zmm1) k).toNat
        let w := (lane64_512 (st.readZmm .zmm2) k).toNat
        let p := goldilocksP.toNat
        let u' := (lane64_512 (st'.readZmm .zmm20) k).toNat
        let v' := (lane64_512 (st'.readZmm .zmm21) k).toNat
        u' < p ∧ v' < p ∧ u' = (u + v * w) % p ∧ v' = (u + p - (v * w) % p) % p) := by
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, hmul, hkeep1⟩ := exec_goldilocksMul128 st hEps
  obtain ⟨s6, hs6, hreg6, hmem6, hfl6, hred, hkeep6⟩ :=
    exec_goldilocksReduce128 s1
      (fun k => by rw [hkeep1.2.1]; exact hZero k)
      (fun k => by rw [hkeep1.2.2.1]; exact hEps k)
      (fun k => by rw [hkeep1.2.2.2.1]; exact hP k)
      (fun k => by rw [hkeep1.2.2.2.2]; exact hOnes k)
  obtain ⟨s9, hs9, hreg9, hmem9, hfl9, hbfly⟩ :=
    exec_goldilocksButterflyArith s6
      (fun k => by rw [hkeep6.2.1, hkeep1.2.1]; exact hZero k)
      (fun k => by rw [hkeep6.2.2.1, hkeep1.2.2.1]; exact hEps k)
      (fun k => by rw [hkeep6.2.2.2.1, hkeep1.2.2.2.1]; exact hP k)
      (fun k => by rw [hkeep6.2.2.2.2, hkeep1.2.2.2.2]; exact hOnes k)
  have hexec : execAvx512List goldilocksButterfly8WayCore st = .ok s9 :=
    execAvx512List_append_ok (execAvx512List_append_ok hs1 hs6) hs9
  refine ⟨s9, hexec,
    by rw [hreg9, hreg6, hreg1], by rw [hmem9, hmem6, hmem1], by rw [hfl9, hfl6, hfl1], fun k => ?_⟩
  rw [(hbfly k).1, (hbfly k).2, hkeep6.1, hkeep1.1, hred k, (hmul k).1, (hmul k).2]
  exact laneButterfly_exact (lane64_512 (st.readZmm .zmm0) k)
    (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k) (hCanon k).1

private theorem writeBytes64_perm (m : Memory) (addr : Word) (v : Vec512) :
    (writeBytes64 m addr v).readable = m.readable ∧ (writeBytes64 m addr v).writable = m.writable := by
  have hgo : ∀ (l : List (Fin 64)) (mem : Memory),
      (l.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) mem).readable = mem.readable ∧
      (l.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) mem).writable = mem.writable := by
    intro l
    induction l with
    | nil => intro mem; exact ⟨rfl, rfl⟩
    | cons i is ih => intro mem; exact ih _
  exact hgo (List.finRange 64) m

private theorem writeBytes64_bytes_ne (m : Memory) (addr target : Word) (v : Vec512)
    (hne : ∀ i : Fin 64, target ≠ addr + UInt64.ofNat i.val) :
    (writeBytes64 m addr v).bytes target = m.bytes target := by
  have hgo : ∀ (l : List (Fin 64)) (mem : Memory),
      (l.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (lane8_512 v i)) mem).bytes target =
        mem.bytes target := by
    intro l
    induction l with
    | nil => intro mem; rfl
    | cons i is ih =>
        intro mem
        rw [List.foldl_cons, ih]
        simp [Memory.writeByte, hne i]
  exact hgo (List.finRange 64) m

private theorem writeBytes64_bytes_eq (m : Memory) (addr : Word) (v : Vec512) (i : Fin 64) :
    (writeBytes64 m addr v).bytes (addr + UInt64.ofNat i.val) = lane8_512 v i := by
  have hAddCancel : ∀ {j k : Fin 64}, addr + UInt64.ofNat j.val = addr + UInt64.ofNat k.val → j = k := by
    intro j k heq
    have h1 := congrArg (fun x => x - addr) heq
    simp only [UInt64.add_comm addr, UInt64.add_sub_cancel] at h1
    have h2 := congrArg UInt64.toNat h1
    simp only [UInt64.toNat_ofNat'] at h2
    have hj := j.isLt; have hk := k.isLt
    exact Fin.ext (by omega)
  have hgo : ∀ (l : List (Fin 64)) (mem : Memory),
      l.Nodup → i ∈ l →
      (l.foldl (fun acc j => acc.writeByte (addr + UInt64.ofNat j.val) (lane8_512 v j)) mem).bytes
        (addr + UInt64.ofNat i.val) = lane8_512 v i := by
    intro l
    induction l with
    | nil => intro _ _ hmem; cases hmem
    | cons j js ih =>
        intro mem hnd hmem
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hnot : ∀ x ∈ js, addr + UInt64.ofNat i.val ≠ addr + UInt64.ofNat x.val := by
            intro x hx heq; exact hnd.1 (hAddCancel heq ▸ hx)
          have hpres : ∀ (l' : List (Fin 64)) (mem' : Memory),
              (∀ x ∈ l', addr + UInt64.ofNat i.val ≠ addr + UInt64.ofNat x.val) →
              (l'.foldl (fun acc x => acc.writeByte (addr + UInt64.ofNat x.val) (lane8_512 v x)) mem').bytes
                (addr + UInt64.ofNat i.val) = mem'.bytes (addr + UInt64.ofNat i.val) := by
            intro l'
            induction l' with
            | nil => intro _ _; rfl
            | cons x xs ih' =>
                intro mem' hall
                rw [List.foldl_cons, ih' _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))]
                simp [Memory.writeByte, hall x (List.mem_cons_self ..)]
          rw [hpres js _ hnot]
          simp [Memory.writeByte]
        · exact ih _ hnd.2 htail
  exact hgo (List.finRange 64) m (List.nodup_finRange 64) (List.mem_finRange i)

private theorem read512_writeBytes64_self (m : Memory) (addr : Word) (v : Vec512)
    (hr : Memory.rangeAllowed m.readable addr 64 = true) :
    read512? (writeBytes64 m addr v) addr = .ok v := by
  unfold read512?
  rw [(writeBytes64_perm m addr v).1, hr]
  simp only [↓reduceIte, Except.ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let i : Fin 64 := ⟨b / 8, by omega⟩
  have h8 : ∀ x : Vec512, x.getLsbD b = (lane8_512 x i).toBitVec.getLsbD (b % 8) := by
    intro x
    have hlt : b % 8 < 8 := by omega
    have hmul : 8 * (b / 8) + b % 8 = b := by omega
    simp [lane8_512, i, hlt, hmul]
  rw [h8, lane8_512_ofLanes8_512, writeBytes64_bytes_eq, ← h8]

private theorem read512?_ok_readable {m : Memory} {a : Word} {v : Vec512}
    (h : read512? m a = .ok v) : Memory.rangeAllowed m.readable a 64 = true := by
  unfold read512? at h
  cases hr : Memory.rangeAllowed m.readable a 64
  · rw [hr] at h; cases h
  · rfl

/-- **Full Machine-Checked Functional Correctness of `goldilocks_butterfly_8way_zmm` (`P1-4.B`)**:
for ANY state `st` whose memory has readable canonical 8-lane vectors `u, v, w < p` at
`[rdi]`, `[rsi]`, `[rdx]`, readable Goldilocks constants `(eps, p, ~0)` at `[rcx + 0/8/16]`,
and writable disjoint 64-byte output buffers `[rdi]` and `[rsi]`, executing the full kernel
`goldilocks_butterfly_8way_zmm.avx512Seq` (loads + 128-bit multiply + Goldilocks reduction +
butterfly + stores + `vzeroupper`):
1. Succeeds deterministically with zero faults, preserving ALL 16 GPRs and `RFLAGS`;
2. Overwrites `[rdi]` and `[rsi]` with canonical outputs `u', v' ∈ [0, p - 1]` satisfying
   `u'[k] = (u[k] + v[k] * w[k]) mod p` and `v'[k] = (u[k] - v[k] * w[k]) mod p`
   across ALL 8 lanes `k : Fin 8`! -/
theorem goldilocks_butterfly_8way_sound (st : Avx512State) (uVec vVec wVec : Vec512)
    (huRead : read512? st.core.memory (st.core.readReg .rdi) = .ok uVec)
    (hvRead : read512? st.core.memory (st.core.readReg .rsi) = .ok vVec)
    (hwRead : read512? st.core.memory (st.core.readReg .rdx) = .ok wVec)
    (hEpsMem : read64U? st.core.memory (st.core.readReg .rcx) = .ok goldilocksEps)
    (hPMem : read64U? st.core.memory (st.core.readReg .rcx + 8) = .ok goldilocksP)
    (hOnesMem : read64U? st.core.memory (st.core.readReg .rcx + 16) = .ok allOnes64)
    (huWrite : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rdi) 64 = true)
    (hvWrite : Memory.rangeAllowed st.core.memory.writable (st.core.readReg .rsi) 64 = true)
    (hDisj : ∀ i j : Fin 64,
      st.core.readReg .rdi + UInt64.ofNat i.val ≠ st.core.readReg .rsi + UInt64.ofNat j.val)
    (hCanon : ∀ k : Fin 8,
      (lane64_512 uVec k).toNat < goldilocksP.toNat ∧
      (lane64_512 vVec k).toNat < goldilocksP.toNat ∧
      (lane64_512 wVec k).toNat < goldilocksP.toNat) :
    ∃ st' uOut vOut,
      execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = .ok st' ∧
      st'.core.registers = st.core.registers ∧
      st'.flags = st.flags ∧
      read512? st'.core.memory (st.core.readReg .rdi) = .ok uOut ∧
      read512? st'.core.memory (st.core.readReg .rsi) = .ok vOut ∧
      (∀ k : Fin 8,
        let u := (lane64_512 uVec k).toNat
        let v := (lane64_512 vVec k).toNat
        let w := (lane64_512 wVec k).toNat
        let p := goldilocksP.toNat
        let u' := (lane64_512 uOut k).toNat
        let v' := (lane64_512 vOut k).toNat
        u' < p ∧ v' < p ∧ u' = (u + v * w) % p ∧ v' = (u + p - (v * w) % p) % p) := by
  have hea : ∀ (c : Core) (g : GPR) (d : Nat), d < 100 →
      (memBaseDisp g d).eval c = c.readReg g + UInt64.ofNat d := by
    intro c g d hd
    have hse : signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
      have hlt : UInt32.ofNat d < (0x80000000 : UInt32) := by
        change (UInt32.ofNat d).toNat < (0x80000000 : UInt32).toNat
        have h2 : (0x80000000 : UInt32).toNat = 2147483648 := rfl
        rw [h2, UInt32.toNat_ofNat']; omega
      simp only [signExtend32, hlt, ↓reduceIte]
      apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', UInt64.toNat_ofNat']; omega
    simp only [memBaseDisp, MemAddr.eval, hse, UInt64.add_zero]
  have hMemSet : ∀ (s : Avx512State) r v, (s.setZmm r v).core.memory = s.core.memory := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hRegSet : ∀ (s : Avx512State) r v, (s.setZmm r v).core.registers = s.core.registers := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  have hReadRegSet : ∀ (s : Avx512State) r v g, (s.setZmm r v).core.readReg g = s.core.readReg g := fun s r v g => by
    simp [Core.readReg, hRegSet]
  have hFlSet : ∀ (s : Avx512State) r v, (s.setZmm r v).flags = s.flags := fun s r v => by
    unfold Avx512State.setZmm; cases r.toXmm? <;> rfl
  -- Step 1: prelude execution
  let sp0 := st.setZmm .zmm0 uVec
  let sp1 := sp0.setZmm .zmm1 vVec
  let sp2 := sp1.setZmm .zmm2 wVec
  let sp3 := sp2.setZmm .zmm28 0
  let sp4 := sp3.setZmm .zmm29 (vec512Broadcast64Word goldilocksEps)
  let sp5 := sp4.setZmm .zmm30 (vec512Broadcast64Word goldilocksP)
  let sp6 := sp5.setZmm .zmm31 (vec512Broadcast64Word allOnes64)
  have hpre : execAvx512List goldilocksPrelude st = .ok sp6 := by
    simp only [goldilocksPrelude, execAvx512List, Avx512State.execInstr,
      hea _ _ 0 (by decide), hea _ _ 8 (by decide), hea _ _ 16 (by decide),
      show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 8 = 8 from rfl, show UInt64.ofNat 16 = 16 from rfl,
      UInt64.add_zero, hReadRegSet, hMemSet, huRead, hvRead, hwRead, hEpsMem, hPMem, hOnesMem,
      Avx512.vpxorq_self_zero, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  have hsp6_u : sp6.readZmm .zmm0 = uVec := by
    simp [sp6, sp5, sp4, sp3, sp2, sp1, sp0, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
  have hsp6_v : sp6.readZmm .zmm1 = vVec := by
    simp [sp6, sp5, sp4, sp3, sp2, sp1, sp0, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
  have hsp6_w : sp6.readZmm .zmm2 = wVec := by
    simp [sp6, sp5, sp4, sp3, sp2, sp1, sp0, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
  have hsp6_z : ∀ k, lane64_512 (sp6.readZmm .zmm28) k = 0 := by
    intro k
    have h0 : sp6.readZmm .zmm28 = 0 := by
      simp [sp6, sp5, sp4, sp3, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
    rw [h0]; apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lane64_512, hi]
  have hsp6_e : ∀ k, lane64_512 (sp6.readZmm .zmm29) k = goldilocksEps := by
    intro k
    have : sp6.readZmm .zmm29 = vec512Broadcast64Word goldilocksEps := by
      simp [sp6, sp5, sp4, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
    rw [this]; exact lane64_512_ofLanes64_512 (fun _ => goldilocksEps) k
  have hsp6_p : ∀ k, lane64_512 (sp6.readZmm .zmm30) k = goldilocksP := by
    intro k
    have : sp6.readZmm .zmm30 = vec512Broadcast64Word goldilocksP := by
      simp [sp6, sp5, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
    rw [this]; exact lane64_512_ofLanes64_512 (fun _ => goldilocksP) k
  have hsp6_o : ∀ k, lane64_512 (sp6.readZmm .zmm31) k = allOnes64 := by
    intro k
    have : sp6.readZmm .zmm31 = vec512Broadcast64Word allOnes64 := by
      simp [sp6, Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]
    rw [this]; exact lane64_512_ofLanes64_512 (fun _ => allOnes64) k
  -- Step 2: core register butterfly execution
  obtain ⟨sc, hcore, hregC, hmemC, hflC, hlanes⟩ :=
    goldilocksButterflyCore_8way_sound sp6 hsp6_z hsp6_e hsp6_p hsp6_o
      (by simpa [hsp6_u, hsp6_v, hsp6_w] using hCanon)
  have hsc_reg : sc.core.registers = st.core.registers := by
    rw [hregC]; simp [sp6, sp5, sp4, sp3, sp2, sp1, sp0, hRegSet]
  have hsc_mem : sc.core.memory = st.core.memory := by
    rw [hmemC]; simp [sp6, sp5, sp4, sp3, sp2, sp1, sp0, hMemSet]
  have hsc_fl : sc.flags = st.flags := by
    rw [hflC]; simp [sp6, sp5, sp4, sp3, sp2, sp1, sp0, hFlSet]
  -- Step 3: stores + vzeroupper
  let uOut := sc.readZmm .zmm20
  let vOut := sc.readZmm .zmm21
  let m1 := writeBytes64 st.core.memory (st.core.readReg .rdi) uOut
  let m2 := writeBytes64 m1 (st.core.readReg .rsi) vOut
  let sFin : Avx512State := { sc with core := { sc.core with memory := m2 }, zmms := sc.zmms.zeroAllUpper128 }
  have hseq_eq : goldilocks_butterfly_8way_zmm.avx512Seq =
      (goldilocksPrelude ++ goldilocksButterfly8WayCore) ++ (goldilocksStores ++ [.vzeroupper]) := by
    unfold Kernel.avx512Seq goldilocks_butterfly_8way_zmm
    have hfm : ∀ xs : List Avx512Instr,
        (xs.map LeafOp.avx512).filterMap (fun | .avx512 i => some i | .fp _ => none) = xs := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [ih]
    rw [hfm, List.append_assoc, List.append_assoc]
  have hst_exec : execAvx512List (goldilocksStores ++ [.vzeroupper]) sc = .ok sFin := by
    have hrdi : sc.core.readReg .rdi = st.core.readReg .rdi := by simp [Core.readReg, hsc_reg]
    have hrsi : sc.core.readReg .rsi = st.core.readReg .rsi := by simp [Core.readReg, hsc_reg]
    have hw1 : write512? sc.core.memory (sc.core.readReg .rdi) (sc.readZmm .zmm20) = .ok m1 := by
      unfold write512?; rw [hsc_mem, hrdi, huWrite]; rfl
    have hw2 : write512? m1 (sc.core.readReg .rsi) (sc.readZmm .zmm21) = .ok m2 := by
      unfold write512?; rw [(writeBytes64_perm st.core.memory _ _).2, hrsi, hvWrite]; rfl
    have hstep1 : Avx512State.execInstr (.vmovdqu64Store (memBaseDisp .rdi 0) .zmm20) sc =
        .ok { sc with core := { sc.core with memory := m1 } } := by
      dsimp only [Avx512State.execInstr]
      rw [hea sc.core .rdi 0 (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hw1]
      rfl
    have hstep2 : Avx512State.execInstr (.vmovdqu64Store (memBaseDisp .rsi 0) .zmm21)
        { sc with core := { sc.core with memory := m1 } } =
        .ok { sc with core := { sc.core with memory := m2 } } := by
      dsimp only [Avx512State.execInstr]
      rw [hea { sc.core with memory := m1 } .rsi 0 (by decide),
          show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change (write512? m1 (sc.core.readReg .rsi) (sc.readZmm .zmm21)).mapError Avx512Fault.memory >>= _ = _
      rw [hw2]; rfl
    have hstep3 : Avx512State.execInstr .vzeroupper
        { sc with core := { sc.core with memory := m2 } } = .ok sFin := rfl
    simp only [goldilocksStores, List.cons_append, List.nil_append, execAvx512List,
               hstep1, hstep2, hstep3, bind, Except.bind]
  have hfull : execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = .ok sFin := by
    rw [hseq_eq]
    exact execAvx512List_append_ok (execAvx512List_append_ok hpre hcore) hst_exec
  -- Step 4: read back both 64-byte outputs from m2
  have huR : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rdi) 64 = true :=
    read512?_ok_readable huRead
  have hvR : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsi) 64 = true :=
    read512?_ok_readable hvRead
  have hm1R : m1.readable = st.core.memory.readable := (writeBytes64_perm st.core.memory _ _).1
  have hm2R : m2.readable = st.core.memory.readable := ((writeBytes64_perm m1 _ _).1).trans hm1R
  have hReadU : read512? m2 (st.core.readReg .rdi) = .ok uOut := by
    have h1 := read512_writeBytes64_self st.core.memory (st.core.readReg .rdi) uOut huR
    have h1' : read512? m1 (st.core.readReg .rdi) = .ok uOut := h1
    unfold read512? at h1' ⊢
    rw [hm2R, huR, ite_eq_left rfl]
    rw [hm1R, huR, ite_eq_left rfl] at h1'
    have hvec := Except.ok.inj h1'
    rw [← hvec]
    congr 2; funext i
    exact writeBytes64_bytes_ne m1 (st.core.readReg .rsi) (st.core.readReg .rdi + UInt64.ofNat i.val) vOut
      (fun j => hDisj i j)
  have hReadV : read512? m2 (st.core.readReg .rsi) = .ok vOut :=
    read512_writeBytes64_self m1 (st.core.readReg .rsi) vOut (by rw [hm1R]; exact hvR)
  refine ⟨sFin, uOut, vOut, hfull, hsc_reg, hsc_fl, hReadU, hReadV, fun k => ?_⟩
  simpa [hsp6_u, hsp6_v, hsp6_w, uOut, vOut] using hlanes k

/-! ## 6. Kernel 3: 16-Lane `FP32` Explicit-FMA Tree Reduction (`f32_fma_tree16_zmm`) -/

/-- **16-Lane `FP32` Explicit-FMA Balanced Binary-Tree Reduction Leaf Kernel (`f32_fma_tree16_zmm`)**:
System V AMD64 ABI `(acc_ptr : rdi, a_ptr : rsi, b_ptr : rdx, out_ptr : rcx)`:
- Loads 4×16 `FP32` accumulators `acc[0..3]` (`256 B`) from `[rdi + 0..192]` into `zmm0..zmm3`,
  4×16 `FP32` `a[0..3]` from `[rsi + 0..192]` into `zmm4..zmm7`,
  4×16 `FP32` `b[0..3]` from `[rdx + 0..192]` into `zmm8..zmm11`;
- Computes 4 explicit single-round FMAs via `vfmadd213ps512` (`t_k := fma32(b_k, a_k, acc_k)`,
  zero implicit contraction, honoring deterministic `MXCSR = 0x1F80`);
- Reduces in exact canonical `leftSplit` binary-tree order `out = (t_0 + t_1) + (t_2 + t_3)`
  via `vaddps512` (16 parallel `FP32` lanes);
- Stores the 16-lane `FP32` result (`64 B`) to `[rcx + 0]`;
- Ends with `vzeroupper; ret`. -/
def f32_fma_tree16_zmm : Kernel :=
  let ops : List Fp.FpInstr :=
    [ .vmovups512Load .zmm0  (memBaseDisp .rdi 0),
      .vmovups512Load .zmm1  (memBaseDisp .rdi 64),
      .vmovups512Load .zmm2  (memBaseDisp .rdi 128),
      .vmovups512Load .zmm3  (memBaseDisp .rdi 192),
      .vmovups512Load .zmm4  (memBaseDisp .rsi 0),
      .vmovups512Load .zmm5  (memBaseDisp .rsi 64),
      .vmovups512Load .zmm6  (memBaseDisp .rsi 128),
      .vmovups512Load .zmm7  (memBaseDisp .rsi 192),
      .vmovups512Load .zmm8  (memBaseDisp .rdx 0),
      .vmovups512Load .zmm9  (memBaseDisp .rdx 64),
      .vmovups512Load .zmm10 (memBaseDisp .rdx 128),
      .vmovups512Load .zmm11 (memBaseDisp .rdx 192),
      -- Explicit single-round FMA: zmm_{4+k} := b_k * a_k + acc_k (zero implicit contraction!)
      .vfmadd213ps512 .zmm4 .zmm8  .zmm0,
      .vfmadd213ps512 .zmm5 .zmm9  .zmm1,
      .vfmadd213ps512 .zmm6 .zmm10 .zmm2,
      .vfmadd213ps512 .zmm7 .zmm11 .zmm3,
      -- Canonical leftSplit balanced binary-tree reduction: (t0 + t1) + (t2 + t3)
      .vaddps512 .zmm12 .zmm4  .zmm5,
      .vaddps512 .zmm13 .zmm6  .zmm7,
      .vaddps512 .zmm0  .zmm12 .zmm13,
      .vmovups512Store (memBaseDisp .rcx 0) .zmm0 ]
  { symbol := "f32_fma_tree16_zmm"
    body := ops.map LeafOp.fp
    argCount := 4
    usesHwFp := true }

/-! ## 7. Machine-Checked Theorems on All Three Shipped Leaf Kernels -/

theorem blake2b512_g_8way_wellFormed : blake2b512_g_8way_zmm.wellFormed = true := by
  decide +kernel

theorem blake2b512_compress_8way_wellFormed : blake2b512_compress_8way_zmm.wellFormed = true := by
  decide +kernel

theorem goldilocks_butterfly_8way_wellFormed : goldilocks_butterfly_8way_zmm.wellFormed = true := by
  decide +kernel

theorem f32_fma_tree16_wellFormed : f32_fma_tree16_zmm.wellFormed = true := by
  decide +kernel

/-- All 3 shipped G1 leaf kernels satisfy exact encode/decode round-trip, zero denied
control opcodes at every instruction boundary, `vzeroupper; ret` epilogue, and System V
callee-saved GPR preservation. -/
theorem all_shipped_leafKernels_verified :
    (∀ k ∈ [blake2b512_g_8way_zmm, blake2b512_compress_8way_zmm,
            goldilocks_butterfly_8way_zmm, f32_fma_tree16_zmm],
      k.wellFormed = true ∧
      decodeLeafBody (k.body.length + 1) k.emitList = some (k.body, []) ∧
      (∀ off ∈ instructionBoundaryOffsets k.body 0, Fp.isDeniedControlAt (k.emitList.drop off) = none) ∧
      Avx512.decodeAt k.emitBytes (k.emitBytes.size - 4) = some ⟨.vzeroupper, 3⟩ ∧
      Decode.decodeAt k.emitBytes (k.emitBytes.size - 1) = some ⟨Decode.Operation.ret, 1⟩) := by
  intro k hk
  have hwf : k.wellFormed = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact blake2b512_g_8way_wellFormed
    · exact blake2b512_compress_8way_wellFormed
    · exact goldilocks_butterfly_8way_wellFormed
    · exact f32_fma_tree16_wellFormed
  have hdec := leafKernel_decode_encode k hwf []
  rw [List.append_nil] at hdec
  have hepi := leafKernel_ends_vzeroupper_ret k
  exact ⟨hwf, hdec, leafKernel_no_denied_control k hwf, hepi.2.2.1, hepi.2.2.2⟩

/-- `f32_fma_tree16_zmm` passes the full byte-level `ELF.checkTextNoDeniedControl []` scanner
with zero allowed-range exemptions (zero `ldmxcsr`/`stmxcsr`/x87/AMX anywhere in `.text`). -/
theorem f32_fma_tree16_elf_no_denied_control :
    ELF.checkTextNoDeniedControl [] f32_fma_tree16_zmm.emitBytes = .ok () := by
  have hok : (ELF.checkTextNoDeniedControl [] f32_fma_tree16_zmm.emitBytes).isOk = true := by
    decide +kernel
  cases h : ELF.checkTextNoDeniedControl [] f32_fma_tree16_zmm.emitBytes with
  | error e => rw [h] at hok; cases hok
  | ok u => cases u; rfl

/-- `f32_fma_tree16_zmm` uses explicit `vfmadd213ps512` (4 explicit FMA instructions, zero
separate `vmulps512` contraction ambiguity) and zero MXCSR-control instructions. -/
theorem f32_fma_tree16_explicit_fma :
    (f32_fma_tree16_zmm.fpSeq.countP Fp.FpInstr.isFma) = 4 ∧
    (f32_fma_tree16_zmm.fpSeq.all fun i => !i.isMxcsrControl) = true ∧
    (f32_fma_tree16_zmm.fpSeq.any fun | .vmulps512 .. => true | _ => false) = false := by
  decide +kernel

/-- Integer crypto/NTT leaf kernels emit ZERO `Fp.FpInstr` operations (`usesHwFp = false`),
ensuring strict `@[ct]` hardware-FP disjointness. -/
theorem crypto_ntt_leafKernels_zero_hwfp :
    blake2b512_g_8way_zmm.fpSeq = [] ∧
    blake2b512_compress_8way_zmm.fpSeq = [] ∧
    goldilocks_butterfly_8way_zmm.fpSeq = [] := by
  decide +kernel

/-- Exact emitted byte length of `blake2b512_compress_8way_zmm` (`8,880 B`), proved once here
and reused across `FriProverElf`, `WhirProverElf`, `IxckNativeElf`, and `ConIxNativeElf`. -/
theorem blake2b512_compress_8way_zmm_emitList_length :
    blake2b512_compress_8way_zmm.emitList.length = 8880 := by
  decide +kernel

/-- Exact emitted byte length of `goldilocks_butterfly_8way_zmm` (`572 B`), proved once here
and reused across `FriProverElf` and `WhirProverElf`. -/
theorem goldilocks_butterfly_8way_zmm_emitList_length :
    goldilocks_butterfly_8way_zmm.emitList.length = 572 := by
  decide +kernel

end IxCC.X86.Avx2.Avx512.LeafKernel
