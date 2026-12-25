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
def goldilocks_butterfly_8way_zmm : Kernel :=
  let zZero := Zmm.zmm28
  let zEps  := Zmm.zmm29
  let zP    := Zmm.zmm30
  let zOnes := Zmm.zmm31
  let prelude : List Avx512Instr :=
    [ .vmovdqu64Load .zmm0 (memBaseDisp .rdi 0),       -- u
      .vmovdqu64Load .zmm1 (memBaseDisp .rsi 0),       -- v
      .vmovdqu64Load .zmm2 (memBaseDisp .rdx 0),       -- w
      .vpxorq zZero zZero zZero,                        -- 0
      .vpbroadcastqMem zEps  (memBaseDisp .rcx 0),     -- eps = 2^32 - 1
      .vpbroadcastqMem zP    (memBaseDisp .rcx 8),     -- p   = 2^64 - 2^32 + 1
      .vpbroadcastqMem zOnes (memBaseDisp .rcx 16) ]   -- allOnes = ~0
  -- Exact 64×64 → 128-bit product (hi = zmm11, lo = zmm10) via 32-bit limb splitting
  let mul128 : List Avx512Instr :=
    [ .vpandq .zmm3 .zmm1 zEps,       -- v0
      .vpsrlqImm .zmm4 .zmm1 32,      -- v1
      .vpandq .zmm5 .zmm2 zEps,       -- w0
      .vpsrlqImm .zmm6 .zmm2 32,      -- w1
      .vpmullq .zmm7  .zmm3 .zmm5,    -- p00 = v0 * w0
      .vpmullq .zmm8  .zmm3 .zmm6,    -- p01 = v0 * w1
      .vpmullq .zmm9  .zmm4 .zmm5,    -- p10 = v1 * w0
      .vpmullq .zmm11 .zmm4 .zmm6,    -- p11 = v1 * w1
      .vpsrlqImm .zmm12 .zmm7 32,     -- p00 >> 32
      .vpandq .zmm13 .zmm8 zEps,      -- p01 & eps
      .vpandq .zmm14 .zmm9 zEps,      -- p10 & eps
      .vpaddq .zmm12 .zmm12 .zmm13,
      .vpaddq .zmm12 .zmm12 .zmm14,   -- m0
      .vpandq .zmm13 .zmm7 zEps,      -- p00 & eps
      .vpsllqImm .zmm14 .zmm12 32,    -- m0 << 32
      .vporq .zmm10 .zmm13 .zmm14,    -- lo = (p00 & eps) | (m0 << 32)
      .vpsrlqImm .zmm13 .zmm8 32,     -- p01 >> 32
      .vpsrlqImm .zmm14 .zmm9 32,     -- p10 >> 32
      .vpsrlqImm .zmm15 .zmm12 32,    -- m0 >> 32
      .vpaddq .zmm11 .zmm11 .zmm13,
      .vpaddq .zmm11 .zmm11 .zmm14,
      .vpaddq .zmm11 .zmm11 .zmm15 ]  -- hi
  -- Exact Goldilocks reduction of (hi = zmm11, lo = zmm10) mod p → canonical vw in zmm1
  let reduce128 : List Avx512Instr :=
    [ .vpandq .zmm12 .zmm11 zEps,     -- hi0 = hi & eps
      .vpsrlqImm .zmm13 .zmm11 32 ] ++ -- hi1 = hi >> 32
    goldilocksSubWithBorrowEps .zmm14 .zmm10 .zmm13 .zmm15 .zmm16 .zmm17 zEps zOnes ++ -- t0 = lo - hi1 (mod p)
    [ .vpmullq .zmm12 .zmm12 zEps ] ++ -- t1 = hi0 * eps
    goldilocksAddWithCarryEps .zmm15 .zmm14 .zmm12 .zmm16 .zmm17 .zmm18 zEps zOnes ++ -- s = t0 + t1 (mod p)
    goldilocksCanon .zmm1 .zmm15 .zmm16 .zmm17 .zmm18 .zmm19 zZero zP zOnes -- canonical vw < p
  -- Butterfly: u' = (u + vw) % p in zmm20, v' = (u - vw) % p in zmm21
  let butterfly : List Avx512Instr :=
    goldilocksAddWithCarryEps .zmm22 .zmm0 .zmm1 .zmm16 .zmm17 .zmm18 zEps zOnes ++
    goldilocksCanon .zmm20 .zmm22 .zmm16 .zmm17 .zmm18 .zmm19 zZero zP zOnes ++
    goldilocksSubWithBorrowEps .zmm21 .zmm0 .zmm1 .zmm16 .zmm17 .zmm18 zEps zOnes ++
    [ .vmovdqu64Store (memBaseDisp .rdi 0) .zmm20,
      .vmovdqu64Store (memBaseDisp .rsi 0) .zmm21 ]
  { symbol := "goldilocks_butterfly_8way_zmm"
    body := (prelude ++ mul128 ++ reduce128 ++ butterfly).map LeafOp.avx512
    argCount := 4
    usesHwFp := false }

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

end IxCC.X86.Avx2.Avx512.LeafKernel
