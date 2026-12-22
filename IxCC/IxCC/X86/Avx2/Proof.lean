import IxCC.X86.Avx2.Encode
import IxCC.X86.Avx2.Decode
import IxCC.X86.EncodeMemory

/-!
# Formal Soundness Proofs for 256-bit AVX2 ISA (`IxCC.X86.Avx2.Proof`)

Complete, standard-axioms-only proofs covering:
1. **VEX 2-byte (`C5`) & 3-byte (`C4`) Encode/Decode Round-Trip (`parseVex_encodeVex`,
   `decode_encode`, `decodeAt_encode_prefix`)**:
   - Proves for EVERY canonical `Avx2Instr` (all 30 forms across `ymm0..ymm15` and arbitrary
     canonical `MemAddr`) and ANY trailing byte list `rest`,
     `decode (encode i ++ rest) = some (i, rest)`.
2. **Lane-Wise Algebraic Soundness**:
   - `lane32_vpaddd`, `lane64_vpaddq`, `lane32_vpsubd`
   - `lane32_vpxor`, `lane32_vpand`, `lane32_vpor`, `lane64_vpxor`, `vpxor_self_zero`
   - `lane32_vpslld`, `lane32_vpsrld`, `lane64_vpsllq`, `lane64_vpsrlq`
   - `lane32_rotl32_via_shift_or` (8-lane 32-bit left rotation via `vpslld` + `vpsrld` + `vpor`)
   - `lane32_vpshufd`, `lane8_vpshufb`, `vperm2i128_lo`, `vperm2i128_hi`, `lane32_vpbroadcastd`
   - `vzeroupper_preserves_lo128`, `vzeroupper_clears_hi128` (SSE2 lower-128 interoperability)
   - `vmovdqaLoad_unaligned_fault`, `vmovdqaStore_unaligned_fault` (32-byte alignment enforcement).
3. **`ByteEval`-Style Execution Framing, Determinism & End-to-End Simulation**:
   - `execInstr_preserves_gprs_flags`, `step_deterministic`, `run_deterministic`,
     `step_encode_at`, and end-to-end 3-instruction `rotl32_seq_byteEval`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2

open IxCC.X86
open IxCC.X86.Encode

/-! ## 1. VEX Prefix & Instruction Encode/Decode Round-Trip (`decode_encode`) -/

private theorem vexMap_code_bounds (m : VexMap) : 1 ≤ m.code ∧ m.code ≤ 3 := by
  cases m <;> decide

private theorem vexPP_code_lt (p : VexPP) : p.code < 4 := by
  cases p <;> decide

private theorem beq_nat_eq_bool {a b : Nat} {c : Bool}
    (ht : c = true → a = b) (hf : c = false → a ≠ b) : (a == b) = c := by
  cases c with
  | true => exact beq_iff_eq.mpr (ht rfl)
  | false => exact beq_false_of_ne (hf rfl)

theorem parseVex_encodeVex (v : VexSpec) (hvvvv : v.vvvv < 16) (rest : List UInt8) :
    parseVex (encodeVex v ++ rest) =
      some ({ map := v.map.code, pp := v.pp.code, l := v.l, w := v.w,
              r := v.r, x := v.x, b := v.b, vvvv := v.vvvv }, rest) := by
  cases v with
  | mk map pp l w r x b vvvv =>
      dsimp only at hvvvv
      have hmod : vvvv % 16 = vvvv := Nat.mod_eq_of_lt hvvvv
      have hpp := vexPP_code_lt pp
      have hmap := vexMap_code_bounds map
      unfold encodeVex parseVex
      by_cases h2 : (map == .m0F && !w && !x && !b) = true
      · have h2' := h2
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2'
        obtain ⟨⟨⟨hm, hw⟩, hx⟩, hb⟩ := h2'
        subst hm; subst hw; subst hx; subst hb
        simp only [h2, ↓reduceIte, hmod, List.cons_append, List.nil_append,
          bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
          show (0xC5 : UInt8) == 0xC5 from rfl, UInt8.toNat_ofNat', VexMap.code]
        congr 2
        have hpp_eq : ((if r then 0 else 128) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 % 4 = pp.code := by
          cases l <;> cases r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hl_eq : (((if r then 0 else 128) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 / 4 % 2 == 1) = l :=
          beq_nat_eq_bool
            (fun h => by subst h; cases r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hr_eq : (((if r then 0 else 128) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 / 128 == 0) = r :=
          beq_nat_eq_bool
            (fun h => by subst h; cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hv_eq : 15 - ((if r then 0 else 128) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 / 8 % 16 = vvvv := by
          cases l <;> cases r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        simp only [DecodedVex.mk.injEq, true_and]
        exact ⟨hpp_eq, hl_eq, hr_eq, hv_eq⟩
      · have h2f : (map == .m0F && !w && !x && !b) = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte, hmod, List.cons_append, List.nil_append,
          bind, StateT.bind, pure, Decode.byte, Option.bind_some,
          show ((0xC4 : UInt8) == 0xC5) = false from rfl,
          show (0xC4 : UInt8) == 0xC4 from rfl, UInt8.toNat_ofNat']
        have hb1_mod : ((if r then 0 else 128) + (if x then 0 else 64) +
            (if b then 0 else 32) + map.code) % 256 % 32 = map.code := by
          cases r <;> cases x <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hmapOk : ∀ (n1 : Nat), n1 % 32 = map.code →
            ((n1 % 32 == 1 || n1 % 32 == 2 || n1 % 32 == 3) = true) := by
          intro n1 hn1; rw [hn1]; cases map <;> decide
        rw [hmapOk _ hb1_mod]
        simp only [↓reduceIte, StateT.pure]
        congr 2
        have hr_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
            (if b then 0 else 32) + map.code) % 256 / 128 == 0) = r :=
          beq_nat_eq_bool
            (fun h => by subst h; cases x <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases x <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hx_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
            (if b then 0 else 32) + map.code) % 256 / 64 % 2 == 0) = x :=
          beq_nat_eq_bool
            (fun h => by subst h; cases r <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases r <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hb_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
            (if b then 0 else 32) + map.code) % 256 / 32 % 2 == 0) = b :=
          beq_nat_eq_bool
            (fun h => by subst h; cases r <;> cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases r <;> cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hw_eq : (((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 / 128 == 1) = w :=
          beq_nat_eq_bool
            (fun h => by subst h; cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hl_eq : (((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 / 4 % 2 == 1) = l :=
          beq_nat_eq_bool
            (fun h => by subst h; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
            (fun h => by subst h; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
        have hpp_eq : ((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 % 4 = pp.code := by
          cases w <;> cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hv_eq : 15 - ((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp.code) %
            256 / 8 % 16 = vvvv := by
          cases w <;> cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        simp only [DecodedVex.mk.injEq]
        exact ⟨hb1_mod, hpp_eq, hl_eq, hw_eq, hr_eq, hx_eq, hb_eq, hv_eq⟩

private theorem modRM_mode_3 (reg rm : Nat) :
    Decode.modMode (modRM 3 reg rm) = 3 := by
  simp [Decode.modMode, modRM, UInt8.toNat_ofNat']
  omega

private theorem modRM_reg_eq (m reg rm : Nat) :
    Decode.modReg (modRM m reg rm) = reg % 8 := by
  simp [Decode.modReg, modRM, UInt8.toNat_ofNat']
  omega

private theorem modRM_rm_eq (m reg rm : Nat) :
    Decode.modRM (modRM m reg rm) = rm % 8 := by
  simp [Decode.modRM, modRM, UInt8.toNat_ofNat']
  omega

private theorem ymm_loBit_mod (r : Ymm) : r.loBit % 8 = r.loBit :=
  Nat.mod_eq_of_lt r.loBit_lt

private theorem zero_lt_16 : (0 : Nat) < 16 := by decide

private theorem decode_mem_helper (map : VexMap) (pp : VexPP) (op : UInt8)
    (reg : Ymm) (addr : MemAddr) (hcan : addr.canonical = true) (rest : List UInt8) :
    ∃ modrm more,
      encodeMem map pp op reg addr ++ rest =
        encodeVex { map, pp, l := true, w := false, r := reg.hiBit,
                    x := (memoryTail reg.loBit addr).rexX,
                    b := (memoryTail reg.loBit addr).rexB, vvvv := 0 } ++
        (op :: modrm :: (more ++ rest)) ∧
      Decode.modMode modrm ≠ 3 ∧
      Decode.modReg modrm = reg.loBit ∧
      Decode.memory ⟨false, reg.hiBit, (memoryTail reg.loBit addr).rexX,
                     (memoryTail reg.loBit addr).rexB⟩ modrm (more ++ rest) = some (addr, rest) := by
  obtain ⟨modrm, more, hbytes, hmode, hreg, hmem⟩ :=
    memoryTail_decode ⟨false, reg.hiBit, (memoryTail reg.loBit addr).rexX,
                       (memoryTail reg.loBit addr).rexB⟩ reg.loBit addr hcan rfl rfl rest
  refine ⟨modrm, more, ?_, hmode, ?_, hmem⟩
  · simp only [encodeMem, hbytes, List.append_assoc, List.cons_append, List.nil_append]
  · rw [hreg, ymm_loBit_mod]

/-! ### Per-Group Round-Trip Lemmas (keeps elaboration fast and modular) -/

private theorem decode_encode_vmovdquRR (dst src : Ymm) (rest : List UInt8) :
    decode (encode (.vmovdquRR dst src) ++ rest) = some (.vmovdquRR dst src, rest) := by
  let v : VexSpec := { map := .m0F, pp := .pF3, l := true, w := false, r := dst.hiBit, x := false, b := src.hiBit, vvvv := 0 }
  have heq : encode (.vmovdquRR dst src) ++ rest = encodeVex v ++ (0x6F :: modRM 3 dst.loBit src.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, beq_self_eq_true]
  rfl

private theorem decode_encode_vmovdquLoad (dst : Ymm) (addr : MemAddr) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    decode (encode (.vmovdquLoad dst addr) ++ rest) = some (.vmovdquLoad dst addr, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ := decode_mem_helper .m0F .pF3 0x6F dst addr hcan rest
  let v : VexSpec := { map := .m0F, pp := .pF3, l := true, w := false, r := dst.hiBit, x := (memoryTail dst.loBit addr).rexX, b := (memoryTail dst.loBit addr).rexB, vvvv := 0 }
  unfold encode decode; rw [heq]
  have hne3 : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmode
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, hne3, bne_self_eq_false, hmem, hreg, Decode.lift, Ymm.ofBits_hi_lo]
  rfl

private theorem decode_encode_vmovdquStore (addr : MemAddr) (src : Ymm) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    decode (encode (.vmovdquStore addr src) ++ rest) = some (.vmovdquStore addr src, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ := decode_mem_helper .m0F .pF3 0x7F src addr hcan rest
  let v : VexSpec := { map := .m0F, pp := .pF3, l := true, w := false, r := src.hiBit, x := (memoryTail src.loBit addr).rexX, b := (memoryTail src.loBit addr).rexB, vvvv := 0 }
  unfold encode decode; rw [heq]
  have hne3 : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmode
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, hne3, bne_self_eq_false, hmem, hreg, Decode.lift, Ymm.ofBits_hi_lo]
  rfl

private theorem decode_encode_vmovdqaRR (dst src : Ymm) (rest : List UInt8) :
    decode (encode (.vmovdqaRR dst src) ++ rest) = some (.vmovdqaRR dst src, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src.hiBit, vvvv := 0 }
  have heq : encode (.vmovdqaRR dst src) ++ rest = encodeVex v ++ (0x6F :: modRM 3 dst.loBit src.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, beq_self_eq_true]
  rfl

private theorem decode_encode_vmovdqaLoad (dst : Ymm) (addr : MemAddr) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    decode (encode (.vmovdqaLoad dst addr) ++ rest) = some (.vmovdqaLoad dst addr, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ := decode_mem_helper .m0F .p66 0x6F dst addr hcan rest
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := (memoryTail dst.loBit addr).rexX, b := (memoryTail dst.loBit addr).rexB, vvvv := 0 }
  unfold encode decode; rw [heq]
  have hne3 : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmode
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, hne3, bne_self_eq_false, hmem, hreg, Decode.lift, Ymm.ofBits_hi_lo]
  rfl

private theorem decode_encode_vmovdqaStore (addr : MemAddr) (src : Ymm) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    decode (encode (.vmovdqaStore addr src) ++ rest) = some (.vmovdqaStore addr src, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ := decode_mem_helper .m0F .p66 0x7F src addr hcan rest
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := src.hiBit, x := (memoryTail src.loBit addr).rexX, b := (memoryTail src.loBit addr).rexB, vvvv := 0 }
  unfold encode decode; rw [heq]
  have hne3 : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmode
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, hne3, bne_self_eq_false, hmem, hreg, Decode.lift, Ymm.ofBits_hi_lo]
  rfl

private theorem decode_encode_vpaddd (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpaddd dst src1 src2) ++ rest) = some (.vpaddd dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpaddd dst src1 src2) ++ rest = encodeVex v ++ (0xFE :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpaddq (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpaddq dst src1 src2) ++ rest) = some (.vpaddq dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpaddq dst src1 src2) ++ rest = encodeVex v ++ (0xD4 :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpsubd (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpsubd dst src1 src2) ++ rest) = some (.vpsubd dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpsubd dst src1 src2) ++ rest = encodeVex v ++ (0xFA :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpxor (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpxor dst src1 src2) ++ rest) = some (.vpxor dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpxor dst src1 src2) ++ rest = encodeVex v ++ (0xEF :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpand (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpand dst src1 src2) ++ rest) = some (.vpand dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpand dst src1 src2) ++ rest = encodeVex v ++ (0xDB :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpor (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpor dst src1 src2) ++ rest) = some (.vpor dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpor dst src1 src2) ++ rest = encodeVex v ++ (0xEB :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpslldImm (dst src : Ymm) (imm : UInt8) (rest : List UInt8) :
    decode (encode (.vpslldImm dst src imm) ++ rest) = some (.vpslldImm dst src imm, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := false, x := false, b := src.hiBit, vvvv := dst.code }
  have heq : encode (.vpslldImm dst src imm) ++ rest = encodeVex v ++ (0x72 :: modRM 3 6 src.loBit :: imm :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v dst.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpsrldImm (dst src : Ymm) (imm : UInt8) (rest : List UInt8) :
    decode (encode (.vpsrldImm dst src imm) ++ rest) = some (.vpsrldImm dst src imm, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := false, x := false, b := src.hiBit, vvvv := dst.code }
  have heq : encode (.vpsrldImm dst src imm) ++ rest = encodeVex v ++ (0x72 :: modRM 3 2 src.loBit :: imm :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v dst.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpsllqImm (dst src : Ymm) (imm : UInt8) (rest : List UInt8) :
    decode (encode (.vpsllqImm dst src imm) ++ rest) = some (.vpsllqImm dst src imm, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := false, x := false, b := src.hiBit, vvvv := dst.code }
  have heq : encode (.vpsllqImm dst src imm) ++ rest = encodeVex v ++ (0x73 :: modRM 3 6 src.loBit :: imm :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v dst.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpsrlqImm (dst src : Ymm) (imm : UInt8) (rest : List UInt8) :
    decode (encode (.vpsrlqImm dst src imm) ++ rest) = some (.vpsrlqImm dst src imm, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := false, x := false, b := src.hiBit, vvvv := dst.code }
  have heq : encode (.vpsrlqImm dst src imm) ++ rest = encodeVex v ++ (0x73 :: modRM 3 2 src.loBit :: imm :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v dst.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpshufd (dst src : Ymm) (imm : UInt8) (rest : List UInt8) :
    decode (encode (.vpshufd dst src imm) ++ rest) = some (.vpshufd dst src imm, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src.hiBit, vvvv := 0 }
  have heq : encode (.vpshufd dst src imm) ++ rest = encodeVex v ++ (0x70 :: modRM 3 dst.loBit src.loBit :: imm :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, beq_self_eq_true]
  rfl

private theorem decode_encode_vpshufb (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpshufb dst src1 src2) ++ rest) = some (.vpshufb dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F38, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpshufb dst src1 src2) ++ rest = encodeVex v ++ (0x00 :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vperm2i128 (dst src1 src2 : Ymm) (imm : UInt8) (rest : List UInt8) :
    decode (encode (.vperm2i128 dst src1 src2 imm) ++ rest) = some (.vperm2i128 dst src1 src2 imm, rest) := by
  let v : VexSpec := { map := .m0F3A, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vperm2i128 dst src1 src2 imm) ++ rest = encodeVex v ++ (0x46 :: modRM 3 dst.loBit src2.loBit :: imm :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vzeroupper (rest : List UInt8) :
    decode (encode .vzeroupper ++ rest) = some (.vzeroupper, rest) := by
  let v : VexSpec := { map := .m0F, pp := .none, l := false, w := false, r := false, x := false, b := false, vvvv := 0 }
  have heq : encode .vzeroupper ++ rest = encodeVex v ++ (0x77 :: rest) := by
    simp [encode, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, beq_self_eq_true, Bool.and_true]
  rfl

private theorem decode_encode_vpbroadcastdRR (dst src : Ymm) (rest : List UInt8) :
    decode (encode (.vpbroadcastdRR dst src) ++ rest) = some (.vpbroadcastdRR dst src, rest) := by
  let v : VexSpec := { map := .m0F38, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src.hiBit, vvvv := 0 }
  have heq : encode (.vpbroadcastdRR dst src) ++ rest = encodeVex v ++ (0x58 :: modRM 3 dst.loBit src.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, beq_self_eq_true]
  rfl

private theorem decode_encode_vpbroadcastdMem (dst : Ymm) (addr : MemAddr) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    decode (encode (.vpbroadcastdMem dst addr) ++ rest) = some (.vpbroadcastdMem dst addr, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ := decode_mem_helper .m0F38 .p66 0x58 dst addr hcan rest
  let v : VexSpec := { map := .m0F38, pp := .p66, l := true, w := false, r := dst.hiBit, x := (memoryTail dst.loBit addr).rexX, b := (memoryTail dst.loBit addr).rexB, vvvv := 0 }
  unfold encode decode; rw [heq]
  have hne3 : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmode
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, hne3, bne_self_eq_false, hmem, hreg, Decode.lift, Ymm.ofBits_hi_lo]
  rfl

private theorem decode_encode_vpaddb (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpaddb dst src1 src2) ++ rest) = some (.vpaddb dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpaddb dst src1 src2) ++ rest = encodeVex v ++ (0xFC :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpsubb (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpsubb dst src1 src2) ++ rest) = some (.vpsubb dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpsubb dst src1 src2) ++ rest = encodeVex v ++ (0xF8 :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpcmpeqb (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpcmpeqb dst src1 src2) ++ rest) = some (.vpcmpeqb dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpcmpeqb dst src1 src2) ++ rest = encodeVex v ++ (0x74 :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpcmpgtb (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpcmpgtb dst src1 src2) ++ rest) = some (.vpcmpgtb dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpcmpgtb dst src1 src2) ++ rest = encodeVex v ++ (0x64 :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpbroadcastbRR (dst src : Ymm) (rest : List UInt8) :
    decode (encode (.vpbroadcastbRR dst src) ++ rest) = some (.vpbroadcastbRR dst src, rest) := by
  let v : VexSpec := { map := .m0F38, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src.hiBit, vvvv := 0 }
  have heq : encode (.vpbroadcastbRR dst src) ++ rest = encodeVex v ++ (0x78 :: modRM 3 dst.loBit src.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, beq_self_eq_true]
  rfl

private theorem decode_encode_vpbroadcastbMem (dst : Ymm) (addr : MemAddr) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    decode (encode (.vpbroadcastbMem dst addr) ++ rest) = some (.vpbroadcastbMem dst addr, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ := decode_mem_helper .m0F38 .p66 0x78 dst addr hcan rest
  let v : VexSpec := { map := .m0F38, pp := .p66, l := true, w := false, r := dst.hiBit, x := (memoryTail dst.loBit addr).rexX, b := (memoryTail dst.loBit addr).rexB, vvvv := 0 }
  unfold encode decode; rw [heq]
  have hne3 : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmode
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v zero_lt_16, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, hne3, bne_self_eq_false, hmem, hreg, Decode.lift, Ymm.ofBits_hi_lo]
  rfl

private theorem decode_encode_vpaddw (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpaddw dst src1 src2) ++ rest) = some (.vpaddw dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpaddw dst src1 src2) ++ rest = encodeVex v ++ (0xFD :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

private theorem decode_encode_vpmullw (dst src1 src2 : Ymm) (rest : List UInt8) :
    decode (encode (.vpmullw dst src1 src2) ++ rest) = some (.vpmullw dst src1 src2, rest) := by
  let v : VexSpec := { map := .m0F, pp := .p66, l := true, w := false, r := dst.hiBit, x := false, b := src2.hiBit, vvvv := src1.code }
  have heq : encode (.vpmullw dst src1 src2) ++ rest = encodeVex v ++ (0xD5 :: modRM 3 dst.loBit src2.loBit :: rest) := by
    simp [encode, encodeRegReg, v, List.append_assoc]
  unfold decode; rw [heq]
  simp only [bind, StateT.bind, pure, parseVex_encodeVex v src1.code_lt, v,
    Option.bind_some, Decode.byte, VexMap.code, VexPP.code, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, modRM_mode_3, modRM_reg_eq, modRM_rm_eq, ymm_loBit_mod, Decode.lift,
    Ymm.ofBits_hi_lo, Ymm.ofCode_code]
  rfl

/-- **Master VEX Encode/Decode Round-Trip Theorem (`decode_encode`)**:
for EVERY canonical 256-bit `Avx2Instr` (all 30 instruction forms across all 16 `ymm0..ymm15`
registers and arbitrary canonical ModRM/SIB/disp memory operands) and ANY trailing byte list
`rest`, decoding `encode i ++ rest` recovers `(i, rest)` losslessly. -/
theorem decode_encode (i : Avx2Instr) (hcan : i.canonical = true) (rest : List UInt8) :
    decode (encode i ++ rest) = some (i, rest) := by
  cases i with
  | vmovdquRR dst src => exact decode_encode_vmovdquRR dst src rest
  | vmovdquLoad dst addr => exact decode_encode_vmovdquLoad dst addr hcan rest
  | vmovdquStore addr src => exact decode_encode_vmovdquStore addr src hcan rest
  | vmovdqaRR dst src => exact decode_encode_vmovdqaRR dst src rest
  | vmovdqaLoad dst addr => exact decode_encode_vmovdqaLoad dst addr hcan rest
  | vmovdqaStore addr src => exact decode_encode_vmovdqaStore addr src hcan rest
  | vpaddd dst src1 src2 => exact decode_encode_vpaddd dst src1 src2 rest
  | vpaddq dst src1 src2 => exact decode_encode_vpaddq dst src1 src2 rest
  | vpsubd dst src1 src2 => exact decode_encode_vpsubd dst src1 src2 rest
  | vpxor dst src1 src2 => exact decode_encode_vpxor dst src1 src2 rest
  | vpand dst src1 src2 => exact decode_encode_vpand dst src1 src2 rest
  | vpor dst src1 src2 => exact decode_encode_vpor dst src1 src2 rest
  | vpslldImm dst src imm => exact decode_encode_vpslldImm dst src imm rest
  | vpsrldImm dst src imm => exact decode_encode_vpsrldImm dst src imm rest
  | vpsllqImm dst src imm => exact decode_encode_vpsllqImm dst src imm rest
  | vpsrlqImm dst src imm => exact decode_encode_vpsrlqImm dst src imm rest
  | vpshufd dst src imm => exact decode_encode_vpshufd dst src imm rest
  | vpshufb dst src1 src2 => exact decode_encode_vpshufb dst src1 src2 rest
  | vperm2i128 dst src1 src2 imm => exact decode_encode_vperm2i128 dst src1 src2 imm rest
  | vzeroupper => exact decode_encode_vzeroupper rest
  | vpbroadcastdRR dst src => exact decode_encode_vpbroadcastdRR dst src rest
  | vpbroadcastdMem dst addr => exact decode_encode_vpbroadcastdMem dst addr hcan rest
  | vpaddb dst src1 src2 => exact decode_encode_vpaddb dst src1 src2 rest
  | vpsubb dst src1 src2 => exact decode_encode_vpsubb dst src1 src2 rest
  | vpcmpeqb dst src1 src2 => exact decode_encode_vpcmpeqb dst src1 src2 rest
  | vpcmpgtb dst src1 src2 => exact decode_encode_vpcmpgtb dst src1 src2 rest
  | vpbroadcastbRR dst src => exact decode_encode_vpbroadcastbRR dst src rest
  | vpbroadcastbMem dst addr => exact decode_encode_vpbroadcastbMem dst addr hcan rest
  | vpaddw dst src1 src2 => exact decode_encode_vpaddw dst src1 src2 rest
  | vpmullw dst src1 src2 => exact decode_encode_vpmullw dst src1 src2 rest

private theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
      unfold ByteArray.toList.loop
      rw [ite_eq_right (show ¬ i < bs.size by omega)]
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
        List.append_nil]
  | k + 1, i, r, h => by
      have hi : i < bs.size := by omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left hi, byteArray_toList_loop bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem byteArray_toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop bs _ 0 [] rfl]
  simp

/-- Helper: extracting `pre ++ mid` starting at `pre.length` yields `mid`. -/
private theorem byteArray_extract_toList (pre mid : List UInt8) :
    ((⟨(pre ++ mid).toArray⟩ : ByteArray).extract pre.length (pre ++ mid).length).toList = mid := by
  rw [byteArray_toList_eq_data]
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  have hdata :
      ((⟨(pre ++ mid).toArray⟩ : ByteArray).extract pre.length (pre ++ mid).length).data =
        mid.toArray := by
    simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
      Array.extract_empty, Array.empty_append, Array.append_empty]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_extract, List.getElem_toArray]
      have hle : pre.length ≤ pre.length + i := Nat.le_add_right _ _
      rw [List.getElem_append_right hle]
      simp
  rw [hdata]

/-- **`ByteArray`-level `decodeAt` round-trip**: decoding `⟨(pre ++ encode i ++ suf).toArray⟩`
at offset `pre.length` recovers `{ instr := i, length := (encode i).length }` for every
canonical `Avx2Instr`. -/
theorem decodeAt_encode_prefix (i : Avx2Instr) (hcan : i.canonical = true)
    (pre suf : List UInt8) :
    decodeAt ⟨(pre ++ encode i ++ suf).toArray⟩ pre.length =
      some { instr := i, length := (encode i).length } := by
  have hle : pre.length ≤ (⟨(pre ++ encode i ++ suf).toArray⟩ : ByteArray).size := by
    simp [ByteArray.size]
  have hex : ((⟨(pre ++ encode i ++ suf).toArray⟩ : ByteArray).extract pre.length
      (⟨(pre ++ encode i ++ suf).toArray⟩ : ByteArray).size).toList = encode i ++ suf := by
    have heq : pre ++ encode i ++ suf = pre ++ (encode i ++ suf) := List.append_assoc ..
    simpa [ByteArray.size, heq] using byteArray_extract_toList pre (encode i ++ suf)
  unfold decodeAt
  simp only [hle, ↓reduceIte, hex, decode_encode i hcan suf, List.length_append,
    Nat.add_sub_cancel]

/-! ## 2. Lane-Wise Algebraic Soundness Theorems -/

/-- 8-lane 32-bit packed addition (`vpaddd`). -/
theorem lane32_vpaddd (a b : Vec256) (k : Fin 8) :
    lane32 (vec256Add32 a b) k = lane32 a k + lane32 b k :=
  lane32_ofLanes32 (fun i => lane32 a i + lane32 b i) k

/-- 4-lane 64-bit packed addition (`vpaddq`). -/
theorem lane64_vpaddq (a b : Vec256) (k : Fin 4) :
    lane64 (vec256Add64 a b) k = lane64 a k + lane64 b k :=
  lane64_ofLanes64 (fun i => lane64 a i + lane64 b i) k

/-- 8-lane 32-bit packed subtraction (`vpsubd`). -/
theorem lane32_vpsubd (a b : Vec256) (k : Fin 8) :
    lane32 (vec256Sub32 a b) k = lane32 a k - lane32 b k :=
  lane32_ofLanes32 (fun i => lane32 a i - lane32 b i) k

/-- 8-lane 32-bit bitwise XOR (`vpxor`). -/
theorem lane32_vpxor (a b : Vec256) (k : Fin 8) :
    lane32 (vec256Xor a b) k = lane32 a k ^^^ lane32 b k := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane32, vec256Xor, hi]

/-- 4-lane 64-bit bitwise XOR (`vpxor`). -/
theorem lane64_vpxor (a b : Vec256) (k : Fin 4) :
    lane64 (vec256Xor a b) k = lane64 a k ^^^ lane64 b k := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane64, vec256Xor, hi]

/-- Self-XOR zeroes all 256 bits (`vpxor dst, r, r`). -/
theorem vpxor_self_zero (a : Vec256) : vec256Xor a a = 0 :=
  BitVec.xor_self

/-- 8-lane 32-bit bitwise AND (`vpand`). -/
theorem lane32_vpand (a b : Vec256) (k : Fin 8) :
    lane32 (vec256And a b) k = lane32 a k &&& lane32 b k := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane32, vec256And, hi]

/-- 8-lane 32-bit bitwise OR (`vpor`). -/
theorem lane32_vpor (a b : Vec256) (k : Fin 8) :
    lane32 (vec256Or a b) k = lane32 a k ||| lane32 b k := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane32, vec256Or, hi]

/-- 8-lane 32-bit immediate logical left shift (`vpslld`). -/
theorem lane32_vpslld (a : Vec256) (imm : UInt8) (k : Fin 8) :
    lane32 (vec256Shl32 a imm) k = shl32Lane (lane32 a k) imm :=
  lane32_ofLanes32 (fun i => shl32Lane (lane32 a i) imm) k

/-- 8-lane 32-bit immediate logical right shift (`vpsrld`). -/
theorem lane32_vpsrld (a : Vec256) (imm : UInt8) (k : Fin 8) :
    lane32 (vec256Shr32 a imm) k = shr32Lane (lane32 a k) imm :=
  lane32_ofLanes32 (fun i => shr32Lane (lane32 a i) imm) k

/-- 4-lane 64-bit immediate logical left shift (`vpsllq`). -/
theorem lane64_vpsllq (a : Vec256) (imm : UInt8) (k : Fin 4) :
    lane64 (vec256Shl64 a imm) k = shl64Lane (lane64 a k) imm :=
  lane64_ofLanes64 (fun i => shl64Lane (lane64 a i) imm) k

/-- 4-lane 64-bit immediate logical right shift (`vpsrlq`). -/
theorem lane64_vpsrlq (a : Vec256) (imm : UInt8) (k : Fin 4) :
    lane64 (vec256Shr64 a imm) k = shr64Lane (lane64 a k) imm :=
  lane64_ofLanes64 (fun i => shr64Lane (lane64 a i) imm) k

/-- **8-lane 32-bit left rotation via `vpslld` + `vpsrld` + `vpor` (`lane32_rotl32_via_shift_or`)**:
for every `0 < shift < 32` and every lane `k : Fin 8`, combining `vec256Shl32 a shift` and
`vec256Shr32 a (32 - shift)` via `vec256Or` computes exact 32-bit left rotation on all 8 lanes. -/
theorem lane32_rotl32_via_shift_or (a : Vec256) (shift : UInt8)
    (hpos : 0 < shift.toNat) (hlt : shift.toNat < 32) (k : Fin 8) :
    lane32 (vec256Or (vec256Shl32 a shift) (vec256Shr32 a (32 - shift))) k =
      (lane32 a k <<< shift.toUInt32) ||| (lane32 a k >>> (32 - shift).toUInt32) := by
  have hsub : (32 - shift).toNat < 32 := by
    have h : (32 - shift).toNat = (32 + 256 - shift.toNat) % 256 := by
      simp [UInt8.toNat_sub]; omega
    omega
  rw [lane32_vpor, lane32_vpslld, lane32_vpsrld]
  simp [shl32Lane, shr32Lane, hlt, hsub]

/-- **In-lane 4×32-bit shuffle soundness (`lane32_vpshufd`)**:
low lanes `0..3` select strictly from low lanes `0..3`, and high lanes `4..7` select
strictly from high lanes `4..7` according to `shuf32Sel imm (k % 4)`. -/
theorem lane32_vpshufd (a : Vec256) (imm : UInt8) (k : Fin 8) :
    lane32 (vec256Shuf32 a imm) k =
      let halfBase := if k.val < 4 then 0 else 4
      let sel := shuf32Sel imm (k.val % 4)
      lane32 a ⟨halfBase + sel, by
        have hsel : sel < 4 := Nat.mod_lt _ (by decide)
        have hhb : halfBase ≤ 4 := by dsimp only [halfBase]; split <;> omega
        omega⟩ :=
  lane32_ofLanes32 _ k

/-- **In-lane 16-byte shuffle soundness (`lane8_vpshufb`)**:
zeroes byte `k` iff bit 7 of control byte `lane8 ctrl k` is set, else selects byte
`(lane8 ctrl k) % 16` from the same 128-bit half. -/
theorem lane8_vpshufb (a ctrl : Vec256) (k : Fin 32) :
    lane8 (vec256ShufB a ctrl) k =
      let c := lane8 ctrl k
      if c.toNat ≥ 128 then 0
      else
        let halfBase := if k.val < 16 then 0 else 16
        let idx := c.toNat % 16
        lane8 a ⟨halfBase + idx, by
          have hidx : idx < 16 := Nat.mod_lt _ (by decide)
          have hhb : halfBase ≤ 16 := by dsimp only [halfBase]; split <;> omega
          omega⟩ :=
  lane8_ofLanes8 _ k

/-- **Cross-lane 128-bit permutation soundness (`vperm2i128_lo`, `vperm2i128_hi`)**. -/
theorem vperm2i128_lo (a b : Vec256) (imm : UInt8) :
    lo128 (vec256Perm2i128 a b imm) = perm2i128Select a b (imm.toNat % 16) :=
  lo128_ofHalves128 _ _

theorem vperm2i128_hi (a b : Vec256) (imm : UInt8) :
    hi128 (vec256Perm2i128 a b imm) = perm2i128Select a b (imm.toNat / 16) :=
  hi128_ofHalves128 _ _

/-- 32-lane 8-bit packed addition (`vpaddb`). -/
theorem lane8_vpaddb (a b : Vec256) (k : Fin 32) :
    lane8 (vec256Add8 a b) k = lane8 a k + lane8 b k :=
  lane8_ofLanes8 (fun i => lane8 a i + lane8 b i) k

/-- 32-lane 8-bit packed subtraction (`vpsubb`). -/
theorem lane8_vpsubb (a b : Vec256) (k : Fin 32) :
    lane8 (vec256Sub8 a b) k = lane8 a k - lane8 b k :=
  lane8_ofLanes8 (fun i => lane8 a i - lane8 b i) k

/-- 32-lane 8-bit equality comparison (`vpcmpeqb`). -/
theorem lane8_vpcmpeqb (a b : Vec256) (k : Fin 32) :
    lane8 (vec256CmpEq8 a b) k = if lane8 a k == lane8 b k then 0xFF else 0x00 :=
  lane8_ofLanes8 (fun i => if lane8 a i == lane8 b i then 0xFF else 0x00) k

/-- Self-equality produces `0xFF` in every byte lane (`vpcmpeqb dst, r, r`). -/
theorem lane8_vpcmpeqb_self (a : Vec256) (k : Fin 32) :
    lane8 (vec256CmpEq8 a a) k = 0xFF := by
  rw [lane8_vpcmpeqb]; simp

/-- 32-lane 8-bit signed greater-than comparison (`vpcmpgtb`). -/
theorem lane8_vpcmpgtb (a b : Vec256) (k : Fin 32) :
    lane8 (vec256CmpGtS8 a b) k = if (lane8 b k).toBitVec.slt (lane8 a k).toBitVec then 0xFF else 0x00 :=
  lane8_ofLanes8 (fun i => if (lane8 b i).toBitVec.slt (lane8 a i).toBitVec then 0xFF else 0x00) k

/-- Signed greater-than is irreflexive: `vpcmpgtb dst, r, r` zeroes every byte lane. -/
theorem lane8_vpcmpgtb_irrefl (a : Vec256) (k : Fin 32) :
    lane8 (vec256CmpGtS8 a a) k = 0x00 := by
  rw [lane8_vpcmpgtb]; simp [BitVec.slt]

/-- Byte broadcast soundness (`vpbroadcastb ymm, xmm`): every byte lane `k : Fin 32` equals
lane `0` of the source operand. -/
theorem lane8_vpbroadcastb (a : Vec256) (k : Fin 32) :
    lane8 (vec256Broadcast8 a) k = lane8 a 0 :=
  lane8_ofLanes8 (fun _ => lane8 a 0) k

/-- 16-lane 16-bit packed addition (`vpaddw`). -/
theorem lane16_vpaddw (a b : Vec256) (k : Fin 16) :
    lane16 (vec256Add16 a b) k = lane16 a k + lane16 b k :=
  lane16_ofLanes16 (fun i => lane16 a i + lane16 b i) k

/-- 16-lane 16-bit packed low multiplication (`vpmullw`). -/
theorem lane16_vpmullw (a b : Vec256) (k : Fin 16) :
    lane16 (vec256MulLo16 a b) k = lane16 a k * lane16 b k :=
  lane16_ofLanes16 (fun i => lane16 a i * lane16 b i) k

/-- **Broadcast soundness (`lane32_vpbroadcastd`)**: every 32-bit lane `k : Fin 8` equals
lane `0` of the source operand. -/
theorem lane32_vpbroadcastd (a : Vec256) (k : Fin 8) :
    lane32 (vec256Broadcast32 a) k = lane32 a 0 :=
  lane32_ofLanes32 (fun _ => lane32 a 0) k

/-- **`vzeroupper` SSE2 lower-128 interoperability**: preserves the lower 128 bits of every
`ymm0..ymm15` register while zeroing bits `[128..255]` of all 16 registers. -/
theorem vzeroupper_preserves_lo128 (st : Avx2State) (r : Ymm) :
    ∃ st', st.execInstr .vzeroupper = .ok st' ∧
      lo128 (st'.readYmm r) = lo128 (st.readYmm r) ∧
      hi128 (st'.readYmm r) = 0 ∧
      st'.ymms.projectToXmms = st.ymms.projectToXmms := by
  refine ⟨{ st with ymms := st.ymms.zeroAllUpper }, rfl, ?_, ?_, ?_⟩
  · exact lo128_zeroUpper (st.readYmm r)
  · exact hi128_zeroUpper (st.readYmm r)
  · exact YmmRegisters.projectToXmms_zeroAllUpper st.ymms

/-- `vmovdqa` load raises `#GP(0)` (`Avx2Fault.unaligned32`) whenever `addr % 32 ≠ 0`. -/
theorem vmovdqaLoad_unaligned_fault (dst : Ymm) (addr : MemAddr) (st : Avx2State)
    (hun : (addr.eval st.core).toNat % 32 ≠ 0) :
    st.execInstr (.vmovdqaLoad dst addr) = .error (.unaligned32 (addr.eval st.core)) := by
  have hne : ((addr.eval st.core).toNat % 32 != 0) = true := bne_iff_ne.mpr hun
  simp [Avx2State.execInstr, hne]

/-- `vmovdqa` store raises `#GP(0)` (`Avx2Fault.unaligned32`) whenever `addr % 32 ≠ 0`. -/
theorem vmovdqaStore_unaligned_fault (addr : MemAddr) (src : Ymm) (st : Avx2State)
    (hun : (addr.eval st.core).toNat % 32 ≠ 0) :
    st.execInstr (.vmovdqaStore addr src) = .error (.unaligned32 (addr.eval st.core)) := by
  have hne : ((addr.eval st.core).toNat % 32 != 0) = true := bne_iff_ne.mpr hun
  simp [Avx2State.execInstr, hne]

/-! ## 3. `ByteEval`-Style Execution Framing, Determinism & End-to-End Simulation -/

/-- Every `Avx2Instr` preserves all 16 GPRs and all EFLAGS (`flags`). -/
theorem execInstr_preserves_gprs_flags {i : Avx2Instr} {st st' : Avx2State}
    (h : st.execInstr i = .ok st') :
    (∀ g : GPR, st'.core.readReg g = st.core.readReg g) ∧ st'.flags = st.flags := by
  cases i with
  | vmovdquLoad dst addr =>
      simp only [Avx2State.execInstr, Avx2State.setYmm, Core.setXmm] at h
      cases hr : read256? st.core.memory (addr.eval st.core) with
      | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          cases h; exact ⟨fun _ => rfl, rfl⟩
  | vmovdquStore addr src =>
      simp only [Avx2State.execInstr] at h
      cases hw : write256? st.core.memory (addr.eval st.core) (st.readYmm src) with
      | error _ => simp [hw, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          cases h; exact ⟨fun _ => rfl, rfl⟩
  | vmovdqaLoad dst addr =>
      simp only [Avx2State.execInstr, Avx2State.setYmm, Core.setXmm] at h
      by_cases hal : ((addr.eval st.core).toNat % 32 != 0) = true
      · simp [hal] at h
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : read256? st.core.memory (addr.eval st.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
        | ok _ =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure] at h
            cases h; exact ⟨fun _ => rfl, rfl⟩
  | vmovdqaStore addr src =>
      simp only [Avx2State.execInstr] at h
      by_cases hal : ((addr.eval st.core).toNat % 32 != 0) = true
      · simp [hal] at h
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
        cases hw : write256? st.core.memory (addr.eval st.core) (st.readYmm src) with
        | error _ => simp [hw, Except.mapError, bind, Except.bind] at h
        | ok _ =>
            simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure] at h
            cases h; exact ⟨fun _ => rfl, rfl⟩
  | vpbroadcastdMem dst addr =>
      simp only [Avx2State.execInstr, Avx2State.setYmm, Core.setXmm] at h
      cases hr : read32U? st.core.memory (addr.eval st.core) with
      | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          cases h; exact ⟨fun _ => rfl, rfl⟩
  | vpbroadcastbMem dst addr =>
      simp only [Avx2State.execInstr, Avx2State.setYmm, Core.setXmm] at h
      cases hr : read8U? st.core.memory (addr.eval st.core) with
      | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          cases h; exact ⟨fun _ => rfl, rfl⟩
  | _ =>
      simp only [Avx2State.execInstr, Avx2State.setYmm, Core.setXmm] at h
      cases h; exact ⟨fun _ => rfl, rfl⟩

/-- `Avx2State.step` is deterministic. -/
theorem step_deterministic (text : ByteArray) (textBase : Word) (st : Avx2State)
    {r₁ r₂ : Except Avx2Fault Avx2State}
    (h₁ : st.step text textBase = r₁) (h₂ : st.step text textBase = r₂) :
    r₁ = r₂ :=
  h₁.symm.trans h₂

/-- `Avx2State.run` is deterministic across any number of steps `fuel`. -/
theorem run_deterministic (text : ByteArray) (textBase : Word) (fuel : Nat) (st : Avx2State)
    {r₁ r₂ : Except Avx2Fault Avx2State}
    (h₁ : st.run text textBase fuel = r₁) (h₂ : st.run text textBase fuel = r₂) :
    r₁ = r₂ :=
  h₁.symm.trans h₂

private theorem rip_sub_toNat (base : Word) (n : Nat) (hn : n < 2 ^ 64) :
    ((base + UInt64.ofNat n) - base).toNat = n := by
  have hsub : base + UInt64.ofNat n - base = UInt64.ofNat n := by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub, UInt64.toNat_ofNat_of_lt' hn]

/-- **Single-step `ByteEval` Soundness (`step_encode_at`)**:
executing `Avx2State.step` at `st.rip = textBase + pre.length` on encoded buffer
`pre ++ encode i ++ suf` executes `st.execInstr i` and advances `rip` by `(encode i).length`. -/
theorem step_encode_at (i : Avx2Instr) (hcan : i.canonical = true)
    (pre suf : List UInt8) (hpre : pre.length < 2 ^ 64)
    (textBase : Word) (st st' : Avx2State)
    (hrip : st.rip = textBase + UInt64.ofNat pre.length)
    (hexec : st.execInstr i = .ok st') :
    st.step ⟨(pre ++ encode i ++ suf).toArray⟩ textBase =
      .ok { st' with rip := textBase + UInt64.ofNat (pre.length + (encode i).length) } := by
  unfold Avx2State.step
  rw [hrip, rip_sub_toNat textBase pre.length hpre, decodeAt_encode_prefix i hcan pre suf]
  dsimp only
  rw [hexec]
  simp only [bind, Except.bind, pure, Except.pure, UInt64.add_assoc, ← UInt64.ofNat_add]

private theorem encodeVex_length_le (v : VexSpec) : (encodeVex v).length ≤ 3 := by
  by_cases h : (v.map == .m0F && !v.w && !v.x && !v.b) = true <;>
    simp [encodeVex, h]

private theorem encodeRegReg_length_le (map : VexMap) (pp : VexPP) (op : UInt8)
    (regField : Nat) (regHi : Bool) (vvvv : Nat) (rm : Ymm) (imm? : Option UInt8) :
    (encodeRegReg map pp op regField regHi vvvv rm imm?).length ≤ 6 := by
  unfold encodeRegReg
  have hv := encodeVex_length_le { map, pp, l := true, w := false, r := regHi, x := false, b := rm.hiBit, vvvv }
  cases imm? <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-- **End-to-End 3-Instruction `ByteEval` Simulation (`rotl32_seq_byteEval`)**:
decodes and executes the actual VEX-encoded bytes of the 8-lane 32-bit left-rotation idiom
`[vpslldImm t1 x shift, vpsrldImm t2 x (32 - shift), vpor dst t1 t2]` (for ANY `t1 ≠ x`,
`t2 ≠ t1`, `0 < shift < 32`, across ALL 16 `ymm0..ymm15` registers), proving exact 8-lane
32-bit rotation in `dst`, exact RIP advancement, and GPR/flag/memory preservation. -/
theorem rotl32_seq_byteEval (dst t1 t2 x : Ymm) (shift : UInt8)
    (ht1x : t1 ≠ x) (ht2t1 : t2 ≠ t1)
    (hpos : 0 < shift.toNat) (hlt : shift.toNat < 32)
    (textBase : Word) (st : Avx2State) (hrip : st.rip = textBase) :
    let prog : List Avx2Instr :=
      [.vpslldImm t1 x shift, .vpsrldImm t2 x (32 - shift), .vpor dst t1 t2]
    let bytes := encodeSeq prog
    ∃ st',
      st.run bytes textBase 3 = .ok st' ∧
      st'.rip = textBase + UInt64.ofNat bytes.size ∧
      st'.core.memory = st.core.memory ∧
      (∀ g : GPR, st'.core.readReg g = st.core.readReg g) ∧
      st'.flags = st.flags ∧
      ∀ k : Fin 8,
        lane32 (st'.readYmm dst) k =
          (lane32 (st.readYmm x) k <<< shift.toUInt32) |||
          (lane32 (st.readYmm x) k >>> (32 - shift).toUInt32) := by
  intro prog bytes
  let i0 := Avx2Instr.vpslldImm t1 x shift
  let i1 := Avx2Instr.vpsrldImm t2 x (32 - shift)
  let i2 := Avx2Instr.vpor dst t1 t2
  let e0 := encode i0
  let e1 := encode i1
  let e2 := encode i2
  have hbytes : bytes = ⟨(e0 ++ e1 ++ e2).toArray⟩ := by
    simp [bytes, encodeSeq, prog, e0, e1, e2, i0, i1, i2, List.append_assoc]
  have hrip0 : st.rip = textBase + UInt64.ofNat ([] : List UInt8).length := by
    rw [hrip]; exact (UInt64.add_zero textBase).symm
  let st1 := { st.setYmm t1 (vec256Shl32 (st.readYmm x) shift) with
               rip := textBase + UInt64.ofNat e0.length }
  have hs0 : st.step bytes textBase = .ok st1 := by
    have hsplit : bytes = ⟨(([] : List UInt8) ++ encode i0 ++ (e1 ++ e2)).toArray⟩ := by
      rw [hbytes]; simp [e0, List.append_assoc]
    rw [hsplit]
    simpa [st1, e0] using step_encode_at i0 rfl [] (e1 ++ e2) (by decide) textBase st
      (st.setYmm t1 (vec256Shl32 (st.readYmm x) shift)) hrip0 rfl
  have hst1_x : st1.readYmm x = st.readYmm x := by
    simp [st1, Avx2State.readYmm, Avx2State.setYmm, YmmRegisters.read_set_ne _ ht1x.symm]
  have hst1_t1 : st1.readYmm t1 = vec256Shl32 (st.readYmm x) shift := by
    simp [st1, Avx2State.readYmm, Avx2State.setYmm, YmmRegisters.read_set_eq]
  have he0_le : e0.length ≤ 6 := encodeRegReg_length_le .m0F .p66 0x72 6 false t1.code x (some shift)
  have he1_le : e1.length ≤ 6 := encodeRegReg_length_le .m0F .p66 0x72 2 false t2.code x (some (32 - shift))
  have he0_lt : e0.length < 2 ^ 64 := by omega
  let st2 := { st1.setYmm t2 (vec256Shr32 (st.readYmm x) (32 - shift)) with
               rip := textBase + UInt64.ofNat (e0.length + e1.length) }
  have hs1 : st1.step bytes textBase = .ok st2 := by
    have hsplit : bytes = ⟨(e0 ++ encode i1 ++ e2).toArray⟩ := hbytes
    rw [hsplit]
    have hex1 : st1.execInstr i1 = .ok (st1.setYmm t2 (vec256Shr32 (st.readYmm x) (32 - shift))) := by
      simp [Avx2State.execInstr, i1, hst1_x]
    exact step_encode_at i1 rfl e0 e2 he0_lt textBase st1 _ rfl hex1
  have hst2_t1 : st2.readYmm t1 = vec256Shl32 (st.readYmm x) shift := by
    change (st1.ymms.set t2 _).read t1 = _
    rw [YmmRegisters.read_set_ne _ ht2t1.symm]
    exact hst1_t1
  have hst2_t2 : st2.readYmm t2 = vec256Shr32 (st.readYmm x) (32 - shift) := by
    simp [st2, Avx2State.readYmm, Avx2State.setYmm, YmmRegisters.read_set_eq]
  have he01_lt : (e0 ++ e1).length < 2 ^ 64 := by
    simp only [List.length_append]; omega
  let resVec := vec256Or (vec256Shl32 (st.readYmm x) shift) (vec256Shr32 (st.readYmm x) (32 - shift))
  let st3 := { st2.setYmm dst resVec with
               rip := textBase + UInt64.ofNat ((e0 ++ e1).length + e2.length) }
  have hs2 : st2.step bytes textBase = .ok st3 := by
    have hsplit : bytes = ⟨((e0 ++ e1) ++ encode i2 ++ []).toArray⟩ := by
      rw [hbytes]; simp [e2]
    rw [hsplit]
    have hrip2 : st2.rip = textBase + UInt64.ofNat (e0 ++ e1).length := by
      simp [st2, List.length_append]
    have hex2 : st2.execInstr i2 = .ok (st2.setYmm dst resVec) := by
      simp [Avx2State.execInstr, i2, hst2_t1, hst2_t2, resVec]
    exact step_encode_at i2 rfl (e0 ++ e1) [] he01_lt textBase st2 _ hrip2 hex2
  refine ⟨st3, ?_, ?_, rfl, fun _ => rfl, rfl, ?_⟩
  · simp only [Avx2State.run, hs0, hs1, hs2, bind, Except.bind]
  · have hsz : bytes.size = (e0 ++ e1).length + e2.length := by
      rw [hbytes]; simp [ByteArray.size]; omega
    rw [hsz]
  · intro k
    have hdst : st3.readYmm dst = resVec := by
      simp [st3, Avx2State.readYmm, Avx2State.setYmm, YmmRegisters.read_set_eq]
    rw [hdst]
    exact lane32_rotl32_via_shift_or (st.readYmm x) shift hpos hlt k

/-! ## 4. Soundness of Internal 128→256-Bit Pairing Helpers -/

/-- Executing `op.toAvx2 dst src1 src2` computes `op.eval256` on `dst` while preserving memory,
GPRs, and flags. -/
theorem execInstr_pairBinOp (op : PairBinOp) (dst src1 src2 : Ymm) (st : Avx2State) :
    st.execInstr (op.toAvx2 dst src1 src2) =
      .ok (st.setYmm dst (op.eval256 (st.readYmm src1) (st.readYmm src2))) := by
  cases op <;> rfl

/-- Executing `op.toAvx2 dst src imm` computes `op.eval256` on `dst`. -/
theorem execInstr_pairShiftOp (op : PairShiftOp) (dst src : Ymm) (imm : UInt8) (st : Avx2State) :
    st.execInstr (op.toAvx2 dst src imm) =
      .ok (st.setYmm dst (op.eval256 (st.readYmm src) imm)) := by
  cases op <;> rfl

/-- Internal paired binary ops preserve all 32-bit/64-bit/16-bit/8-bit lane independence between
the lower 128-bit and upper 128-bit halves (`vpxor`, `vpand`, `vpor`, `vpaddd`, `vpsubd`, `vpaddq`). -/
theorem pairBinOp_canonical (op : PairBinOp) (dst src1 src2 : Ymm) :
    (op.toAvx2 dst src1 src2).canonical = true := by
  cases op <;> rfl

theorem pairShiftOp_canonical (op : PairShiftOp) (dst src : Ymm) (imm : UInt8) :
    (op.toAvx2 dst src imm).canonical = true := by
  cases op <;> rfl

private theorem getLsbD_ofHalves_lo (a : Vec256) (j : Nat) (hj : j < 128) :
    (ofHalves128 (lo128 a) 0).getLsbD j = a.getLsbD j := by
  simp only [ofHalves128, lo128, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hj, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem getLsbD_ofHalves_hi (a : Vec256) (j : Nat) (hlo : 128 ≤ j) (hhi : j < 256) :
    (ofHalves128 0 (hi128 a)).getLsbD j = a.getLsbD j := by
  have hlt : j - 128 < 128 := by omega
  have hnot : ¬ j < 128 := by omega
  have hadd : 128 + (j - 128) = j := by omega
  simp only [ofHalves128, hi128, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hlt, decide_true, Bool.true_and, hnot, hadd, ↓reduceIte]

private theorem lo128_eq_of_lanes8 {u v : Vec256}
    (h : ∀ k : Fin 32, k.val < 16 → lane8 u k = lane8 v k) : lo128 u = lo128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 8)) (h ⟨i / 8, hk⟩ (show i / 8 < 16 by omega))
  simp only [lane8, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  rw [heq] at hb
  simp [lo128, hi, hb]

private theorem hi128_eq_of_lanes8 {u v : Vec256}
    (h : ∀ k : Fin 32, 16 ≤ k.val → lane8 u k = lane8 v k) : hi128 u = hi128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : 16 + i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 8)) (h ⟨16 + i / 8, hk⟩ (show 16 ≤ 16 + i / 8 by omega))
  simp only [lane8, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 8 * (16 + i / 8) + i % 8 = 128 + i := by omega
  rw [heq] at hb
  simp [hi128, hi, hb]

private theorem lo128_eq_of_lanes16 {u v : Vec256}
    (h : ∀ k : Fin 16, k.val < 8 → lane16 u k = lane16 v k) : lo128 u = lo128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 16 < 16 := by omega
  have hr : i % 16 < 16 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 16)) (h ⟨i / 16, hk⟩ (show i / 16 < 8 by omega))
  simp only [lane16, UInt16.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 16 * (i / 16) + i % 16 = i := Nat.div_add_mod i 16
  rw [heq] at hb
  simp [lo128, hi, hb]

private theorem hi128_eq_of_lanes16 {u v : Vec256}
    (h : ∀ k : Fin 16, 8 ≤ k.val → lane16 u k = lane16 v k) : hi128 u = hi128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : 8 + i / 16 < 16 := by omega
  have hr : i % 16 < 16 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 16)) (h ⟨8 + i / 16, hk⟩ (show 8 ≤ 8 + i / 16 by omega))
  simp only [lane16, UInt16.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 16 * (8 + i / 16) + i % 16 = 128 + i := by omega
  rw [heq] at hb
  simp [hi128, hi, hb]

private theorem lo128_eq_of_lanes32 {u v : Vec256}
    (h : ∀ k : Fin 8, k.val < 4 → lane32 u k = lane32 v k) : lo128 u = lo128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 32 < 8 := by omega
  have hr : i % 32 < 32 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 32)) (h ⟨i / 32, hk⟩ (show i / 32 < 4 by omega))
  simp only [lane32, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 32 * (i / 32) + i % 32 = i := Nat.div_add_mod i 32
  rw [heq] at hb
  simp [lo128, hi, hb]

private theorem hi128_eq_of_lanes32 {u v : Vec256}
    (h : ∀ k : Fin 8, 4 ≤ k.val → lane32 u k = lane32 v k) : hi128 u = hi128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : 4 + i / 32 < 8 := by omega
  have hr : i % 32 < 32 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 32)) (h ⟨4 + i / 32, hk⟩ (show 4 ≤ 4 + i / 32 by omega))
  simp only [lane32, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 32 * (4 + i / 32) + i % 32 = 128 + i := by omega
  rw [heq] at hb
  simp [hi128, hi, hb]

private theorem lo128_eq_of_lanes64 {u v : Vec256}
    (h : ∀ k : Fin 4, k.val < 2 → lane64 u k = lane64 v k) : lo128 u = lo128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 64 < 4 := by omega
  have hr : i % 64 < 64 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 64)) (h ⟨i / 64, hk⟩ (show i / 64 < 2 by omega))
  simp only [lane64, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  rw [heq] at hb
  simp [lo128, hi, hb]

private theorem hi128_eq_of_lanes64 {u v : Vec256}
    (h : ∀ k : Fin 4, 2 ≤ k.val → lane64 u k = lane64 v k) : hi128 u = hi128 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : 2 + i / 64 < 4 := by omega
  have hr : i % 64 < 64 := by omega
  have hb := congrArg (fun x => x.toBitVec.getLsbD (i % 64)) (h ⟨2 + i / 64, hk⟩ (show 2 ≤ 2 + i / 64 by omega))
  simp only [lane64, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and] at hb
  have heq : 64 * (2 + i / 64) + i % 64 = 128 + i := by omega
  rw [heq] at hb
  simp [hi128, hi, hb]

private theorem lane8_ofHalves_lo (a : Vec256) (k : Fin 32) (hk : k.val < 16) :
    lane8 (ofHalves128 (lo128 a) 0) k = lane8 a k := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_lo a (8 * k.val + i) (by omega)

private theorem lane8_ofHalves_hi (a : Vec256) (k : Fin 32) (hk : 16 ≤ k.val) :
    lane8 (ofHalves128 0 (hi128 a)) k = lane8 a k := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane8, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_hi a (8 * k.val + i) (by omega) (by omega)

private theorem lane16_ofHalves_lo (a : Vec256) (k : Fin 16) (hk : k.val < 8) :
    lane16 (ofHalves128 (lo128 a) 0) k = lane16 a k := by
  apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane16, UInt16.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_lo a (16 * k.val + i) (by omega)

private theorem lane16_ofHalves_hi (a : Vec256) (k : Fin 16) (hk : 8 ≤ k.val) :
    lane16 (ofHalves128 0 (hi128 a)) k = lane16 a k := by
  apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane16, UInt16.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_hi a (16 * k.val + i) (by omega) (by omega)

private theorem lane32_ofHalves_lo (a : Vec256) (k : Fin 8) (hk : k.val < 4) :
    lane32 (ofHalves128 (lo128 a) 0) k = lane32 a k := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane32, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_lo a (32 * k.val + i) (by omega)

private theorem lane32_ofHalves_hi (a : Vec256) (k : Fin 8) (hk : 4 ≤ k.val) :
    lane32 (ofHalves128 0 (hi128 a)) k = lane32 a k := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane32, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_hi a (32 * k.val + i) (by omega) (by omega)

private theorem lane64_ofHalves_lo (a : Vec256) (k : Fin 4) (hk : k.val < 2) :
    lane64 (ofHalves128 (lo128 a) 0) k = lane64 a k := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane64, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_lo a (64 * k.val + i) (by omega)

private theorem lane64_ofHalves_hi (a : Vec256) (k : Fin 4) (hk : 2 ≤ k.val) :
    lane64 (ofHalves128 0 (hi128 a)) k = lane64 a k := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane64, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  exact getLsbD_ofHalves_hi a (64 * k.val + i) (by omega) (by omega)

theorem pairBinOp_lo128_eq_of_halves (op : PairBinOp) (a b : Vec256) :
    lo128 (op.eval256 a b) = lo128 (op.eval256 (ofHalves128 (lo128 a) 0) (ofHalves128 (lo128 b) 0)) := by
  cases op with
  | add8 =>
    exact lo128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add8, lane8_ofLanes8]
      rw [lane8_ofHalves_lo a k hk, lane8_ofHalves_lo b k hk]
  | sub8 =>
    exact lo128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256Sub8, lane8_ofLanes8]
      rw [lane8_ofHalves_lo a k hk, lane8_ofHalves_lo b k hk]
  | cmpEq8 =>
    exact lo128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256CmpEq8, lane8_ofLanes8]
      rw [lane8_ofHalves_lo a k hk, lane8_ofHalves_lo b k hk]
  | cmpGtS8 =>
    exact lo128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256CmpGtS8, lane8_ofLanes8]
      rw [lane8_ofHalves_lo a k hk, lane8_ofHalves_lo b k hk]
  | add16 =>
    exact lo128_eq_of_lanes16 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add16, lane16_ofLanes16]
      rw [lane16_ofHalves_lo a k hk, lane16_ofHalves_lo b k hk]
  | mulLo16 =>
    exact lo128_eq_of_lanes16 fun k hk => by
      simp only [PairBinOp.eval256, vec256MulLo16, lane16_ofLanes16]
      rw [lane16_ofHalves_lo a k hk, lane16_ofHalves_lo b k hk]
  | add32 =>
    exact lo128_eq_of_lanes32 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add32, lane32_ofLanes32]
      rw [lane32_ofHalves_lo a k hk, lane32_ofHalves_lo b k hk]
  | sub32 =>
    exact lo128_eq_of_lanes32 fun k hk => by
      simp only [PairBinOp.eval256, vec256Sub32, lane32_ofLanes32]
      rw [lane32_ofHalves_lo a k hk, lane32_ofHalves_lo b k hk]
  | add64 =>
    exact lo128_eq_of_lanes64 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add64, lane64_ofLanes64]
      rw [lane64_ofHalves_lo a k hk, lane64_ofHalves_lo b k hk]
  | xor | and | or =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [PairBinOp.eval256, vec256Xor, vec256And, vec256Or, lo128, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and, Nat.zero_add, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_or]
    have ha := getLsbD_ofHalves_lo a i hi
    have hb := getLsbD_ofHalves_lo b i hi
    simp only [lo128] at ha hb
    rw [ha, hb]

theorem pairBinOp_hi128_eq_of_halves (op : PairBinOp) (a b : Vec256) :
    hi128 (op.eval256 a b) = hi128 (op.eval256 (ofHalves128 0 (hi128 a)) (ofHalves128 0 (hi128 b))) := by
  cases op with
  | add8 =>
    exact hi128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add8, lane8_ofLanes8]
      rw [lane8_ofHalves_hi a k hk, lane8_ofHalves_hi b k hk]
  | sub8 =>
    exact hi128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256Sub8, lane8_ofLanes8]
      rw [lane8_ofHalves_hi a k hk, lane8_ofHalves_hi b k hk]
  | cmpEq8 =>
    exact hi128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256CmpEq8, lane8_ofLanes8]
      rw [lane8_ofHalves_hi a k hk, lane8_ofHalves_hi b k hk]
  | cmpGtS8 =>
    exact hi128_eq_of_lanes8 fun k hk => by
      simp only [PairBinOp.eval256, vec256CmpGtS8, lane8_ofLanes8]
      rw [lane8_ofHalves_hi a k hk, lane8_ofHalves_hi b k hk]
  | add16 =>
    exact hi128_eq_of_lanes16 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add16, lane16_ofLanes16]
      rw [lane16_ofHalves_hi a k hk, lane16_ofHalves_hi b k hk]
  | mulLo16 =>
    exact hi128_eq_of_lanes16 fun k hk => by
      simp only [PairBinOp.eval256, vec256MulLo16, lane16_ofLanes16]
      rw [lane16_ofHalves_hi a k hk, lane16_ofHalves_hi b k hk]
  | add32 =>
    exact hi128_eq_of_lanes32 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add32, lane32_ofLanes32]
      rw [lane32_ofHalves_hi a k hk, lane32_ofHalves_hi b k hk]
  | sub32 =>
    exact hi128_eq_of_lanes32 fun k hk => by
      simp only [PairBinOp.eval256, vec256Sub32, lane32_ofLanes32]
      rw [lane32_ofHalves_hi a k hk, lane32_ofHalves_hi b k hk]
  | add64 =>
    exact hi128_eq_of_lanes64 fun k hk => by
      simp only [PairBinOp.eval256, vec256Add64, lane64_ofLanes64]
      rw [lane64_ofHalves_hi a k hk, lane64_ofHalves_hi b k hk]
  | xor | and | or =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [PairBinOp.eval256, vec256Xor, vec256And, vec256Or, hi128, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    have ha := getLsbD_ofHalves_hi a (128 + i) (by omega) (by omega)
    have hb := getLsbD_ofHalves_hi b (128 + i) (by omega) (by omega)
    simp only [hi128] at ha hb
    rw [ha, hb]

theorem withZeroUpperExit_length (body : List Avx2Instr) :
    (withZeroUpperExit body).length = body.length + 1 := by
  simp [withZeroUpperExit]

end IxCC.X86.Avx2
