import IxCC.X86.Avx2.Avx512.Encode
import IxCC.X86.Avx2.Avx512.Decode

/-!
# Formal Soundness Proofs for 512-bit AVX-512 ISA (`IxCC.X86.Avx2.Avx512.Proof`)

Proves with strictly standard axioms `[propext, Classical.choice, Quot.sound]`:
1. 4-byte EVEX (`0x62`) prefix round-trip (`parseEvex_encodeEvex`).
2. Compressed `disp8*N` / `disp32` ModRM/SIB round-trip (`decodeEvexMemory_tail`).
3. Full instruction & `ByteArray` round-trip (`decode_encode`, `decodeAt_encode_prefix`)
   across all 32 `Avx512Instr` forms, all 32 registers `zmm0..zmm31`, and all canonical `MemAddr`s.
4. Lane-wise algebraic soundness (including single-instruction `vprorq` for `BLAKE2b-512`
   rotations 32, 24, 16, 63), `vpxorq` self-zeroing, `vzeroupper` lower-128 preservation,
   `vmovdqa64` 64-byte alignment faults, GPR/flag framing, determinism, and `step_encode_at`.
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Encode

/-! ## 1. Bitfield & 4-Byte EVEX Prefix Round-Trip -/

private theorem beq_nat_eq_bool {a b : Nat} {flag : Bool}
    (ht : flag = true → a = b) (hf : flag = false → a ≠ b) : (a == b) = flag := by
  cases flag
  · exact beq_false_of_ne (hf rfl)
  · exact beq_iff_eq.mpr (ht rfl)

theorem parseEvex_encodeEvex (e : EvexSpec) (rest : List UInt8)
    (hll : e.ll < 4) (hvvvv : e.vvvv < 16) (haaa : e.aaa < 8) :
    parseEvex (encodeEvex e ++ rest) =
      some ({
        map := e.map.code, pp := e.pp.code, w := e.w, ll := e.ll, z := e.z,
        bcast := e.bcast, r := e.r, rp := e.rp, x := e.x, b := e.b,
        vvvv := e.vvvv, vp := e.vp, aaa := e.aaa
      }, rest) := by
  rcases e with ⟨map, pp, w, ll, z, bcast, r, rp, x, b, vvvv, vp, aaa⟩
  dsimp only at hll hvvvv haaa
  have hmap : map.code = 1 ∨ map.code = 2 ∨ map.code = 3 := by cases map <;> simp [EvexMap.code]
  have hppLt : pp.code < 4 := by cases pp <;> simp [EvexPP.code]
  let p0 : Nat :=
    (if r then 0 else 128) + (if x then 0 else 64) +
    (if b then 0 else 32) + (if rp then 0 else 16) + map.code % 8
  let p1 : Nat :=
    (if w then 128 else 0) + 8 * (15 - vvvv % 16) + 4 + pp.code % 4
  let p2 : Nat :=
    (if z then 128 else 0) + 32 * (ll % 4) +
    (if bcast then 16 else 0) + (if vp then 0 else 8) + aaa % 8
  have hmap_eq : p0 % 256 % 8 = map.code := by
    dsimp only [p0]; cases r <;> cases x <;> cases b <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hbit3 : p0 % 256 / 8 % 2 = 0 := by
    dsimp only [p0]; cases r <;> cases x <;> cases b <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hp1b2 : p1 % 256 / 4 % 2 = 1 := by
    dsimp only [p1]; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hpp_eq : p1 % 256 % 4 = pp.code := by
    dsimp only [p1]; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hw_eq : (p1 % 256 / 128 == 1) = w :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p1]; simp only [↓reduceIte]; omega)
      (fun h => by subst h; dsimp only [p1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hll_eq : p2 % 256 / 32 % 4 = ll := by
    dsimp only [p2]; cases z <;> cases bcast <;> cases vp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hz_eq : (p2 % 256 / 128 == 1) = z :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p2]; cases bcast <;> cases vp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p2]; cases bcast <;> cases vp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hbc_eq : (p2 % 256 / 16 % 2 == 1) = bcast :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p2]; cases z <;> cases vp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p2]; cases z <;> cases vp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hr_eq : (p0 % 256 / 128 == 0) = r :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p0]; cases x <;> cases b <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p0]; cases x <;> cases b <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hrp_eq : (p0 % 256 / 16 % 2 == 0) = rp :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p0]; cases r <;> cases x <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p0]; cases r <;> cases x <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hx_eq : (p0 % 256 / 64 % 2 == 0) = x :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p0]; cases r <;> cases b <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p0]; cases r <;> cases b <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hb_eq : (p0 % 256 / 32 % 2 == 0) = b :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p0]; cases r <;> cases x <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p0]; cases r <;> cases x <;> cases rp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have hv_eq : 15 - p1 % 256 / 8 % 16 = vvvv := by
    dsimp only [p1]; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hvp_eq : (p2 % 256 / 8 % 2 == 0) = vp :=
    beq_nat_eq_bool
      (fun h => by subst h; dsimp only [p2]; cases z <;> cases bcast <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (fun h => by subst h; dsimp only [p2]; cases z <;> cases bcast <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have haaa_eq : p2 % 256 % 8 = aaa := by
    dsimp only [p2]; cases z <;> cases bcast <;> cases vp <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hmapOk : (map.code == 1 || map.code == 2 || map.code == 3) = true := by
    rcases hmap with h | h | h <;> simp [h]
  change parseEvex (0x62 :: UInt8.ofNat p0 :: UInt8.ofNat p1 :: UInt8.ofNat p2 :: rest) = _
  unfold parseEvex
  simp only [bind, StateT.bind, pure, Decode.byte, Option.bind_some,
    show ((0x62 : UInt8) != 0x62) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hp0 : (UInt8.ofNat p0).toNat = p0 % 256 := by simp [UInt8.toNat_ofNat']
  have hp1 : (UInt8.ofNat p1).toNat = p1 % 256 := by simp [UInt8.toNat_ofNat']
  have hp2 : (UInt8.ofNat p2).toNat = p2 % 256 := by simp [UInt8.toNat_ofNat']
  simp only [hp0, hp1, hp2, hmap_eq, hbit3, hp1b2, hmapOk, beq_self_eq_true,
    Bool.true_and, ↓reduceIte, hpp_eq, hw_eq, hll_eq, hz_eq, hbc_eq, hr_eq, hrp_eq,
    hx_eq, hb_eq, hv_eq, hvp_eq, haaa_eq]
  rfl

private theorem parseEvex_encodeEvex_512 (map : EvexMap) (pp : EvexPP)
    (w r rp x b : Bool) (vvvv : Nat) (vp : Bool) (rest : List UInt8) (hv : vvvv < 16) :
    parseEvex (encodeEvex { map, pp, w, r, rp, x, b, vvvv, vp } ++ rest) =
      some ({
        map := map.code, pp := pp.code, w, ll := 2, z := false, bcast := false,
        r, rp, x, b, vvvv, vp, aaa := 0
      }, rest) :=
  parseEvex_encodeEvex { map, pp, w, r, rp, x, b, vvvv, vp } rest (by dsimp; omega) hv (by dsimp; omega)

private theorem parseEvex_encodeEvex_512_0 (map : EvexMap) (pp : EvexPP)
    (w r rp x b : Bool) (rest : List UInt8) :
    parseEvex (encodeEvex { map, pp, w, r, rp, x, b, vvvv := 0, vp := false } ++ rest) =
      some ({
        map := map.code, pp := pp.code, w, ll := 2, z := false, bcast := false,
        r, rp, x, b, vvvv := 0, vp := false, aaa := 0
      }, rest) :=
  parseEvex_encodeEvex_512 map pp w r rp x b 0 false rest (by decide)

/-! ## 2. EVEX Compressed Displacement & Memory Tail Round-Trip -/

private theorem readLE4_le4 (d : Imm32) (rest : List UInt8) :
    Decode.readLE 4 (le 4 d.toUInt64 ++ rest) = some (d.toNat, rest) := by
  have hlt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
  have hval : d.toUInt64.toNat = d.toNat := by simp [UInt32.toNat_toUInt64]
  simp only [le, leNat, Decode.readLE, hval, List.cons_append, List.nil_append,
    bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some, UInt8.toNat_ofNat']
  congr 2; omega

private theorem evexDisp8Val_of_byte {dispScale : Nat} {d : Imm32} {b : UInt8}
    (h : evexDisp8Byte? dispScale d = some b) :
    evexDisp8Val dispScale b = d := by
  unfold evexDisp8Byte? at h
  by_cases hs : dispScale = 0
  · simp [hs] at h
  · have hspos : 0 < dispScale := Nat.pos_of_ne_zero hs
    have hsne : (dispScale == 0) = false := beq_false_of_ne hs
    have hdlt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
    simp only [hsne, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next hpos =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpos
        cases h
        apply UInt32.toNat_inj.mp
        unfold evexDisp8Val
        have hqlt : d.toNat / dispScale < 128 := Nat.div_lt_of_lt_mul (by omega)
        have hqmod : d.toNat / dispScale % 256 = d.toNat / dispScale := Nat.mod_eq_of_lt (by omega)
        have hmul : d.toNat / dispScale * dispScale = d.toNat :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hpos.1)
        simp only [UInt8.toNat_ofNat', hqmod, hqlt, ↓reduceIte, hmul,
          UInt32.toNat_ofNat', Nat.mod_eq_of_lt hdlt]
    · next _hnotpos =>
        split at h
        · next hneg =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hneg
            cases h
            apply UInt32.toNat_inj.mp
            unfold evexDisp8Val
            have hrem_pos : 0 < 2 ^ 32 - d.toNat := by omega
            have hdvd : dispScale ∣ 2 ^ 32 - d.toNat := Nat.dvd_of_mod_eq_zero hneg.1
            have hmul : (2 ^ 32 - d.toNat) / dispScale * dispScale = 2 ^ 32 - d.toNat :=
              Nat.div_mul_cancel hdvd
            have hqpos : 1 ≤ (2 ^ 32 - d.toNat) / dispScale := by
              cases hq : (2 ^ 32 - d.toNat) / dispScale with
              | zero => rw [hq, Nat.zero_mul] at hmul; omega
              | succ _ => omega
            have hqle : (2 ^ 32 - d.toNat) / dispScale ≤ 128 := Nat.div_le_of_le_mul (by omega)
            have hbmod : (256 - (2 ^ 32 - d.toNat) / dispScale) % 256 =
                256 - (2 ^ 32 - d.toNat) / dispScale := Nat.mod_eq_of_lt (by omega)
            have hnotlt128 : ¬ (256 - (2 ^ 32 - d.toNat) / dispScale < 128) := by omega
            have hsub : 256 - (256 - (2 ^ 32 - d.toNat) / dispScale) = (2 ^ 32 - d.toNat) / dispScale := by omega
            have hval : 2 ^ 32 - (2 ^ 32 - d.toNat) = d.toNat := by omega
            dsimp only
            simp only [UInt8.toNat_ofNat', hbmod, hnotlt128, ↓reduceIte, hsub, hmul, hval,
              UInt32.toNat_ofNat', Nat.mod_eq_of_lt hdlt]
        · cases h

private theorem evexDisp_roundTrip (dispScale baseLow : Nat) (d : Imm32) (rest : List UInt8) :
    evexDisplacement dispScale (evexDispMode dispScale baseLow d).1
      ((evexDispMode dispScale baseLow d).2 ++ rest) = some (d, rest) := by
  unfold evexDispMode
  split
  · next hz =>
      have hd0 : d = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hz; exact hz.1
      simp only [evexDisplacement, beq_self_eq_true, ↓reduceIte, hd0, List.nil_append]; rfl
  · split
    · next b hb =>
        simp only [evexDisplacement, show ((1 : Nat) == 0) = false from rfl,
          show ((1 : Nat) == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, bind, StateT.bind, pure, StateT.pure,
          Decode.byte, Option.bind_some, evexDisp8Val_of_byte hb]
    · simp only [evexDisplacement, show ((2 : Nat) == 0) = false from rfl,
        show ((2 : Nat) == 1) = false from rfl, show ((2 : Nat) == 2) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure,
        readLE4_le4, Option.bind_some, UInt32.ofNat_toNat]

theorem modRM_mode_eq (m reg rm : Nat) (hm : m < 4) :
    Decode.modMode (modRM m reg rm) = m := by
  simp only [Decode.modMode, modRM, UInt8.toNat_ofNat']; omega

theorem modRM_reg_eq (m reg rm : Nat) :
    Decode.modReg (modRM m reg rm) = reg % 8 := by
  simp only [Decode.modReg, modRM, UInt8.toNat_ofNat']; omega

theorem modRM_rm_eq (m reg rm : Nat) :
    Decode.modRM (modRM m reg rm) = rm % 8 := by
  simp only [Decode.modRM, modRM, UInt8.toNat_ofNat']; omega

private theorem evexDispMode_fst_lt4 (dispScale baseLow : Nat) (d : Imm32) :
    (evexDispMode dispScale baseLow d).1 < 4 := by
  unfold evexDispMode; split
  · decide
  · cases evexDisp8Byte? dispScale d <;> dsimp only <;> decide

private theorem evexDispMode_fst_ne3 (dispScale baseLow : Nat) (d : Imm32) :
    (evexDispMode dispScale baseLow d).1 ≠ 3 := by
  unfold evexDispMode; split
  · decide
  · cases evexDisp8Byte? dispScale d <;> dsimp only <;> decide

private theorem evexDispMode_fst_ne0_of_5 (dispScale : Nat) (d : Imm32) :
    (evexDispMode dispScale 5 d).1 ≠ 0 := by
  unfold evexDispMode; split
  · next hz => simp at hz
  · cases evexDisp8Byte? dispScale d <;> dsimp only <;> decide

theorem decode_register_gpr (g : GPR) :
    Decode.register (registerExtended (gprCode g)) (registerLow (gprCode g)) = some g := by
  cases g <;> rfl

private theorem decode_index_some (idx : IndexReg) :
    Decode.index (registerExtended (indexRegCode idx)) (registerLow (indexRegCode idx)) = some (some idx) := by
  cases idx <;> rfl

private theorem decode_scale_bits (s : Scale) :
    Decode.scale (scaleBits s) = some s := by
  cases s <;> rfl

private theorem sib_fields (sc idx b : Nat) (hsc : sc < 4) (hidx : idx < 8) (hb : b < 8) :
    Decode.modMode (sib sc idx b) = sc ∧
    Decode.modReg (sib sc idx b) = idx ∧
    Decode.modRM (sib sc idx b) = b := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sib, Decode.modMode, Decode.modReg, Decode.modRM, UInt8.toNat_ofNat'] <;> omega

theorem decodeEvexMemory_tail (dispScale : Nat) (reg : Zmm) (addr : MemAddr)
    (hcan : addr.canonical = true) (rest : List UInt8) :
    ∃ modrm more,
      (evexMemoryTail dispScale reg.loBit addr).bytes = modrm :: more ∧
      Decode.modMode modrm ≠ 3 ∧
      Decode.modReg modrm = reg.loBit ∧
      decodeEvexMemory dispScale
        (evexMemoryTail dispScale reg.loBit addr).rexX
        (evexMemoryTail dispScale reg.loBit addr).rexB
        modrm (more ++ rest) = some (addr, rest) := by
  rcases addr with ⟨base, index, scale, disp⟩
  have hregMod : reg.loBit % 8 = reg.loBit := Nat.mod_eq_of_lt reg.loBit_lt
  have hsLt : scaleBits scale < 4 := by cases scale <;> decide
  cases base with
  | none =>
      refine ⟨modRM 0 reg.loBit 4,
        sib (scaleBits scale) (match index.map indexRegCode with | none => 4 | some c => registerLow c) 5 :: le 4 disp.toUInt64,
        by cases index <;> simp [evexMemoryTail],
        by rw [modRM_mode_eq 0 reg.loBit 4 (by omega)]; omega,
        by rw [modRM_reg_eq, hregMod], ?_⟩
      cases index with
      | none =>
          have hsc1 : scale = .one := by simpa [MemAddr.canonical] using hcan
          subst hsc1
          have hsf := sib_fields 0 4 5 (by omega) (by omega) (by omega)
          simp only [evexMemoryTail, Option.map_none, decodeEvexMemory,
            modRM_mode_eq 0 reg.loBit 4 (by omega), modRM_rm_eq,
            show ((0 : Nat) == 3) = false from rfl, show ((4 : Nat) % 8) = 4 from rfl,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_append,
            bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
            scaleBits, hsf.1, hsf.2.1, hsf.2.2, Decode.lift, Decode.index, Decode.scale,
            Bool.not_false, Bool.and_true,
            show (Scale.one != Scale.one) = false from rfl, Bool.and_false, readLE4_le4, UInt32.ofNat_toNat]
      | some idx =>
          have hiLt : registerLow (indexRegCode idx) < 8 := Nat.mod_lt _ (by omega)
          have hsf := sib_fields (scaleBits scale) (registerLow (indexRegCode idx)) 5 hsLt hiLt (by omega)
          simp only [evexMemoryTail, Option.map_some, decodeEvexMemory,
            modRM_mode_eq 0 reg.loBit 4 (by omega), modRM_rm_eq,
            show ((0 : Nat) == 3) = false from rfl, show ((4 : Nat) % 8) = 4 from rfl,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_append,
            bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
            hsf.1, hsf.2.1, hsf.2.2, decode_index_some, decode_scale_bits, Decode.lift,
            Option.isNone_some, Bool.false_and, Bool.false_eq_true, Bool.and_true,
            readLE4_le4, UInt32.ofNat_toNat]
  | some g =>
      have hblLt : registerLow (gprCode g) < 8 := Nat.mod_lt _ (by omega)
      have hmodeLt := evexDispMode_fst_lt4 dispScale (registerLow (gprCode g)) disp
      have hmodeNe3 := evexDispMode_fst_ne3 dispScale (registerLow (gprCode g)) disp
      have hne3b : ((evexDispMode dispScale (registerLow (gprCode g)) disp).1 == 3) = false :=
        beq_false_of_ne hmodeNe3
      have hdispRT := evexDisp_roundTrip dispScale (registerLow (gprCode g)) disp rest
      have hcond05 : ((evexDispMode dispScale (registerLow (gprCode g)) disp).1 == 0 &&
          registerLow (gprCode g) == 5) = false := by
        by_cases h5 : registerLow (gprCode g) = 5
        · rw [h5]; simp [beq_false_of_ne (evexDispMode_fst_ne0_of_5 dispScale disp)]
        · simp [beq_false_of_ne h5]
      by_cases hsib : index.isSome || registerLow (gprCode g) == 4
      · refine ⟨modRM (evexDispMode dispScale (registerLow (gprCode g)) disp).1 reg.loBit 4,
          sib (scaleBits scale) (match index.map indexRegCode with | none => 4 | some c => registerLow c)
            (registerLow (gprCode g)) :: (evexDispMode dispScale (registerLow (gprCode g)) disp).2,
          by simp [evexMemoryTail, hsib]; rfl,
          by rw [modRM_mode_eq _ _ _ hmodeLt]; exact hmodeNe3,
          by rw [modRM_reg_eq, hregMod], ?_⟩
        cases index with
        | none =>
            have hsc1 : scale = .one := by simpa [MemAddr.canonical] using hcan
            subst hsc1
            have hbl4 : registerLow (gprCode g) = 4 := by simpa using hsib
            have hsf := sib_fields 0 4 4 (by omega) (by omega) (by omega)
            have hdecBase : Decode.register (registerExtended (gprCode g)) 4 = some g := by
              rw [← hbl4]; exact decode_register_gpr g
            simp only [evexMemoryTail, Option.isSome_none, Bool.false_or, hbl4, beq_self_eq_true,
              ↓reduceIte, Option.map_none, decodeEvexMemory,
              modRM_mode_eq (evexDispMode dispScale 4 disp).1 reg.loBit 4 (evexDispMode_fst_lt4 dispScale 4 disp),
              modRM_rm_eq, show ((4 : Nat) % 8) = 4 from rfl,
              (by rwa [← hbl4] : ((evexDispMode dispScale 4 disp).1 == 3) = false), Bool.false_eq_true, List.cons_append,
              bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
              scaleBits, hsf.1, hsf.2.1, hsf.2.2, Decode.lift, Decode.index, Decode.scale,
              Bool.not_false, Bool.and_true, show (Scale.one != Scale.one) = false from rfl,
              show ((4 : Nat) == 5) = false from rfl, Bool.and_false, hdecBase]
            dsimp only [Option.bind]; rw [show evexDisplacement dispScale (evexDispMode dispScale 4 disp).1 ((evexDispMode dispScale 4 disp).2 ++ rest) = some (disp, rest) by simpa [hbl4] using hdispRT]
        | some idx =>
            have hiLt : registerLow (indexRegCode idx) < 8 := Nat.mod_lt _ (by omega)
            have hsf := sib_fields (scaleBits scale) (registerLow (indexRegCode idx))
              (registerLow (gprCode g)) hsLt hiLt hblLt
            simp only [evexMemoryTail, Option.isSome_some, Bool.true_or, ↓reduceIte,
              Option.map_some, decodeEvexMemory, modRM_mode_eq _ _ _ hmodeLt,
              modRM_rm_eq, show ((4 : Nat) % 8) = 4 from rfl,
              hne3b, beq_self_eq_true, Bool.false_eq_true, List.cons_append,
              bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
              hsf.1, hsf.2.1, hsf.2.2, decode_index_some, decode_scale_bits, Decode.lift,
              Option.isNone_some, Bool.false_and, hcond05, decode_register_gpr]
            dsimp only [Option.bind]; rw [hdispRT]
      · have hidxNone : index = none := by
          cases index with | none => rfl | some _ => simp at hsib
        have hblNe4 : registerLow (gprCode g) ≠ 4 := by intro h4; simp [h4] at hsib
        have hsc1 : scale = .one := by subst hidxNone; simpa [MemAddr.canonical] using hcan
        subst hidxNone; subst hsc1
        have hne4b : (registerLow (gprCode g) == 4) = false := beq_false_of_ne hblNe4
        refine ⟨modRM (evexDispMode dispScale (registerLow (gprCode g)) disp).1 reg.loBit (registerLow (gprCode g)),
          (evexDispMode dispScale (registerLow (gprCode g)) disp).2,
          by simp [evexMemoryTail, hblNe4],
          by rw [modRM_mode_eq _ _ _ hmodeLt]; exact hmodeNe3,
          by rw [modRM_reg_eq, hregMod], ?_⟩
        simp only [evexMemoryTail, Option.isSome_none, Bool.false_or, hne4b,
          Bool.false_eq_true, ↓reduceIte, decodeEvexMemory,
          modRM_mode_eq _ _ _ hmodeLt, modRM_rm_eq, Nat.mod_eq_of_lt hblLt, hne3b, hcond05,
          bind, StateT.bind, pure, StateT.pure, Decode.lift, decode_register_gpr]
        dsimp only [Option.bind]; rw [hdispRT]

/-! ## 3. Full Instruction & `ByteArray` Encode/Decode Round-Trip -/

theorem zmm_loBit_mod (r : Zmm) : r.loBit % 8 = r.loBit := Nat.mod_eq_of_lt r.loBit_lt

private theorem decode_encode_mem_helper (dispScale : Nat) (map : EvexMap) (pp : EvexPP)
    (w : Bool) (op : UInt8) (reg : Zmm) (addr : MemAddr) (hcan : addr.canonical = true)
    (rest : List UInt8) :
    ∃ modrm more,
      encodeMem dispScale map pp w op reg addr ++ rest =
        encodeEvex { map, pp, w, r := reg.hiBit, rp := reg.extBit,
                     x := (evexMemoryTail dispScale reg.loBit addr).rexX,
                     b := (evexMemoryTail dispScale reg.loBit addr).rexB,
                     vvvv := 0, vp := false } ++
        (op :: modrm :: (more ++ rest)) ∧
      Decode.modMode modrm ≠ 3 ∧
      Decode.modReg modrm = reg.loBit ∧
      decodeEvexMemory dispScale
        (evexMemoryTail dispScale reg.loBit addr).rexX
        (evexMemoryTail dispScale reg.loBit addr).rexB
        modrm (more ++ rest) = some (addr, rest) := by
  obtain ⟨modrm, more, hbytes, hmode, hreg, hmem⟩ :=
    decodeEvexMemory_tail dispScale reg addr hcan rest
  refine ⟨modrm, more, ?_, hmode, hreg, hmem⟩
  simp only [encodeMem, hbytes, List.append_assoc, List.cons_append, List.nil_append]

private theorem evex_head_not_vzeroupper (e : EvexSpec) (tail : List UInt8) :
    decode (encodeEvex e ++ tail) =
      ((do
        let d ← parseEvex
        let op ← Decode.byte
        if d.z || d.ll != 2 || d.bcast || d.aaa != 0 then Decode.fail
        let modrm ← Decode.byte
        let mode := Decode.modMode modrm
        let regLow := Decode.modReg modrm
        let rmLow := Decode.modRM modrm
        if mode == 3 then
          let rm ← Decode.lift (Zmm.ofBits d.x d.b rmLow)
          match d.map, d.pp, d.w, op.toNat with
          | 1, 2, true, 0x6F =>
              if !d.vp && d.vvvv == 0 then
                let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
                pure (.vmovdqu64RR dst rm)
              else Decode.fail
          | 1, 1, true, 0x6F =>
              if !d.vp && d.vvvv == 0 then
                let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
                pure (.vmovdqa64RR dst rm)
              else Decode.fail
          | 1, 1, true, 0xD4 =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpaddq dst s1 rm)
          | 1, 1, true, 0xFB =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpsubq dst s1 rm)
          | 1, 1, false, 0xFE =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpaddd dst s1 rm)
          | 1, 1, false, 0xFA =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpsubd dst s1 rm)
          | 1, 1, false, 0xFC =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpaddb dst s1 rm)
          | 1, 1, false, 0xF8 =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpsubb dst s1 rm)
          | 1, 1, true, 0xEF =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpxorq dst s1 rm)
          | 1, 1, true, 0xDB =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpandq dst s1 rm)
          | 1, 1, true, 0xEB =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vporq dst s1 rm)
          | 1, 1, true, 0x73 =>
              if !d.rp && !d.r then
                let dst ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
                let imm ← Decode.byte
                match regLow with
                | 6 => pure (.vpsllqImm dst rm imm)
                | 2 => pure (.vpsrlqImm dst rm imm)
                | _ => Decode.fail
              else Decode.fail
          | 1, 1, true, 0x72 =>
              if !d.rp && !d.r && regLow == 0 then
                let dst ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
                let imm ← Decode.byte
                pure (.vprorqImm dst rm imm)
              else Decode.fail
          | 1, 1, false, 0x72 =>
              if !d.rp && !d.r then
                let dst ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
                let imm ← Decode.byte
                match regLow with
                | 6 => pure (.vpslldImm dst rm imm)
                | 2 => pure (.vpsrldImm dst rm imm)
                | _ => Decode.fail
              else Decode.fail
          | 2, 1, false, 0x00 =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpshufb dst s1 rm)
          | 2, 1, true, 0x59 =>
              if !d.vp && d.vvvv == 0 then
                let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
                pure (.vpbroadcastqRR dst rm)
              else Decode.fail
          | 2, 1, false, 0x58 =>
              if !d.vp && d.vvvv == 0 then
                let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
                pure (.vpbroadcastdRR dst rm)
              else Decode.fail
          | 2, 1, false, 0x78 =>
              if !d.vp && d.vvvv == 0 then
                let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
                pure (.vpbroadcastbRR dst rm)
              else Decode.fail
          | 2, 1, false, 0xDC =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vaesenc dst s1 rm)
          | 3, 1, false, 0x44 =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              let imm ← Decode.byte
              pure (.vpclmulqdq dst s1 rm imm)
          | 2, 1, true, 0x40 =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let s1 ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpmullq dst s1 rm)
          | 2, 1, false, 0x8D =>
              let dst ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
              let idx ← Decode.lift (Zmm.ofVvvv d.vp d.vvvv)
              pure (.vpermb dst idx rm)
          | _, _, _, _ => Decode.fail
        else
          if d.vp || d.vvvv != 0 then Decode.fail
          let reg ← Decode.lift (Zmm.ofBits d.rp d.r regLow)
          match d.map, d.pp, d.w, op.toNat with
          | 1, 2, true, 0x6F =>
              let addr ← decodeEvexMemory 64 d.x d.b modrm
              pure (.vmovdqu64Load reg addr)
          | 1, 2, true, 0x7F =>
              let addr ← decodeEvexMemory 64 d.x d.b modrm
              pure (.vmovdqu64Store addr reg)
          | 1, 1, true, 0x6F =>
              let addr ← decodeEvexMemory 64 d.x d.b modrm
              pure (.vmovdqa64Load reg addr)
          | 1, 1, true, 0x7F =>
              let addr ← decodeEvexMemory 64 d.x d.b modrm
              pure (.vmovdqa64Store addr reg)
          | 2, 1, true, 0x59 =>
              let addr ← decodeEvexMemory 8 d.x d.b modrm
              pure (.vpbroadcastqMem reg addr)
          | 2, 1, false, 0x58 =>
              let addr ← decodeEvexMemory 4 d.x d.b modrm
              pure (.vpbroadcastdMem reg addr)
          | 2, 1, false, 0x78 =>
              let addr ← decodeEvexMemory 1 d.x d.b modrm
              pure (.vpbroadcastbMem reg addr)
          | _, _, _, _ => Decode.fail) : Decode.Parser Avx512Instr) (encodeEvex e ++ tail) := by
  unfold decode encodeEvex; rfl

private theorem decode_encode_unary_ok (map : EvexMap) (pp : EvexPP) (w : Bool) (op : UInt8)
    (dst src : Zmm) (rest : List UInt8) (ins : Avx512Instr)
    (h : (match map.code, pp.code, w, op.toNat with
          | 1, 2, true, 0x6F => some (Avx512Instr.vmovdqu64RR dst src)
          | 1, 1, true, 0x6F => some (Avx512Instr.vmovdqa64RR dst src)
          | 2, 1, true, 0x59 => some (Avx512Instr.vpbroadcastqRR dst src)
          | 2, 1, false, 0x58 => some (Avx512Instr.vpbroadcastdRR dst src)
          | 2, 1, false, 0x78 => some (Avx512Instr.vpbroadcastbRR dst src)
          | _, _, _, _ => none) = some ins) :
    decode (encodeUnaryRR map pp w op dst src ++ rest) = some (ins, rest) := by
  unfold encodeUnaryRR
  rw [List.append_assoc, evex_head_not_vzeroupper]
  change (parseEvex _).bind _ = _
  rw [parseEvex_encodeEvex_512_0]
  simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
    Decode.byte, Bool.false_eq_true, ↓reduceIte,
    show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
    modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
    Decode.lift, Zmm.ofBits_ext_hi_lo, Bool.not_false, Bool.and_true, StateT.pure]
  split at h
  all_goals (try cases h)
  all_goals (try simp only [*, StateT.bind, StateT.pure]; rfl)

private theorem decode_encode_rr_ok (map : EvexMap) (pp : EvexPP) (w : Bool) (op : UInt8)
    (dst s1 s2 : Zmm) (rest : List UInt8) (ins : Avx512Instr)
    (h : (match map.code, pp.code, w, op.toNat with
          | 1, 1, true, 0xD4 => some (Avx512Instr.vpaddq dst s1 s2)
          | 1, 1, true, 0xFB => some (Avx512Instr.vpsubq dst s1 s2)
          | 1, 1, false, 0xFE => some (Avx512Instr.vpaddd dst s1 s2)
          | 1, 1, false, 0xFA => some (Avx512Instr.vpsubd dst s1 s2)
          | 1, 1, false, 0xFC => some (Avx512Instr.vpaddb dst s1 s2)
          | 1, 1, false, 0xF8 => some (Avx512Instr.vpsubb dst s1 s2)
          | 1, 1, true, 0xEF => some (Avx512Instr.vpxorq dst s1 s2)
          | 1, 1, true, 0xDB => some (Avx512Instr.vpandq dst s1 s2)
          | 1, 1, true, 0xEB => some (Avx512Instr.vporq dst s1 s2)
          | 2, 1, false, 0x00 => some (Avx512Instr.vpshufb dst s1 s2)
          | 2, 1, false, 0xDC => some (Avx512Instr.vaesenc dst s1 s2)
          | 2, 1, true,  0x40 => some (Avx512Instr.vpmullq dst s1 s2)
          | 2, 1, false, 0x8D => some (Avx512Instr.vpermb dst s1 s2)
          | _, _, _, _ => none) = some ins) :
    decode (encodeRegReg map pp w op dst s1 s2 ++ rest) = some (ins, rest) := by
  unfold encodeRegReg
  rw [List.append_assoc, evex_head_not_vzeroupper]
  change (parseEvex _).bind _ = _
  rw [parseEvex_encodeEvex_512 map pp w dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
  simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
    Decode.byte, Bool.false_eq_true, ↓reduceIte,
    show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
    modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
    Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, StateT.pure]
  split at h
  all_goals (try cases h)
  all_goals (try simp only [*, StateT.bind, StateT.pure]; rfl)

private theorem decode_encode_rri_ok (map : EvexMap) (pp : EvexPP) (w : Bool) (op : UInt8)
    (dst s1 s2 : Zmm) (imm : UInt8) (rest : List UInt8) (ins : Avx512Instr)
    (h : (match map.code, pp.code, w, op.toNat with
          | 3, 1, false, 0x44 => some (Avx512Instr.vpclmulqdq dst s1 s2 imm)
          | _, _, _, _ => none) = some ins) :
    decode (encodeRegRegImm map pp w op dst s1 s2 imm ++ rest) = some (ins, rest) := by
  unfold encodeRegRegImm encodeRegReg
  rw [List.append_assoc, List.append_assoc, evex_head_not_vzeroupper]
  change (parseEvex _).bind _ = _
  rw [parseEvex_encodeEvex_512 map pp w dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
  simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
    Decode.byte, Bool.false_eq_true, ↓reduceIte,
    show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
    modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
    Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, StateT.pure]
  split at h
  all_goals (try cases h)
  all_goals (try simp only [*, StateT.bind, StateT.pure]; rfl)

private theorem decode_encode_shift_ok (map : EvexMap) (pp : EvexPP) (w : Bool) (op : UInt8)
    (ext : Nat) (dst src : Zmm) (imm : UInt8) (rest : List UInt8) (ins : Avx512Instr)
    (h : (match map.code, pp.code, w, op.toNat, ext % 8 with
          | 1, 1, true, 0x73, 6 => some (Avx512Instr.vpsllqImm dst src imm)
          | 1, 1, true, 0x73, 2 => some (Avx512Instr.vpsrlqImm dst src imm)
          | 1, 1, true, 0x72, 0 => some (Avx512Instr.vprorqImm dst src imm)
          | 1, 1, false, 0x72, 6 => some (Avx512Instr.vpslldImm dst src imm)
          | 1, 1, false, 0x72, 2 => some (Avx512Instr.vpsrldImm dst src imm)
          | _, _, _, _, _ => none) = some ins) :
    decode (encodeShiftImm map pp w op ext dst src imm ++ rest) = some (ins, rest) := by
  unfold encodeShiftImm
  rw [List.append_assoc, evex_head_not_vzeroupper]
  change (parseEvex _).bind _ = _
  rw [parseEvex_encodeEvex_512 map pp w false false src.extBit src.hiBit dst.vvvv4 dst.extBit _ dst.vvvv4_lt]
  simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
    Decode.byte, Bool.false_eq_true, ↓reduceIte,
    show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
    modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
    Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, Bool.not_false, Bool.and_true, StateT.pure]
  split at h
  all_goals (try cases h)
  all_goals (try simp only [*, StateT.bind, StateT.pure]; rfl)

private theorem decode_encode_mem_ok (dispScale : Nat) (map : EvexMap) (pp : EvexPP)
    (w : Bool) (op : UInt8) (reg : Zmm) (addr : MemAddr) (hcan : addr.canonical = true)
    (rest : List UInt8) (ins : Avx512Instr)
    (h : (match dispScale, map.code, pp.code, w, op.toNat with
          | 64, 1, 2, true, 0x6F => some (Avx512Instr.vmovdqu64Load reg addr)
          | 64, 1, 2, true, 0x7F => some (Avx512Instr.vmovdqu64Store addr reg)
          | 64, 1, 1, true, 0x6F => some (Avx512Instr.vmovdqa64Load reg addr)
          | 64, 1, 1, true, 0x7F => some (Avx512Instr.vmovdqa64Store addr reg)
          | 8,  2, 1, true, 0x59 => some (Avx512Instr.vpbroadcastqMem reg addr)
          | 4,  2, 1, false, 0x58 => some (Avx512Instr.vpbroadcastdMem reg addr)
          | 1,  2, 1, false, 0x78 => some (Avx512Instr.vpbroadcastbMem reg addr)
          | _, _, _, _, _ => none) = some ins) :
    decode (encodeMem dispScale map pp w op reg addr ++ rest) = some (ins, rest) := by
  obtain ⟨modrm, more, heq, hmode, hreg, hmem⟩ :=
    decode_encode_mem_helper dispScale map pp w op reg addr hcan rest
  rw [heq, evex_head_not_vzeroupper]
  change (parseEvex _).bind _ = _
  rw [parseEvex_encodeEvex_512_0]
  simp only [Option.bind_some, bind, StateT.bind, pure, Decode.byte,
    Bool.false_eq_true, ↓reduceIte, show ((2 : Nat) != 2) = false from rfl,
    show ((0 : Nat) != 0) = false from rfl, Bool.or_false, beq_false_of_ne hmode,
    hreg, Decode.lift, Zmm.ofBits_ext_hi_lo, StateT.pure]
  split at h
  all_goals (try cases h)
  all_goals (simp only [*, StateT.bind, StateT.pure]; rfl)

/-- **Full EVEX Encode/Decode Round-Trip Theorem**: for every canonical `Avx512Instr`
(all 32 forms, all 32 registers `zmm0..zmm31`, arbitrary canonical `MemAddr`) and any
trailing byte list `rest`, `decode (encode i ++ rest) = some (i, rest)`. -/
theorem decode_encode (i : Avx512Instr) (hcan : i.canonical = true) (rest : List UInt8) :
    decode (encode i ++ rest) = some (i, rest) := by
  cases i with
  | vzeroupper => rfl
  | vmovdqu64RR dst src     => exact decode_encode_unary_ok .m0F   .pF3 true  0x6F dst src rest _ rfl
  | vmovdqa64RR dst src     => exact decode_encode_unary_ok .m0F   .p66 true  0x6F dst src rest _ rfl
  | vpbroadcastqRR dst src  => exact decode_encode_unary_ok .m0F38 .p66 true  0x59 dst src rest _ rfl
  | vpbroadcastdRR dst src  => exact decode_encode_unary_ok .m0F38 .p66 false 0x58 dst src rest _ rfl
  | vpbroadcastbRR dst src  => exact decode_encode_unary_ok .m0F38 .p66 false 0x78 dst src rest _ rfl
  | vpaddq dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 true  0xD4 dst s1 s2 rest _ rfl
  | vpsubq dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 true  0xFB dst s1 s2 rest _ rfl
  | vpaddd dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 false 0xFE dst s1 s2 rest _ rfl
  | vpsubd dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 false 0xFA dst s1 s2 rest _ rfl
  | vpaddb dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 false 0xFC dst s1 s2 rest _ rfl
  | vpsubb dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 false 0xF8 dst s1 s2 rest _ rfl
  | vpxorq dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 true  0xEF dst s1 s2 rest _ rfl
  | vpandq dst s1 s2        => exact decode_encode_rr_ok .m0F   .p66 true  0xDB dst s1 s2 rest _ rfl
  | vporq dst s1 s2         => exact decode_encode_rr_ok .m0F   .p66 true  0xEB dst s1 s2 rest _ rfl
  | vpshufb dst s1 s2       => exact decode_encode_rr_ok .m0F38 .p66 false 0x00 dst s1 s2 rest _ rfl
  | vpsllqImm dst src imm   => exact decode_encode_shift_ok .m0F .p66 true  0x73 6 dst src imm rest _ rfl
  | vpsrlqImm dst src imm   => exact decode_encode_shift_ok .m0F .p66 true  0x73 2 dst src imm rest _ rfl
  | vprorqImm dst src imm   => exact decode_encode_shift_ok .m0F .p66 true  0x72 0 dst src imm rest _ rfl
  | vpslldImm dst src imm   => exact decode_encode_shift_ok .m0F .p66 false 0x72 6 dst src imm rest _ rfl
  | vpsrldImm dst src imm   => exact decode_encode_shift_ok .m0F .p66 false 0x72 2 dst src imm rest _ rfl
  | vmovdqu64Load reg addr  => exact decode_encode_mem_ok 64 .m0F   .pF3 true  0x6F reg addr hcan rest _ rfl
  | vmovdqu64Store addr reg => exact decode_encode_mem_ok 64 .m0F   .pF3 true  0x7F reg addr hcan rest _ rfl
  | vmovdqa64Load reg addr  => exact decode_encode_mem_ok 64 .m0F   .p66 true  0x6F reg addr hcan rest _ rfl
  | vmovdqa64Store addr reg => exact decode_encode_mem_ok 64 .m0F   .p66 true  0x7F reg addr hcan rest _ rfl
  | vpbroadcastqMem reg a   => exact decode_encode_mem_ok 8  .m0F38 .p66 true  0x59 reg a hcan rest _ rfl
  | vpbroadcastdMem reg a   => exact decode_encode_mem_ok 4  .m0F38 .p66 false 0x58 reg a hcan rest _ rfl
  | vpbroadcastbMem reg a   => exact decode_encode_mem_ok 1  .m0F38 .p66 false 0x78 reg a hcan rest _ rfl
  | vaesenc dst s1 s2       => exact decode_encode_rr_ok  .m0F38 .p66 false 0xDC dst s1 s2 rest _ rfl
  | vpclmulqdq dst s1 s2 im => exact decode_encode_rri_ok .m0F3A .p66 false 0x44 dst s1 s2 im rest _ rfl
  | vpmullq dst s1 s2       => exact decode_encode_rr_ok  .m0F38 .p66 true  0x40 dst s1 s2 rest _ rfl
  | vpermb dst idx src      => exact decode_encode_rr_ok  .m0F38 .p66 false 0x8D dst idx src rest _ rfl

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

private theorem byteArray_extract_toList (pre suf : List UInt8) :
    ((⟨(pre ++ suf).toArray⟩ : ByteArray).extract pre.length (pre ++ suf).length).toList = suf := by
  rw [byteArray_toList_eq_data]
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  have hdata :
      ((⟨(pre ++ suf).toArray⟩ : ByteArray).extract pre.length (pre ++ suf).length).data =
        suf.toArray := by
    simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
      Array.extract_empty, Array.empty_append, Array.append_empty]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_extract, List.getElem_toArray]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
  rw [hdata]

theorem decodeAt_encode_prefix (i : Avx512Instr) (hcan : i.canonical = true)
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
  simp only [hle, ↓reduceIte, hex, decode_encode i hcan suf, bind, Option.bind_some,
    pure, List.length_append, Nat.add_sub_cancel]

/-! ## 4. Lane-Wise Algebraic Soundness Theorems -/

theorem lane64_vpaddq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512Add64 a b) k = lane64_512 a k + lane64_512 b k :=
  lane64_512_ofLanes64_512 (fun i => lane64_512 a i + lane64_512 b i) k

theorem lane64_vpsubq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512Sub64 a b) k = lane64_512 a k - lane64_512 b k :=
  lane64_512_ofLanes64_512 (fun i => lane64_512 a i - lane64_512 b i) k

theorem lane32_vpaddd (a b : Vec512) (k : Fin 16) :
    lane32_512 (vec512Add32 a b) k = lane32_512 a k + lane32_512 b k :=
  lane32_512_ofLanes32_512 (fun i => lane32_512 a i + lane32_512 b i) k

theorem lane32_vpsubd (a b : Vec512) (k : Fin 16) :
    lane32_512 (vec512Sub32 a b) k = lane32_512 a k - lane32_512 b k :=
  lane32_512_ofLanes32_512 (fun i => lane32_512 a i - lane32_512 b i) k

theorem lane8_vpaddb (a b : Vec512) (k : Fin 64) :
    lane8_512 (vec512Add8 a b) k = lane8_512 a k + lane8_512 b k :=
  lane8_512_ofLanes8_512 (fun i => lane8_512 a i + lane8_512 b i) k

theorem lane8_vpsubb (a b : Vec512) (k : Fin 64) :
    lane8_512 (vec512Sub8 a b) k = lane8_512 a k - lane8_512 b k :=
  lane8_512_ofLanes8_512 (fun i => lane8_512 a i - lane8_512 b i) k

theorem lane64_vpxorq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512Xor a b) k = lane64_512 a k ^^^ lane64_512 b k := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [lane64_512, vec512Xor, hi]

@[simp] theorem vpxorq_self_zero (a : Vec512) : vec512Xor a a = 0 := by
  unfold vec512Xor; exact BitVec.xor_self

theorem lane64_vpandq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512And a b) k = lane64_512 a k &&& lane64_512 b k := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [lane64_512, vec512And, hi]

theorem lane64_vporq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512Or a b) k = lane64_512 a k ||| lane64_512 b k := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp [lane64_512, vec512Or, hi]

theorem lane64_vpsllq (a : Vec512) (imm : UInt8) (k : Fin 8) :
    lane64_512 (vec512Shl64 a imm) k = shl64Lane (lane64_512 a k) imm :=
  lane64_512_ofLanes64_512 (fun i => shl64Lane (lane64_512 a i) imm) k

theorem lane64_vpsrlq (a : Vec512) (imm : UInt8) (k : Fin 8) :
    lane64_512 (vec512Shr64 a imm) k = shr64Lane (lane64_512 a k) imm :=
  lane64_512_ofLanes64_512 (fun i => shr64Lane (lane64_512 a i) imm) k

theorem lane64_vprorq (a : Vec512) (imm : UInt8) (k : Fin 8) :
    lane64_512 (vec512Ror64 a imm) k = ror64Lane (lane64_512 a k) imm :=
  lane64_512_ofLanes64_512 (fun i => ror64Lane (lane64_512 a i) imm) k

/-- Single-instruction AVX-512 `vprorq` computes the exact `BLAKE2b-512` 64-bit lane rotation
for any `0 < r < 64` (e.g., `32, 24, 16, 63`). -/
theorem lane64_vprorq_exact (a : Vec512) (r : Nat) (hpos : 0 < r) (hlt : r < 64) (k : Fin 8) :
    lane64_512 (vec512Ror64 a (UInt8.ofNat r)) k =
      (lane64_512 a k >>> UInt64.ofNat r) ||| (lane64_512 a k <<< UInt64.ofNat (64 - r)) := by
  rw [lane64_vprorq]; unfold ror64Lane
  have hr1 : (UInt8.ofNat r).toNat = r := by simp [UInt8.toNat_ofNat']; omega
  have hr2 : r % 64 = r := Nat.mod_eq_of_lt hlt
  have hne : r ≠ 0 := by omega
  simp [hr1, hr2, hne]

theorem lane32_vpslld (a : Vec512) (imm : UInt8) (k : Fin 16) :
    lane32_512 (vec512Shl32 a imm) k = shl32Lane (lane32_512 a k) imm :=
  lane32_512_ofLanes32_512 (fun i => shl32Lane (lane32_512 a i) imm) k

theorem lane32_vpsrld (a : Vec512) (imm : UInt8) (k : Fin 16) :
    lane32_512 (vec512Shr32 a imm) k = shr32Lane (lane32_512 a k) imm :=
  lane32_512_ofLanes32_512 (fun i => shr32Lane (lane32_512 a i) imm) k

theorem lane8_vpshufb (a ctrl : Vec512) (k : Fin 64) :
    lane8_512 (vec512ShufB a ctrl) k =
      if (lane8_512 ctrl k).toNat ≥ 128 then 0
      else lane8_512 a ⟨(k.val / 16) * 16 + (lane8_512 ctrl k).toNat % 16, by
        have h1 : (lane8_512 ctrl k).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        have h2 : k.val < 64 := k.isLt
        omega⟩ :=
  lane8_512_ofLanes8_512 _ k

theorem lane64_vpbroadcastq (a : Vec512) (k : Fin 8) :
    lane64_512 (vec512Broadcast64 a) k = lane64_512 a 0 :=
  lane64_512_ofLanes64_512 (fun _ => lane64_512 a 0) k

theorem lane32_vpbroadcastd (a : Vec512) (k : Fin 16) :
    lane32_512 (vec512Broadcast32 a) k = lane32_512 a 0 :=
  lane32_512_ofLanes32_512 (fun _ => lane32_512 a 0) k

theorem lane8_vpbroadcastb (a : Vec512) (k : Fin 64) :
    lane8_512 (vec512Broadcast8 a) k = lane8_512 a 0 :=
  lane8_512_ofLanes8_512 (fun _ => lane8_512 a 0) k

theorem lane128_vaesenc (state rk : Vec512) (k : Fin 4) :
    lane128_512 (vec512AesEnc state rk) k =
      Table.aesEnc (lane128_512 state k) (lane128_512 rk k) :=
  lane128_512_ofLanes128_512
    (fun i => Table.aesEnc (lane128_512 state i) (lane128_512 rk i)) k

theorem lane128_vpclmulqdq (a b : Vec512) (imm : UInt8) (k : Fin 4) :
    lane128_512 (vec512Pclmulqdq a b imm) k =
      Table.pclmulqdqOp (lane128_512 a k) (lane128_512 b k) imm.toUInt64 :=
  lane128_512_ofLanes128_512
    (fun i => Table.pclmulqdqOp (lane128_512 a i) (lane128_512 b i) imm.toUInt64) k

theorem lane64_vpmullq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512Mul64 a b) k = lane64_512 a k * lane64_512 b k :=
  lane64_512_ofLanes64_512 (fun i => lane64_512 a i * lane64_512 b i) k

theorem lane8_vpermb (idx src : Vec512) (k : Fin 64) :
    lane8_512 (vec512PermB idx src) k =
      lane8_512 src ⟨(lane8_512 idx k).toNat % 64, Nat.mod_lt _ (by decide)⟩ :=
  lane8_512_ofLanes8_512 _ k

theorem uint8_mod64_eq_and3F (b : UInt8) : b.toNat % 64 = (b &&& 0x3F).toNat := by
  have h : (b &&& 0x3F).toNat = b.toNat &&& 0x3F := by
    simp [UInt8.toNat_and]
  rw [h, show (0x3F : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem lane8_vpermb_mask (idx src : Vec512) (k : Fin 64) :
    lane8_512 (vec512PermB idx src) k =
      lane8_512 src ⟨(lane8_512 idx k &&& 0x3F).toNat, by
        rw [← uint8_mod64_eq_and3F]; exact Nat.mod_lt _ (by decide)⟩ := by
  rw [lane8_vpermb]
  congr 1
  exact Fin.ext (uint8_mod64_eq_and3F _)

theorem vaesenc_execInstr_lo128 (dst s1 s2 : Zmm) (st : Avx512State) :
    ∃ st', Avx512State.execInstr (.vaesenc dst s1 s2) st = .ok st' ∧
      lo128Of512 (st'.readZmm dst) =
        Table.aesEnc (lo128Of512 (st.readZmm s1)) (lo128Of512 (st.readZmm s2)) := by
  refine ⟨st.setZmm dst (vec512AesEnc (st.readZmm s1) (st.readZmm s2)), rfl, ?_⟩
  simp only [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_eq,
    lo128Of512_eq_lane128_0, lane128_vaesenc]

theorem vpclmulqdq_execInstr_lo128 (dst s1 s2 : Zmm) (imm : UInt8) (st : Avx512State) :
    ∃ st', Avx512State.execInstr (.vpclmulqdq dst s1 s2 imm) st = .ok st' ∧
      lo128Of512 (st'.readZmm dst) =
        Table.pclmulqdqOp (lo128Of512 (st.readZmm s1)) (lo128Of512 (st.readZmm s2)) imm.toUInt64 := by
  refine ⟨st.setZmm dst (vec512Pclmulqdq (st.readZmm s1) (st.readZmm s2) imm), rfl, ?_⟩
  simp only [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_eq,
    lo128Of512_eq_lane128_0, lane128_vpclmulqdq]

/-! ## 5. Interoperability, Alignment, Framing, Determinism & `step_encode_at` -/

theorem vzeroupper_preserves_lo128 (st : Avx512State) (r : Zmm) :
    ∀ st', Avx512State.execInstr .vzeroupper st = .ok st' →
      lo128Of512 (st'.readZmm r) = lo128Of512 (st.readZmm r) := by
  intro st' h; simp only [Avx512State.execInstr, Except.ok.injEq] at h; subst h
  simp only [Avx512State.readZmm, ZmmRegisters.read, ZmmRegisters.zeroAllUpper128]
  split
  · exact lo128Of512_zeroUpper128 (st.zmms r)
  · rfl

theorem vzeroupper_clears_upper (st : Avx512State) (r : Zmm) (hlo : r.code < 16) :
    ∀ st', Avx512State.execInstr .vzeroupper st = .ok st' →
      hi256 (st'.readZmm r) = 0 ∧ hi128 (lo256 (st'.readZmm r)) = 0 := by
  intro st' h; simp only [Avx512State.execInstr, Except.ok.injEq] at h; subst h
  simp only [Avx512State.readZmm, ZmmRegisters.read, ZmmRegisters.zeroAllUpper128, hlo, ↓reduceIte]
  exact ⟨hi256_zeroUpper128 (st.zmms r), hi128_lo256_zeroUpper128 (st.zmms r)⟩

/-- Per Intel SDM Vol. 2C `VZEROUPPER`, upper registers `zmm16..zmm31` (`16 ≤ r.code`) are
left completely unchanged across `vzeroupper`. -/
theorem vzeroupper_preserves_high (st : Avx512State) (r : Zmm) (hhi : 16 ≤ r.code) :
    ∀ st', Avx512State.execInstr .vzeroupper st = .ok st' →
      st'.readZmm r = st.readZmm r := by
  intro st' h; simp only [Avx512State.execInstr, Except.ok.injEq] at h; subst h
  have hnot : ¬ (r.code < 16) := by omega
  simp only [Avx512State.readZmm, ZmmRegisters.read, ZmmRegisters.zeroAllUpper128, hnot, ↓reduceIte]

theorem vmovdqa64Load_unaligned_fault (dst : Zmm) (addr : MemAddr) (st : Avx512State)
    (hun : (addr.eval st.core).toNat % 64 ≠ 0) :
    Avx512State.execInstr (.vmovdqa64Load dst addr) st = .error (.unaligned64 (addr.eval st.core)) := by
  simp [Avx512State.execInstr, bne_iff_ne, hun]

theorem vmovdqa64Store_unaligned_fault (addr : MemAddr) (src : Zmm) (st : Avx512State)
    (hun : (addr.eval st.core).toNat % 64 ≠ 0) :
    Avx512State.execInstr (.vmovdqa64Store addr src) st = .error (.unaligned64 (addr.eval st.core)) := by
  simp [Avx512State.execInstr, bne_iff_ne, hun]

private theorem setZmm_preserves_gprs_flags (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).core.registers = st.core.registers ∧
    (st.setZmm r v).rip = st.rip ∧
    (st.setZmm r v).flags = st.flags := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> simp [Core.setXmm]

theorem execInstr_preserves_gprs_flags {i : Avx512Instr} {st st' : Avx512State}
    (h : Avx512State.execInstr i st = .ok st') :
    st'.core.registers = st.core.registers ∧ st'.rip = st.rip ∧ st'.flags = st.flags := by
  cases i <;>
    simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure] at h
  all_goals
    first
    | (cases h; exact setZmm_preserves_gprs_flags st _ _)
    | (cases h; exact ⟨rfl, rfl, rfl⟩)
    | (split at h
       · cases h
       · split at h
         · cases h
         · cases h; first | exact setZmm_preserves_gprs_flags st _ _ | exact ⟨rfl, rfl, rfl⟩)
    | (split at h
       · cases h
       · cases h; first | exact setZmm_preserves_gprs_flags st _ _ | exact ⟨rfl, rfl, rfl⟩)

theorem step_deterministic (text : ByteArray) (textBase : Word) (st : Avx512State)
    {r₁ r₂ : Except Avx512Fault Avx512State}
    (h₁ : Avx512State.step text textBase st = r₁)
    (h₂ : Avx512State.step text textBase st = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

theorem run_deterministic (text : ByteArray) (textBase : Word) (fuel : Nat) (st : Avx512State)
    {r₁ r₂ : Except Avx512Fault Avx512State}
    (h₁ : Avx512State.run text textBase fuel st = r₁)
    (h₂ : Avx512State.run text textBase fuel st = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

theorem step_encode_at (i : Avx512Instr) (hcan : i.canonical = true)
    (pre suf : List UInt8) (textBase : Word) (st : Avx512State)
    (hrip : (st.rip - textBase).toNat = pre.length) :
    Avx512State.step ⟨(pre ++ encode i ++ suf).toArray⟩ textBase st =
      (Avx512State.execInstr i st).map (fun st' => { st' with rip := st.rip + UInt64.ofNat (encode i).length }) := by
  unfold Avx512State.step; dsimp only
  rw [hrip, decodeAt_encode_prefix i hcan pre suf]
  cases h : Avx512State.execInstr i st <;> simp [h, Except.map, bind, Except.bind, pure, Except.pure]

end IxCC.X86.Avx2.Avx512
