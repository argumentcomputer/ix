import IxCC.X86.Fp.Encode
import IxCC.X86.Fp.Decode

/-!
# Soundness & Round-Trip Proofs for `IxCC.X86.Fp` (`IxCC.X86.Fp.Proof`)

Proves with strictly standard axioms `[propext, Classical.choice, Quot.sound]`:
1. 3-byte VEX (`0xC4`) and 4-byte EVEX (`0x62`) prefix round-trips.
2. Compressed `disp8 * 64` / `disp32` EVEX memory operand round-trip.
3. Full `decode_encode` round-trip across ALL 43 `FpInstr` forms (SSE2 scalar &
   packed, FMA3, AVX2 256-bit FP, AVX-512 512-bit FP, `ldmxcsr`, `stmxcsr`),
   all registers (`xmm0..15`, `ymm0..15`, `zmm0..31`), and all canonical `MemAddr`s.
4. Exact classification lemmas for `isDeniedControlAt` (covering `ldmxcsr`,
   `stmxcsr`, and non-false-positive on `lfence`/`mfence`/`sfence`).
5. `isHwFpOpcodeBytes_encode`: every encoded `FpInstr` is recognized by
   `isHwFpOpcodeBytes`.
-/

set_option autoImplicit false

namespace IxCC.X86.Fp

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Encode

/-! ## 1. Small Bitfield & Register Helpers -/

private theorem beq_nat_eq_bool {a b : Nat} {flag : Bool}
    (ht : flag = true → a = b) (hf : flag = false → a ≠ b) : (a == b) = flag := by
  cases flag
  · exact beq_false_of_ne (hf rfl)
  · exact beq_iff_eq.mpr (ht rfl)

private theorem xmmIdx_lt (x : XMM) : xmmIdx x < 16 := by cases x <;> decide
private theorem xmmLo_lt (x : XMM) : xmmLo x < 8 := by cases x <;> decide
private theorem ymm_loBit_lt (y : Ymm) : y.loBit < 8 := by cases y <;> decide
private theorem ymm_code_lt (y : Ymm) : y.code < 16 := by cases y <;> decide

private theorem xmmRegister_roundtrip (x : XMM) :
    Decode.xmmRegister (xmmHi x) (xmmLo x) = some x := by cases x <;> rfl

private theorem xmmOfCode_roundtrip (x : XMM) :
    xmmOfCode? (xmmIdx x) = some x := by cases x <;> rfl

private theorem ymm_ofBits_roundtrip (y : Ymm) :
    Ymm.ofBits y.hiBit y.loBit = some y := by cases y <;> rfl

private theorem ymm_ofCode_roundtrip (y : Ymm) :
    Ymm.ofCode? y.code = some y := by cases y <;> rfl

private theorem zmm_ofBits_roundtrip (z : Zmm) :
    Zmm.ofBits z.extBit z.hiBit z.loBit = some z := by cases z <;> rfl

private theorem zmm_ofVvvv_roundtrip (z : Zmm) :
    Zmm.ofVvvv z.extBit z.vvvv4 = some z := by cases z <;> rfl

private theorem not_zero_five_of_dispMode {baseLow mode : Nat} {d : Imm32} {db : List UInt8}
    (h : fpEvexDispMode baseLow d = (mode, db)) :
    (mode == 0 && baseLow == 5) = false := by
  unfold fpEvexDispMode at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    cases h
    simp [hc.2]
  · split at h <;> cases h <;> rfl

/-! ## 2. 3-Byte VEX / 4-Byte EVEX Prefix Round-Trips -/

theorem parseFpVex_encodeVex3 (v : FpVex3) (rest : List UInt8)
    (hmap : v.map = 1 ∨ v.map = 2 ∨ v.map = 3)
    (hpp : v.pp < 4) (hvvvv : v.vvvv < 16) :
    parseFpVex (encodeVex3 v ++ rest) =
      some ({ map := v.map, pp := v.pp, l := v.l, w := v.w,
              r := v.r, x := v.x, b := v.b, vvvv := v.vvvv }, rest) := by
  cases v with
  | mk map pp l w r x b vvvv =>
      dsimp only at hmap hpp hvvvv
      have hmapMod : map % 32 = map := by rcases hmap with h | h | h <;> omega
      have hppMod : pp % 4 = pp := Nat.mod_eq_of_lt hpp
      have hvvMod : vvvv % 16 = vvvv := Nat.mod_eq_of_lt hvvvv
      unfold encodeVex3 parseFpVex
      simp only [hmapMod, hppMod, hvvMod, List.cons_append, List.nil_append,
        bind, StateT.bind, pure, Decode.byte, Option.bind_some,
        show ((0xC4 : UInt8) == 0xC4) = true from rfl, ↓reduceIte, UInt8.toNat_ofNat']
      have hb1_mod : ((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + map) % 256 % 32 = map := by
        rcases hmap with h | h | h <;> subst h <;>
          cases r <;> cases x <;> cases b <;> decide
      have hmapOk : ((map == 1 || map == 2 || map == 3) = true) := by
        rcases hmap with h | h | h <;> subst h <;> decide
      rw [hb1_mod, hmapOk]
      simp only [↓reduceIte, StateT.pure]
      congr 2
      have hpp_eq : ((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp) % 256 % 4 = pp := by
        cases w <;> cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hl_eq : (((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp) % 256 / 4 % 2 == 1) = l :=
        beq_nat_eq_bool
          (fun h => by subst h; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
          (fun h => by subst h; cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      have hw_eq : (((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp) % 256 / 128 == 1) = w :=
        beq_nat_eq_bool
          (fun h => by subst h; cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
          (fun h => by subst h; cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      have hr_eq : (((if r then 0 else 128) + (if x then 0 else 64) + (if b then 0 else 32) + map) % 256 / 128 == 0) = r :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases x <;> cases b <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases x <;> cases b <;> decide)
      have hx_eq : (((if r then 0 else 128) + (if x then 0 else 64) + (if b then 0 else 32) + map) % 256 / 64 % 2 == 0) = x :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases b <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases b <;> decide)
      have hb_eq : (((if r then 0 else 128) + (if x then 0 else 64) + (if b then 0 else 32) + map) % 256 / 32 % 2 == 0) = b :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases x <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases x <;> decide)
      have hv_eq : 15 - ((if w then 128 else 0) + 8 * (15 - vvvv) + (if l then 4 else 0) + pp) % 256 / 8 % 16 = vvvv := by
        cases w <;> cases l <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      simp only [DecodedFpVex.mk.injEq, true_and]
      exact ⟨hpp_eq, hl_eq, hw_eq, hr_eq, hx_eq, hb_eq, hv_eq⟩

theorem parseFpEvex_encodeFpEvex (e : FpEvex) (rest : List UInt8)
    (hmap : e.map = 1 ∨ e.map = 2 ∨ e.map = 3)
    (hpp : e.pp < 4) (hvvvv : e.vvvv < 16) :
    parseFpEvex (encodeFpEvex e ++ rest) =
      some ({ map := e.map, pp := e.pp, w := e.w, ll := 2, z := false, bcast := false,
              r := e.r, rp := e.rp, x := e.x, b := e.b,
              vvvv := e.vvvv, vp := e.vp, aaa := 0 }, rest) := by
  cases e with
  | mk map pp w r rp x b vvvv vp =>
      dsimp only at hmap hpp hvvvv
      have hmapMod : map % 8 = map := by rcases hmap with h | h | h <;> omega
      have hppMod : pp % 4 = pp := Nat.mod_eq_of_lt hpp
      have hvvMod : vvvv % 16 = vvvv := Nat.mod_eq_of_lt hvvvv
      unfold encodeFpEvex parseFpEvex
      simp only [hmapMod, hppMod, hvvMod, List.cons_append, List.nil_append,
        bind, StateT.bind, pure, Decode.byte, Option.bind_some,
        show ((0x62 : UInt8) != 0x62) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        UInt8.toNat_ofNat']
      have hp0_map : ((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map) % 256 % 8 = map := by
        rcases hmap with h | h | h <;> subst h <;>
          cases r <;> cases x <;> cases b <;> cases rp <;> decide
      have hp0_bit3 : ((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map) % 256 / 8 % 2 = 0 := by
        rcases hmap with h | h | h <;> subst h <;>
          cases r <;> cases x <;> cases b <;> cases rp <;> decide
      have hp1_bit2 : ((if w then 128 else 0) + 8 * (15 - vvvv) + 4 + pp) % 256 / 4 % 2 = 1 := by
        cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hmapOk : ((map == 1 || map == 2 || map == 3) = true) := by
        rcases hmap with h | h | h <;> subst h <;> decide
      rw [hp0_map, hp0_bit3, hp1_bit2, hmapOk]
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, StateT.pure]
      congr 2
      have hpp_eq : ((if w then 128 else 0) + 8 * (15 - vvvv) + 4 + pp) % 256 % 4 = pp := by
        cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hw_eq : (((if w then 128 else 0) + 8 * (15 - vvvv) + 4 + pp) % 256 / 128 == 1) = w :=
        beq_nat_eq_bool
          (fun h => by subst h; simp only [↓reduceIte]; omega)
          (fun h => by subst h; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      have hll_eq : (64 + if vp then 0 else 8) % 256 / 32 % 4 = 2 := by
        cases vp <;> decide
      have hz_eq : ((64 + if vp then 0 else 8) % 256 / 128 == 1) = false := by
        cases vp <;> decide
      have hbc_eq : ((64 + if vp then 0 else 8) % 256 / 16 % 2 == 1) = false := by
        cases vp <;> decide
      have hr_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map) % 256 / 128 == 0) = r :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases x <;> cases b <;> cases rp <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases x <;> cases b <;> cases rp <;> decide)
      have hrp_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map) % 256 / 16 % 2 == 0) = rp :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases x <;> cases b <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases x <;> cases b <;> decide)
      have hx_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map) % 256 / 64 % 2 == 0) = x :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases b <;> cases rp <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases b <;> cases rp <;> decide)
      have hb_eq : (((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map) % 256 / 32 % 2 == 0) = b :=
        beq_nat_eq_bool
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases x <;> cases rp <;> decide)
          (fun h => by subst h; rcases hmap with hm | hm | hm <;> subst hm <;> cases r <;> cases x <;> cases rp <;> decide)
      have hv_eq : 15 - ((if w then 128 else 0) + 8 * (15 - vvvv) + 4 + pp) % 256 / 8 % 16 = vvvv := by
        cases w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hvp_eq : ((64 + if vp then 0 else 8) % 256 / 8 % 2 == 0) = vp := by
        cases vp <;> decide
      have haaa_eq : (64 + if vp then 0 else 8) % 256 % 8 = 0 := by
        cases vp <;> decide
      simp only [DecodedFpEvex.mk.injEq, true_and]
      exact ⟨hpp_eq, hw_eq, hll_eq, hz_eq, hbc_eq, hr_eq, hrp_eq, hx_eq, hb_eq, hv_eq, hvp_eq, haaa_eq⟩

/-! ## 3. EVEX Compressed `disp8 * 64` / `disp32` Memory Round-Trip -/

private theorem fpEvexDisp8Val_roundtrip {d : Imm32} {b : UInt8}
    (h : fpEvexDisp8? d = some b) : fpEvexDisp8Val b = d := by
  have hdLt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
  unfold fpEvexDisp8? at h
  dsimp only at h
  split at h
  · rename_i hpos
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpos
    cases h
    have hqLt : d.toNat / 64 < 128 := by omega
    have hqLt256 : d.toNat / 64 < 256 := by omega
    unfold fpEvexDisp8Val
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hqLt256, hqLt, ↓reduceIte]
    have hmul : d.toNat / 64 * 64 = d.toNat := by omega
    rw [hmul, Nat.mod_eq_of_lt hdLt]
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change d.toNat % 2 ^ 32 = d.toNat
    exact Nat.mod_eq_of_lt hdLt
  · split at h
    · rename_i hneg
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hneg
      cases h
      have hbNat : 256 - (2 ^ 32 - d.toNat) / 64 < 256 := by omega
      have hbGe : ¬(256 - (2 ^ 32 - d.toNat) / 64 < 128) := by omega
      unfold fpEvexDisp8Val
      simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hbNat, hbGe, ↓reduceIte]
      have hsub : 256 - (256 - (2 ^ 32 - d.toNat) / 64) = (2 ^ 32 - d.toNat) / 64 := by omega
      rw [hsub]
      have hmul : (2 ^ 32 - d.toNat) / 64 * 64 = 2 ^ 32 - d.toNat := by omega
      rw [hmul]
      have heq : 2 ^ 32 - (2 ^ 32 - d.toNat) = d.toNat := by omega
      rw [heq, Nat.mod_eq_of_lt hdLt]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change d.toNat % 2 ^ 32 = d.toNat
      exact Nat.mod_eq_of_lt hdLt
    · cases h

private theorem fpEvexDispMode_decode (baseLow : Nat) (d : Imm32) (rest : List UInt8) :
    (fpEvexDispMode baseLow d).1 < 3 ∧
    fpEvexDisplacement (fpEvexDispMode baseLow d).1 ((fpEvexDispMode baseLow d).2 ++ rest) =
      some (d, rest) := by
  unfold fpEvexDispMode
  split
  · rename_i hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    exact ⟨by decide, by simp [fpEvexDisplacement, hz.1]⟩
  · cases h8 : fpEvexDisp8? d with
    | some b =>
        exact ⟨by simp, by simp [fpEvexDisplacement, Decode.byte, fpEvexDisp8Val_roundtrip h8]⟩
    | none =>
        exact ⟨by simp, by simp [fpEvexDisplacement, readLE_le]⟩

private theorem fpEvexMemTail_decode (regField : Nat) (addr : MemAddr)
    (canonical : addr.canonical = true) (rest : List UInt8) :
    ∃ modrm more, (fpEvexMemTail regField addr).bytes = modrm :: more ∧
      Decode.modMode modrm ≠ 3 ∧
      Decode.modReg modrm = regField % 8 ∧
      decodeFpEvexMem (fpEvexMemTail regField addr).rexX (fpEvexMemTail regField addr).rexB
        modrm (more ++ rest) = some (addr, rest) := by
  cases addr with
  | mk base index scale displacement =>
    cases base with
    | none =>
      cases index with
      | none =>
          simp only [MemAddr.canonical, Option.isSome_none, Bool.false_or, beq_iff_eq] at canonical
          subst canonical
          refine ⟨modRM 0 regField 4, sib 0 4 5 :: le 4 displacement.toUInt64, rfl,
            by simp, by simp, ?_⟩
          simp [fpEvexMemTail, decodeFpEvexMem, Decode.byte, index_none,
            show Decode.scale 0 = some .one from rfl, Decode.lift, readLE_le]
      | some idx =>
          refine ⟨modRM 0 regField 4,
            sib (scaleBits scale) (registerLow (indexRegCode idx)) 5 :: le 4 displacement.toUInt64,
            rfl, by simp, by simp, ?_⟩
          simp [fpEvexMemTail, decodeFpEvexMem, Decode.byte, index_decode,
            scale_decode, Decode.lift, readLE_le]
    | some base =>
      have hdm := fpEvexDispMode_decode (registerLow (gprCode base)) displacement rest
      have hnot5b := not_zero_five_of_dispMode
        (mode := (fpEvexDispMode (registerLow (gprCode base)) displacement).1)
        (db := (fpEvexDispMode (registerLow (gprCode base)) displacement).2) rfl
      cases hdm_eq : fpEvexDispMode (registerLow (gprCode base)) displacement with
      | mk mode db =>
          rw [hdm_eq] at hdm hnot5b
          dsimp only at hdm
          obtain ⟨hmodeLt, hdisp⟩ := hdm
          have hmodeLt4 : mode < 4 := Nat.lt_trans hmodeLt (by decide)
          have hmodeNe3 : mode ≠ 3 := by omega
          cases index with
          | none =>
              simp only [MemAddr.canonical, Option.isSome_none, Bool.false_or, beq_iff_eq] at canonical
              subst canonical
              by_cases hsp : registerLow (gprCode base) == 4
              · have hsp' : registerLow (gprCode base) = 4 := beq_iff_eq.mp hsp
                simp only [fpEvexMemTail, Option.map_none, Option.isSome_none, Bool.false_or,
                  hsp, ↓reduceIte, hdm_eq]
                refine ⟨modRM mode regField 4, sib (scaleBits .one) 4 4 :: db,
                  by simp [hsp'],
                  by rw [modRM_mode _ _ _ hmodeLt4]; exact hmodeNe3, by simp, ?_⟩
                have hbaseDec : Decode.register (registerExtended (gprCode base)) 4 = some base := by
                  rw [← hsp']; exact register_decode base
                simp only [decodeFpEvexMem, List.cons_append,
                  modRM_mode _ _ _ hmodeLt4, modRM_rm,
                  show (mode == 3) = false by simp [hmodeNe3],
                  show (4 % 8 : Nat) = 4 by decide, beq_self_eq_true, ↓reduceIte,
                  Bool.false_eq_true,
                  bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
                  sib_index, sib_scale, sib_base,
                  show (scaleBits .one % 4 : Nat) = 0 by decide,
                  show Decode.index false 4 = some none from rfl,
                  show Decode.scale 0 = some .one from rfl,
                  Decode.lift,
                  show (Scale.one != Scale.one) = false by decide,
                  Bool.and_false,
                  show (mode == 0 && (4 : Nat) == 5) = false by simp,
                  hbaseDec, hdisp]
              · have hspNe : registerLow (gprCode base) ≠ 4 := fun h => hsp (beq_iff_eq.mpr h)
                simp only [fpEvexMemTail, Option.map_none, Option.isSome_none, Bool.false_or,
                  hsp, hdm_eq]
                refine ⟨modRM mode regField (registerLow (gprCode base)), db, rfl,
                  by rw [modRM_mode _ _ _ hmodeLt4]; exact hmodeNe3, by simp, ?_⟩
                simp only [decodeFpEvexMem,
                  modRM_mode _ _ _ hmodeLt4, modRM_rm, low_mod,
                  show (mode == 3) = false by simp [hmodeNe3],
                  show (registerLow (gprCode base) == 4) = false by simp [hspNe],
                  Bool.false_eq_true, ↓reduceIte, hnot5b,
                  bind, StateT.bind, pure, StateT.pure, Decode.lift, register_decode,
                  hdisp, Option.bind_some]
          | some idx =>
              simp only [fpEvexMemTail, Option.map_some, Option.isSome_some, Bool.true_or,
                ↓reduceIte, hdm_eq]
              refine ⟨modRM mode regField 4,
                sib (scaleBits scale) (registerLow (indexRegCode idx)) (registerLow (gprCode base)) :: db,
                rfl, by rw [modRM_mode _ _ _ hmodeLt4]; exact hmodeNe3, by simp, ?_⟩
              simp only [decodeFpEvexMem, List.cons_append,
                modRM_mode _ _ _ hmodeLt4, modRM_rm,
                show (mode == 3) = false by simp [hmodeNe3],
                show (4 % 8 : Nat) = 4 by decide, beq_self_eq_true, ↓reduceIte,
                Bool.false_eq_true,
                bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
                sib_index, sib_scale, sib_base, low_mod, scale_mod,
                index_decode, scale_decode, register_decode,
                Decode.lift, Option.isNone_some, Bool.false_and, hnot5b,
                hdisp, Option.bind_some]

/-! ## 4. Full Instruction Round-Trip (`decode_encode`) -/

private theorem rexByte_eqs :
    rexByte false false false true = 0x41 ∧
    rexByte false false true false = 0x42 ∧
    rexByte false false true true = 0x43 ∧
    rexByte false true false false = 0x44 ∧
    rexByte false true false true = 0x45 ∧
    rexByte false true true false = 0x46 ∧
    rexByte false true true true = 0x47 := by decide

private theorem decode_legacy_head (pfx : SsePrefix) (r x b : Bool) (tail : List UInt8) :
    decode (pfx.bytes ++ optRex r x b ++ 0x0F :: tail) =
      decodeLegacyFp (pfx.bytes ++ optRex r x b ++ 0x0F :: tail) := by
  obtain ⟨h41, h42, h43, h44, h45, h46, h47⟩ := rexByte_eqs
  cases pfx <;> cases r <;> cases x <;> cases b <;>
    simp only [SsePrefix.bytes, optRex, Bool.false_or, Bool.or_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, h41, h42, h43, h44, h45, h46, h47, decode]
  all_goals rfl

private theorem parse_legacy_prefix (pfx : SsePrefix) (r x b : Bool) (tail : List UInt8) :
    decodeLegacyFp (pfx.bytes ++ optRex r x b ++ 0x0F :: tail) =
      let pp := match pfx with | .none => 0 | .p66 => 1 | .pF3 => 2 | .pF2 => 3
      ((do
        let op ← Decode.byte
        let modrm ← Decode.byte
        let mode := Decode.modMode modrm
        let regLow := Decode.modReg modrm
        let rmLow := Decode.modRM modrm
        if pp == 0 && op == 0xAE then
          if r || mode == 3 then Decode.fail
          else
            let addr ← Decode.memory ⟨false, r, x, b⟩ modrm
            match regLow with
            | 2 => pure (.ldmxcsr addr)
            | 3 => pure (.stmxcsr addr)
            | _ => Decode.fail
        else if mode == 3 then
          if x then Decode.fail
          let dst ← Decode.lift (Decode.xmmRegister r regLow)
          let src ← Decode.lift (Decode.xmmRegister b rmLow)
          match pp, op.toNat with
          | 2, 0x58 => pure (.addss dst src)
          | 3, 0x58 => pure (.addsd dst src)
          | 2, 0x5C => pure (.subss dst src)
          | 3, 0x5C => pure (.subsd dst src)
          | 2, 0x59 => pure (.mulss dst src)
          | 3, 0x59 => pure (.mulsd dst src)
          | 2, 0x5E => pure (.divss dst src)
          | 3, 0x5E => pure (.divsd dst src)
          | 2, 0x51 => pure (.sqrtss dst src)
          | 3, 0x51 => pure (.sqrtsd dst src)
          | 2, 0x10 => pure (.movssRR dst src)
          | 3, 0x10 => pure (.movsdRR dst src)
          | 0, 0x10 => pure (.movupsRR dst src)
          | 1, 0x10 => pure (.movupdRR dst src)
          | _, _ => Decode.fail
        else
          let reg ← Decode.lift (Decode.xmmRegister r regLow)
          let addr ← Decode.memory ⟨false, r, x, b⟩ modrm
          match pp, op.toNat with
          | 2, 0x10 => pure (.movssLoad reg addr)
          | 2, 0x11 => pure (.movssStore addr reg)
          | 3, 0x10 => pure (.movsdLoad reg addr)
          | 3, 0x11 => pure (.movsdStore addr reg)
          | 0, 0x10 => pure (.movupsLoad reg addr)
          | 0, 0x11 => pure (.movupsStore addr reg)
          | 1, 0x10 => pure (.movupdLoad reg addr)
          | 1, 0x11 => pure (.movupdStore addr reg)
          | _, _ => Decode.fail) : Decode.Parser FpInstr) tail := by
  obtain ⟨h41, h42, h43, h44, h45, h46, h47⟩ := rexByte_eqs
  cases pfx <;> cases r <;> cases x <;> cases b <;>
    simp only [SsePrefix.bytes, optRex, Bool.false_or, Bool.or_false, Bool.or_self,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, h41, h42, h43, h44, h45, h46, h47, decodeLegacyFp] <;>
    rfl

private theorem decode_sse_rr_ok (pfx : SsePrefix) (op : UInt8) (dst src : XMM)
    (rest : List UInt8) (hop : op ≠ 0xAE) (instr : FpInstr)
    (hmatch : (match (match pfx with | .none => 0 | .p66 => 1 | .pF3 => 2 | .pF2 => 3), op.toNat with
      | 2, 0x58 => some (.addss dst src)
      | 3, 0x58 => some (.addsd dst src)
      | 2, 0x5C => some (.subss dst src)
      | 3, 0x5C => some (.subsd dst src)
      | 2, 0x59 => some (.mulss dst src)
      | 3, 0x59 => some (.mulsd dst src)
      | 2, 0x5E => some (.divss dst src)
      | 3, 0x5E => some (.divsd dst src)
      | 2, 0x51 => some (.sqrtss dst src)
      | 3, 0x51 => some (.sqrtsd dst src)
      | 2, 0x10 => some (.movssRR dst src)
      | 3, 0x10 => some (.movsdRR dst src)
      | 0, 0x10 => some (.movupsRR dst src)
      | 1, 0x10 => some (.movupdRR dst src)
      | _, _ => none) = some instr) :
    decode (encodeSseRR pfx op dst src ++ rest) = some (instr, rest) := by
  have hopNe : (op == 0xAE) = false := beq_false_of_ne hop
  have hm3 : Decode.modMode (modRM 3 (xmmLo dst) (xmmLo src)) = 3 :=
    modRM_mode 3 (xmmLo dst) (xmmLo src) (by decide)
  have hmr : Decode.modReg (modRM 3 (xmmLo dst) (xmmLo src)) = xmmLo dst := by
    rw [modRM_register, Nat.mod_eq_of_lt (xmmLo_lt dst)]
  have hmm : Decode.modRM (modRM 3 (xmmLo dst) (xmmLo src)) = xmmLo src := by
    rw [modRM_rm, Nat.mod_eq_of_lt (xmmLo_lt src)]
  unfold encodeSseRR
  rw [show (pfx.bytes ++ optRex (xmmHi dst) false (xmmHi src) ++
      [0x0F, op, modRM 3 (xmmLo dst) (xmmLo src)]) ++ rest =
      pfx.bytes ++ optRex (xmmHi dst) false (xmmHi src) ++
      0x0F :: op :: modRM 3 (xmmLo dst) (xmmLo src) :: rest by simp [List.append_assoc]]
  rw [decode_legacy_head, parse_legacy_prefix]
  simp only [bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
    hopNe, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hm3, hmr, hmm, beq_self_eq_true, Decode.lift,
    xmmRegister_roundtrip dst, xmmRegister_roundtrip src]
  cases pfx <;> dsimp only at hmatch ⊢ <;>
    split at hmatch <;> simp_all [pure, StateT.pure]

private theorem decode_sse_mem_ok (pfx : SsePrefix) (op : UInt8) (reg : XMM)
    (addr : MemAddr) (canonical : addr.canonical = true) (rest : List UInt8)
    (hop : op = 0x10 ∨ op = 0x11) (instr : FpInstr)
    (hmatch : (match (match pfx with | .none => 0 | .p66 => 1 | .pF3 => 2 | .pF2 => 3), op.toNat with
      | 2, 0x10 => some (.movssLoad reg addr)
      | 2, 0x11 => some (.movssStore addr reg)
      | 3, 0x10 => some (.movsdLoad reg addr)
      | 3, 0x11 => some (.movsdStore addr reg)
      | 0, 0x10 => some (.movupsLoad reg addr)
      | 0, 0x11 => some (.movupsStore addr reg)
      | 1, 0x10 => some (.movupdLoad reg addr)
      | 1, 0x11 => some (.movupdStore addr reg)
      | _, _ => none) = some instr) :
    decode (encodeSseMem pfx op reg addr ++ rest) = some (instr, rest) := by
  let tail := memoryTail (xmmLo reg) addr
  have hdec := memoryTail_decode ⟨false, xmmHi reg, tail.rexX, tail.rexB⟩ (xmmLo reg) addr canonical rfl rfl rest
  obtain ⟨modrm, more, hbytes, hmodNe3, hregEq, hmem⟩ := hdec
  rw [Nat.mod_eq_of_lt (xmmLo_lt reg)] at hregEq
  have hneAE : (op == 0xAE) = false := by rcases hop with rfl | rfl <;> decide
  have hne3b : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmodNe3
  have hrew : encodeSseMem pfx op reg addr ++ rest =
      pfx.bytes ++ optRex (xmmHi reg) tail.rexX tail.rexB ++ 0x0F :: op :: modrm :: (more ++ rest) := by
    unfold encodeSseMem; simp only [tail, hbytes, List.append_assoc, List.cons_append, List.nil_append]
  rw [hrew, decode_legacy_head, parse_legacy_prefix]
  simp only [bind, StateT.bind, pure, StateT.pure, Decode.byte, Option.bind_some,
    hneAE, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hne3b, hregEq, Decode.lift, xmmRegister_roundtrip reg, hmem]
  cases pfx <;> rcases hop with rfl | rfl <;> cases hmatch <;> rfl

private theorem decode_mxcsr_ok (ext : Nat) (hext : ext = 2 ∨ ext = 3) (addr : MemAddr)
    (canonical : addr.canonical = true) (rest : List UInt8) :
    decode (encodeMxcsr ext addr ++ rest) =
      some (if ext == 2 then .ldmxcsr addr else .stmxcsr addr, rest) := by
  let tail := memoryTail ext addr
  have hdec := memoryTail_decode ⟨false, false, tail.rexX, tail.rexB⟩ ext addr canonical rfl rfl rest
  obtain ⟨modrm, more, hbytes, hmodNe3, hregEq, hmem⟩ := hdec
  have hextMod : ext % 8 = ext := by rcases hext with rfl | rfl <;> decide
  rw [hextMod] at hregEq
  have hne3b : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmodNe3
  have hrew : encodeMxcsr ext addr ++ rest =
      SsePrefix.none.bytes ++ optRex false tail.rexX tail.rexB ++ 0x0F :: 0xAE :: modrm :: (more ++ rest) := by
    unfold encodeMxcsr; simp only [SsePrefix.bytes, tail, hbytes, List.append_assoc, List.cons_append, List.nil_append]
  rw [hrew, decode_legacy_head, parse_legacy_prefix]
  simp only [bind, StateT.bind, pure, Decode.byte, Option.bind_some,
    beq_self_eq_true, Bool.and_self, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    hne3b, hmem, hregEq]
  rcases hext with rfl | rfl <;> rfl

private theorem decode_vex3_head (v : FpVex3) (tail : List UInt8) :
    decode (encodeVex3 v ++ tail) = decodeVexFp (encodeVex3 v ++ tail) := rfl

private theorem decode_evex_head (e : FpEvex) (tail : List UInt8) :
    decode (encodeFpEvex e ++ tail) = decodeEvexFp (encodeFpEvex e ++ tail) := rfl

private theorem decode_vex3_ymm_mem (op : UInt8) (reg : Ymm) (addr : MemAddr)
    (hcan : addr.canonical = true) (rest : List UInt8) (hop : op = 0x10 ∨ op = 0x11) :
    decode (encodeVex3YmmMem 1 0 false op reg addr ++ rest) =
      some (if op == 0x10 then .vmovupsLoad reg addr else .vmovupsStore addr reg, rest) := by
  let tail := memoryTail reg.loBit addr
  have hdec := memoryTail_decode ⟨false, reg.hiBit, tail.rexX, tail.rexB⟩ reg.loBit addr hcan rfl rfl rest
  obtain ⟨modrm, more, hbytes, hmodNe3, hregEq, hmem⟩ := hdec
  rw [Nat.mod_eq_of_lt (ymm_loBit_lt reg)] at hregEq
  have hne3b : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmodNe3
  unfold encodeVex3YmmMem
  rw [List.append_assoc, List.append_assoc, decode_vex3_head]
  unfold decodeVexFp
  have hbytes' : (memoryTail reg.loBit addr).bytes = modrm :: more := hbytes
  rw [hbytes']
  have h04 : (0 : Nat) < 4 := by decide
  have h016 : (0 : Nat) < 16 := by decide
  have hp := parseFpVex_encodeVex3
    { map := 1, pp := 0, l := true, w := false, r := reg.hiBit, x := tail.rexX, b := tail.rexB, vvvv := 0 }
    (op :: modrm :: (more ++ rest)) (Or.inl rfl) h04 h016
  simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
  rw [hp]
  simp only [Option.bind_some, bind, StateT.bind, pure, StateT.pure, Decode.byte, hne3b, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, Bool.false_or, beq_self_eq_true, show ((0 : Nat) != 0) = false from rfl,
    hregEq, ymm_ofBits_roundtrip, Decode.lift]
  rcases hop with rfl | rfl <;>
    simp [show UInt8.toNat 0x10 = 16 from rfl, show UInt8.toNat 0x11 = 17 from rfl,
      StateT.bind, StateT.pure, hmem]

private theorem decode_evex_zmm_mem (op : UInt8) (reg : Zmm) (addr : MemAddr)
    (hcan : addr.canonical = true) (rest : List UInt8) (hop : op = 0x10 ∨ op = 0x11) :
    decode (encodeEvexZmmMem 1 0 false op reg addr ++ rest) =
      some (if op == 0x10 then .vmovups512Load reg addr else .vmovups512Store addr reg, rest) := by
  let tail := fpEvexMemTail reg.loBit addr
  have hdec := fpEvexMemTail_decode reg.loBit addr hcan rest
  obtain ⟨modrm, more, hbytes, hmodNe3, hregEq, hmem⟩ := hdec
  rw [Nat.mod_eq_of_lt (Zmm.loBit_lt reg)] at hregEq
  have hne3b : (Decode.modMode modrm == 3) = false := beq_false_of_ne hmodNe3
  unfold encodeEvexZmmMem
  rw [List.append_assoc, List.append_assoc, decode_evex_head]
  unfold decodeEvexFp
  have hbytes' : (fpEvexMemTail reg.loBit addr).bytes = modrm :: more := hbytes
  rw [hbytes']
  have h04 : (0 : Nat) < 4 := by decide
  have h016 : (0 : Nat) < 16 := by decide
  have hp := parseFpEvex_encodeFpEvex
    { map := 1, pp := 0, w := false, r := reg.hiBit, rp := reg.extBit, x := tail.rexX, b := tail.rexB, vvvv := 0, vp := false }
    (op :: modrm :: (more ++ rest)) (Or.inl rfl) h04 h016
  simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
  rw [hp]
  simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hne3b,
    Bool.or_self, bne_self_eq_false, hregEq, zmm_ofBits_roundtrip, Decode.lift]
  rcases hop with rfl | rfl <;>
    simp [show UInt8.toNat 0x10 = 16 from rfl, show UInt8.toNat 0x11 = 17 from rfl,
      StateT.bind, StateT.pure, tail, hmem]

/-- Decode-after-encode round-trip for every canonical `FpInstr` and any trailing bytes. -/
theorem decode_encode (instr : FpInstr) (canonical : instr.canonical = true) (rest : List UInt8) :
    decode (encode instr ++ rest) = some (instr, rest) := by
  cases instr with
  | addss d s => exact decode_sse_rr_ok .pF3 0x58 d s rest (by decide) _ rfl
  | addsd d s => exact decode_sse_rr_ok .pF2 0x58 d s rest (by decide) _ rfl
  | subss d s => exact decode_sse_rr_ok .pF3 0x5C d s rest (by decide) _ rfl
  | subsd d s => exact decode_sse_rr_ok .pF2 0x5C d s rest (by decide) _ rfl
  | mulss d s => exact decode_sse_rr_ok .pF3 0x59 d s rest (by decide) _ rfl
  | mulsd d s => exact decode_sse_rr_ok .pF2 0x59 d s rest (by decide) _ rfl
  | divss d s => exact decode_sse_rr_ok .pF3 0x5E d s rest (by decide) _ rfl
  | divsd d s => exact decode_sse_rr_ok .pF2 0x5E d s rest (by decide) _ rfl
  | sqrtss d s => exact decode_sse_rr_ok .pF3 0x51 d s rest (by decide) _ rfl
  | sqrtsd d s => exact decode_sse_rr_ok .pF2 0x51 d s rest (by decide) _ rfl
  | movssRR d s => exact decode_sse_rr_ok .pF3 0x10 d s rest (by decide) _ rfl
  | movsdRR d s => exact decode_sse_rr_ok .pF2 0x10 d s rest (by decide) _ rfl
  | movupsRR d s => exact decode_sse_rr_ok .none 0x10 d s rest (by decide) _ rfl
  | movupdRR d s => exact decode_sse_rr_ok .p66 0x10 d s rest (by decide) _ rfl
  | movssLoad d a => exact decode_sse_mem_ok .pF3 0x10 d a canonical rest (Or.inl rfl) _ rfl
  | movssStore a s => exact decode_sse_mem_ok .pF3 0x11 s a canonical rest (Or.inr rfl) _ rfl
  | movsdLoad d a => exact decode_sse_mem_ok .pF2 0x10 d a canonical rest (Or.inl rfl) _ rfl
  | movsdStore a s => exact decode_sse_mem_ok .pF2 0x11 s a canonical rest (Or.inr rfl) _ rfl
  | movupsLoad d a => exact decode_sse_mem_ok .none 0x10 d a canonical rest (Or.inl rfl) _ rfl
  | movupsStore a s => exact decode_sse_mem_ok .none 0x11 s a canonical rest (Or.inr rfl) _ rfl
  | movupdLoad d a => exact decode_sse_mem_ok .p66 0x10 d a canonical rest (Or.inl rfl) _ rfl
  | movupdStore a s => exact decode_sse_mem_ok .p66 0x11 s a canonical rest (Or.inr rfl) _ rfl
  | vfmadd213ss d s1 s2 =>
      unfold encode encodeVex3XmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 2, pp := 1, l := false, w := false, r := xmmHi d, x := false, b := xmmHi s2, vvvv := xmmIdx s1 }
        (0xA9 :: modRM 3 (xmmLo d) (xmmLo s2) :: rest) (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) (xmmIdx_lt s1)
      have hm3 := modRM_mode 3 (xmmLo d) (xmmLo s2) (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 (xmmLo d) (xmmLo s2)) = xmmLo d := by rw [modRM_register, Nat.mod_eq_of_lt (xmmLo_lt d)]
      have hmm : Decode.modRM (modRM 3 (xmmLo d) (xmmLo s2)) = xmmLo s2 := by rw [modRM_rm, Nat.mod_eq_of_lt (xmmLo_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, xmmRegister_roundtrip, xmmOfCode_roundtrip, Decode.lift]; rfl
  | vfmadd213sd d s1 s2 =>
      unfold encode encodeVex3XmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 2, pp := 1, l := false, w := true, r := xmmHi d, x := false, b := xmmHi s2, vvvv := xmmIdx s1 }
        (0xA9 :: modRM 3 (xmmLo d) (xmmLo s2) :: rest) (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) (xmmIdx_lt s1)
      have hm3 := modRM_mode 3 (xmmLo d) (xmmLo s2) (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 (xmmLo d) (xmmLo s2)) = xmmLo d := by rw [modRM_register, Nat.mod_eq_of_lt (xmmLo_lt d)]
      have hmm : Decode.modRM (modRM 3 (xmmLo d) (xmmLo s2)) = xmmLo s2 := by rw [modRM_rm, Nat.mod_eq_of_lt (xmmLo_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, xmmRegister_roundtrip, xmmOfCode_roundtrip, Decode.lift]; rfl
  | vfmadd213ps d s1 s2 =>
      unfold encode encodeVex3YmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 2, pp := 1, l := true, w := false, r := d.hiBit, x := false, b := s2.hiBit, vvvv := s1.code }
        (0xA8 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) (ymm_code_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, ymm_ofCode_roundtrip, Decode.lift]; rfl
  | vfmadd213pd d s1 s2 =>
      unfold encode encodeVex3YmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 2, pp := 1, l := true, w := true, r := d.hiBit, x := false, b := s2.hiBit, vvvv := s1.code }
        (0xA8 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) (ymm_code_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, ymm_ofCode_roundtrip, Decode.lift]; rfl
  | vaddps d s1 s2 =>
      unfold encode encodeVex3YmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 1, pp := 0, l := true, w := false, r := d.hiBit, x := false, b := s2.hiBit, vvvv := s1.code }
        (0x58 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (0 : Nat) < 4 by decide) (ymm_code_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, ymm_ofCode_roundtrip, Decode.lift]; rfl
  | vaddpd d s1 s2 =>
      unfold encode encodeVex3YmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 1, pp := 1, l := true, w := false, r := d.hiBit, x := false, b := s2.hiBit, vvvv := s1.code }
        (0x58 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (1 : Nat) < 4 by decide) (ymm_code_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, ymm_ofCode_roundtrip, Decode.lift]; rfl
  | vmulps d s1 s2 =>
      unfold encode encodeVex3YmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 1, pp := 0, l := true, w := false, r := d.hiBit, x := false, b := s2.hiBit, vvvv := s1.code }
        (0x59 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (0 : Nat) < 4 by decide) (ymm_code_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, ymm_ofCode_roundtrip, Decode.lift]; rfl
  | vmulpd d s1 s2 =>
      unfold encode encodeVex3YmmRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 1, pp := 1, l := true, w := false, r := d.hiBit, x := false, b := s2.hiBit, vvvv := s1.code }
        (0x59 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (1 : Nat) < 4 by decide) (ymm_code_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, ymm_ofCode_roundtrip, Decode.lift]; rfl
  | vmovupsRR d s =>
      unfold encode encodeVex3YmmUnaryRR; rw [List.append_assoc, decode_vex3_head]; unfold decodeVexFp
      have hp := parseFpVex_encodeVex3
        { map := 1, pp := 0, l := true, w := false, r := d.hiBit, x := false, b := s.hiBit, vvvv := 0 }
        (0x10 :: modRM 3 d.loBit s.loBit :: rest) (Or.inl rfl) (show (0 : Nat) < 4 by decide) (show (0 : Nat) < 16 by decide)
      have hm3 := modRM_mode 3 d.loBit s.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (ymm_loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s.loBit) = s.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (ymm_loBit_lt s)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      rw [hp]; simp only [Option.bind_some, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, ymm_ofBits_roundtrip, Decode.lift]; rfl
  | vmovupsLoad d a => exact decode_vex3_ymm_mem 0x10 d a canonical rest (Or.inl rfl)
  | vmovupsStore a s => exact decode_vex3_ymm_mem 0x11 s a canonical rest (Or.inr rfl)
  | vaddps512 d s1 s2 =>
      unfold encode encodeEvexZmmRR; rw [List.append_assoc, decode_evex_head]; unfold decodeEvexFp
      have hp := parseFpEvex_encodeFpEvex
        { map := 1, pp := 0, w := false, r := d.hiBit, rp := d.extBit, x := s2.extBit, b := s2.hiBit, vvvv := s1.vvvv4, vp := s1.extBit }
        (0x58 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (0 : Nat) < 4 by decide) (Zmm.vvvv4_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (Zmm.loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (Zmm.loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      have hfl : (false || ((2 : Nat) != 2) || false || ((0 : Nat) != 0)) = false := rfl
      rw [hp]; simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, zmm_ofBits_roundtrip, zmm_ofVvvv_roundtrip, Decode.lift]; rfl
  | vaddpd512 d s1 s2 =>
      unfold encode encodeEvexZmmRR; rw [List.append_assoc, decode_evex_head]; unfold decodeEvexFp
      have hp := parseFpEvex_encodeFpEvex
        { map := 1, pp := 1, w := true, r := d.hiBit, rp := d.extBit, x := s2.extBit, b := s2.hiBit, vvvv := s1.vvvv4, vp := s1.extBit }
        (0x58 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (1 : Nat) < 4 by decide) (Zmm.vvvv4_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (Zmm.loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (Zmm.loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      have hfl : (false || ((2 : Nat) != 2) || false || ((0 : Nat) != 0)) = false := rfl
      rw [hp]; simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, zmm_ofBits_roundtrip, zmm_ofVvvv_roundtrip, Decode.lift]; rfl
  | vmulps512 d s1 s2 =>
      unfold encode encodeEvexZmmRR; rw [List.append_assoc, decode_evex_head]; unfold decodeEvexFp
      have hp := parseFpEvex_encodeFpEvex
        { map := 1, pp := 0, w := false, r := d.hiBit, rp := d.extBit, x := s2.extBit, b := s2.hiBit, vvvv := s1.vvvv4, vp := s1.extBit }
        (0x59 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (0 : Nat) < 4 by decide) (Zmm.vvvv4_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (Zmm.loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (Zmm.loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      have hfl : (false || ((2 : Nat) != 2) || false || ((0 : Nat) != 0)) = false := rfl
      rw [hp]; simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, zmm_ofBits_roundtrip, zmm_ofVvvv_roundtrip, Decode.lift]; rfl
  | vmulpd512 d s1 s2 =>
      unfold encode encodeEvexZmmRR; rw [List.append_assoc, decode_evex_head]; unfold decodeEvexFp
      have hp := parseFpEvex_encodeFpEvex
        { map := 1, pp := 1, w := true, r := d.hiBit, rp := d.extBit, x := s2.extBit, b := s2.hiBit, vvvv := s1.vvvv4, vp := s1.extBit }
        (0x59 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) (show (1 : Nat) < 4 by decide) (Zmm.vvvv4_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (Zmm.loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (Zmm.loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      have hfl : (false || ((2 : Nat) != 2) || false || ((0 : Nat) != 0)) = false := rfl
      rw [hp]; simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, zmm_ofBits_roundtrip, zmm_ofVvvv_roundtrip, Decode.lift]; rfl
  | vfmadd213ps512 d s1 s2 =>
      unfold encode encodeEvexZmmRR; rw [List.append_assoc, decode_evex_head]; unfold decodeEvexFp
      have hp := parseFpEvex_encodeFpEvex
        { map := 2, pp := 1, w := false, r := d.hiBit, rp := d.extBit, x := s2.extBit, b := s2.hiBit, vvvv := s1.vvvv4, vp := s1.extBit }
        (0xA8 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) (Zmm.vvvv4_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (Zmm.loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (Zmm.loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      have hfl : (false || ((2 : Nat) != 2) || false || ((0 : Nat) != 0)) = false := rfl
      rw [hp]; simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, zmm_ofBits_roundtrip, zmm_ofVvvv_roundtrip, Decode.lift]; rfl
  | vfmadd213pd512 d s1 s2 =>
      unfold encode encodeEvexZmmRR; rw [List.append_assoc, decode_evex_head]; unfold decodeEvexFp
      have hp := parseFpEvex_encodeFpEvex
        { map := 2, pp := 1, w := true, r := d.hiBit, rp := d.extBit, x := s2.extBit, b := s2.hiBit, vvvv := s1.vvvv4, vp := s1.extBit }
        (0xA8 :: modRM 3 d.loBit s2.loBit :: rest) (Or.inr (Or.inl rfl)) (show (1 : Nat) < 4 by decide) (Zmm.vvvv4_lt s1)
      have hm3 := modRM_mode 3 d.loBit s2.loBit (show (3 : Nat) < 4 by decide)
      have hmr : Decode.modReg (modRM 3 d.loBit s2.loBit) = d.loBit := by rw [modRM_register, Nat.mod_eq_of_lt (Zmm.loBit_lt d)]
      have hmm : Decode.modRM (modRM 3 d.loBit s2.loBit) = s2.loBit := by rw [modRM_rm, Nat.mod_eq_of_lt (Zmm.loBit_lt s2)]
      simp only [List.cons_append, List.nil_append, bind, StateT.bind, pure] at hp ⊢
      have hfl : (false || ((2 : Nat) != 2) || false || ((0 : Nat) != 0)) = false := rfl
      rw [hp]; simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Decode.byte, hm3, hmr, hmm, beq_self_eq_true, zmm_ofBits_roundtrip, zmm_ofVvvv_roundtrip, Decode.lift]; rfl
  | vmovups512Load d a => exact decode_evex_zmm_mem 0x10 d a canonical rest (Or.inl rfl)
  | vmovups512Store a s => exact decode_evex_zmm_mem 0x11 s a canonical rest (Or.inr rfl)
  | ldmxcsr a => exact decode_mxcsr_ok 2 (Or.inl rfl) a canonical rest
  | stmxcsr a => exact decode_mxcsr_ok 3 (Or.inr rfl) a canonical rest

/-! ## 5. Classification Proofs (`isDeniedControlAt` & `isHwFpOpcodeBytes`) -/

private theorem isDenied_optRex_mxcsr (hx hb : Bool) (modrm : UInt8) (more : List UInt8)
    (hne3 : Decode.modMode modrm ≠ 3) :
    isDeniedControlAt (optRex false hx hb ++ 0x0F :: 0xAE :: modrm :: more) =
      match Decode.modReg modrm with
      | 1 => some (.fxrstor, (if hx || hb then 4 else 3))
      | 2 => some (.ldmxcsr, (if hx || hb then 4 else 3))
      | 3 => some (.stmxcsr, (if hx || hb then 4 else 3))
      | 5 => some (.xrstor, (if hx || hb then 4 else 3))
      | _ => none := by
  have hne3b : (Decode.modMode modrm != 3) = true := bne_iff_ne.mpr hne3
  cases hx <;> cases hb <;>
    simp only [optRex, Bool.or_self, Bool.or_true, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      isDeniedControlAt, skipLegacyAndRex, isLegacyPrefix,
      show Decode.rex? 0x0F = none from rfl,
      show (Decode.rex? (rexByte false false false true)).isSome = true from rfl,
      show (Decode.rex? (rexByte false false true false)).isSome = true from rfl,
      show (Decode.rex? (rexByte false false true true)).isSome = true from rfl,
      Option.isSome_none,
      show ((0x0F : UInt8) == 0x66) = false from rfl, show ((0x0F : UInt8) == 0xF2) = false from rfl,
      show ((0x0F : UInt8) == 0xF3) = false from rfl, show ((0x0F : UInt8) == 0x26) = false from rfl,
      show ((0x0F : UInt8) == 0x2E) = false from rfl, show ((0x0F : UInt8) == 0x36) = false from rfl,
      show ((0x0F : UInt8) == 0x3E) = false from rfl, show ((0x0F : UInt8) == 0x64) = false from rfl,
      show ((0x0F : UInt8) == 0x65) = false from rfl, show ((0x0F : UInt8) == 0xF0) = false from rfl,
      show (rexByte false false false true == 0x66) = false from rfl,
      show (rexByte false false false true == 0xF2) = false from rfl,
      show (rexByte false false false true == 0xF3) = false from rfl,
      show (rexByte false false false true == 0x26) = false from rfl,
      show (rexByte false false false true == 0x2E) = false from rfl,
      show (rexByte false false false true == 0x36) = false from rfl,
      show (rexByte false false false true == 0x3E) = false from rfl,
      show (rexByte false false false true == 0x64) = false from rfl,
      show (rexByte false false false true == 0x65) = false from rfl,
      show (rexByte false false false true == 0xF0) = false from rfl,
      show (rexByte false false true false == 0x66) = false from rfl,
      show (rexByte false false true false == 0xF2) = false from rfl,
      show (rexByte false false true false == 0xF3) = false from rfl,
      show (rexByte false false true false == 0x26) = false from rfl,
      show (rexByte false false true false == 0x2E) = false from rfl,
      show (rexByte false false true false == 0x36) = false from rfl,
      show (rexByte false false true false == 0x3E) = false from rfl,
      show (rexByte false false true false == 0x64) = false from rfl,
      show (rexByte false false true false == 0x65) = false from rfl,
      show (rexByte false false true false == 0xF0) = false from rfl,
      show (rexByte false false true true == 0x66) = false from rfl,
      show (rexByte false false true true == 0xF2) = false from rfl,
      show (rexByte false false true true == 0xF3) = false from rfl,
      show (rexByte false false true true == 0x26) = false from rfl,
      show (rexByte false false true true == 0x2E) = false from rfl,
      show (rexByte false false true true == 0x36) = false from rfl,
      show (rexByte false false true true == 0x3E) = false from rfl,
      show (rexByte false false true true == 0x64) = false from rfl,
      show (rexByte false false true true == 0x65) = false from rfl,
      show (rexByte false false true true == 0xF0) = false from rfl,
      hne3b]
  all_goals rfl

theorem isDeniedControlAt_ldmxcsr (addr : MemAddr) (canonical : addr.canonical = true)
    (rest : List UInt8) :
    ∃ n, isDeniedControlAt (encode (.ldmxcsr addr) ++ rest) = some (.ldmxcsr, n) := by
  let tail := memoryTail 2 addr
  obtain ⟨modrm, more, hbytes, hmodNe3, hregEq, _⟩ :=
    memoryTail_decode ⟨false, false, tail.rexX, tail.rexB⟩ 2 addr canonical rfl rfl rest
  have hreg2 : Decode.modReg modrm = 2 := by simpa using hregEq
  have heq : encode (.ldmxcsr addr) ++ rest =
      optRex false tail.rexX tail.rexB ++ 0x0F :: 0xAE :: modrm :: (more ++ rest) := by
    simp [encode, encodeMxcsr, tail, hbytes, List.append_assoc]
  rw [heq, isDenied_optRex_mxcsr _ _ _ _ hmodNe3, hreg2]
  exact ⟨_, rfl⟩

theorem isDeniedControlAt_stmxcsr (addr : MemAddr) (canonical : addr.canonical = true)
    (rest : List UInt8) :
    ∃ n, isDeniedControlAt (encode (.stmxcsr addr) ++ rest) = some (.stmxcsr, n) := by
  let tail := memoryTail 3 addr
  obtain ⟨modrm, more, hbytes, hmodNe3, hregEq, _⟩ :=
    memoryTail_decode ⟨false, false, tail.rexX, tail.rexB⟩ 3 addr canonical rfl rfl rest
  have hreg3 : Decode.modReg modrm = 3 := by simpa using hregEq
  have heq : encode (.stmxcsr addr) ++ rest =
      optRex false tail.rexX tail.rexB ++ 0x0F :: 0xAE :: modrm :: (more ++ rest) := by
    simp [encode, encodeMxcsr, tail, hbytes, List.append_assoc]
  rw [heq, isDenied_optRex_mxcsr _ _ _ _ hmodNe3, hreg3]
  exact ⟨_, rfl⟩

theorem isDeniedControlAt_lfence : isDeniedControlAt [0x0F, 0xAE, 0xE8] = none := rfl
theorem isDeniedControlAt_mfence : isDeniedControlAt [0x0F, 0xAE, 0xF0] = none := rfl
theorem isDeniedControlAt_sfence : isDeniedControlAt [0x0F, 0xAE, 0xF8] = none := rfl

private theorem isHwFp_sse_bytes (pfx : SsePrefix) (r x b : Bool) (op : UInt8)
    (tail : List UInt8) (hop : isSseFpOpcode op = true) :
    isHwFpOpcodeBytes (pfx.bytes ++ optRex r x b ++ 0x0F :: op :: tail) = true := by
  unfold isHwFpOpcodeBytes
  cases hd : isDeniedControlAt (pfx.bytes ++ optRex r x b ++ 0x0F :: op :: tail) with
  | some _ => rfl
  | none =>
      obtain ⟨h41, h42, h43, h44, h45, h46, h47⟩ := rexByte_eqs
      cases pfx <;> cases r <;> cases x <;> cases b <;>
        simp [SsePrefix.bytes, optRex, skipLegacyAndRex, isLegacyPrefix,
          h41, h42, h43, h44, h45, h46, h47,
          show Decode.rex? 0x0F = none from rfl,
          show (Decode.rex? 0x41).isSome = true from rfl,
          show (Decode.rex? 0x42).isSome = true from rfl,
          show (Decode.rex? 0x43).isSome = true from rfl,
          show (Decode.rex? 0x44).isSome = true from rfl,
          show (Decode.rex? 0x45).isSome = true from rfl,
          show (Decode.rex? 0x46).isSome = true from rfl,
          show (Decode.rex? 0x47).isSome = true from rfl,
          hop]

private theorem isHwFp_vex3_bytes (v : FpVex3) (op : UInt8) (tail : List UInt8)
    (hfp : isVexFpOpcode v.map op = true) (hmap : v.map = 1 ∨ v.map = 2 ∨ v.map = 3) :
    isHwFpOpcodeBytes (encodeVex3 v ++ op :: tail) = true := by
  cases v with
  | mk map pp l w r x b vvvv =>
      dsimp only at hfp hmap
      have hb1_mod : ((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + map % 32) % 256 % 32 = map := by
        rcases hmap with h | h | h <;> subst h <;>
          cases r <;> cases x <;> cases b <;> decide
      unfold isHwFpOpcodeBytes
      cases hd : isDeniedControlAt (encodeVex3 ⟨map, pp, l, w, r, x, b, vvvv⟩ ++ op :: tail) with
      | some _ => rfl
      | none =>
          simp only [encodeVex3, List.cons_append, List.nil_append, UInt8.toNat_ofNat',
            hb1_mod, hfp]
          rfl

private theorem isHwFp_evex_bytes (e : FpEvex) (op : UInt8) (tail : List UInt8)
    (hmap : e.map = 1 ∨ e.map = 2 ∨ e.map = 3)
    (hfp : (e.map == 1 && isSseFpOpcode op) || (e.map == 2 && 0x96 ≤ op.toNat && op.toNat ≤ 0xBF)) :
    isHwFpOpcodeBytes (encodeFpEvex e ++ op :: tail) = true := by
  cases e with
  | mk map pp w r rp x b vvvv vp =>
      dsimp only at hmap hfp
      have hp0_mod : ((if r then 0 else 128) + (if x then 0 else 64) +
          (if b then 0 else 32) + (if rp then 0 else 16) + map % 8) % 256 % 8 = map := by
        rcases hmap with h | h | h <;> subst h <;>
          cases r <;> cases x <;> cases b <;> cases rp <;> decide
      unfold isHwFpOpcodeBytes
      cases hd : isDeniedControlAt (encodeFpEvex ⟨map, pp, w, r, rp, x, b, vvvv, vp⟩ ++ op :: tail) with
      | some _ => rfl
      | none =>
          simp only [encodeFpEvex, List.cons_append, List.nil_append, UInt8.toNat_ofNat',
            hp0_mod, hfp]
          rfl

/-- Every encoded `FpInstr` is flagged by `isHwFpOpcodeBytes`. -/
theorem isHwFpOpcodeBytes_encode (instr : FpInstr) (canonical : instr.canonical = true)
    (rest : List UInt8) :
    isHwFpOpcodeBytes (encode instr ++ rest) = true := by
  have hsse : ∀ (pfx : SsePrefix) (op : UInt8) (d s : XMM),
      isSseFpOpcode op = true → isHwFpOpcodeBytes (encodeSseRR pfx op d s ++ rest) = true := by
    intro pfx op d s hop
    simpa only [encodeSseRR, List.append_assoc, List.cons_append, List.nil_append] using
      isHwFp_sse_bytes pfx (xmmHi d) false (xmmHi s) op (modRM 3 (xmmLo d) (xmmLo s) :: rest) hop
  have hssem : ∀ (pfx : SsePrefix) (op : UInt8) (r : XMM) (a : MemAddr),
      isSseFpOpcode op = true →
      isHwFpOpcodeBytes (encodeSseMem pfx op r a ++ rest) = true := by
    intro pfx op r a hop
    let tail := memoryTail (xmmLo r) a
    simpa only [encodeSseMem, List.append_assoc, List.cons_append, List.nil_append] using
      isHwFp_sse_bytes pfx (xmmHi r) tail.rexX tail.rexB op (tail.bytes ++ rest) hop
  cases instr with
  | addss d s => exact hsse _ _ d s rfl
  | addsd d s => exact hsse _ _ d s rfl
  | subss d s => exact hsse _ _ d s rfl
  | subsd d s => exact hsse _ _ d s rfl
  | mulss d s => exact hsse _ _ d s rfl
  | mulsd d s => exact hsse _ _ d s rfl
  | divss d s => exact hsse _ _ d s rfl
  | divsd d s => exact hsse _ _ d s rfl
  | sqrtss d s => exact hsse _ _ d s rfl
  | sqrtsd d s => exact hsse _ _ d s rfl
  | movssRR d s => exact hsse _ _ d s rfl
  | movsdRR d s => exact hsse _ _ d s rfl
  | movupsRR d s => exact hsse _ _ d s rfl
  | movupdRR d s => exact hsse _ _ d s rfl
  | movssLoad d a => exact hssem _ _ d a rfl
  | movssStore a s => exact hssem _ _ s a rfl
  | movsdLoad d a => exact hssem _ _ d a rfl
  | movsdStore a s => exact hssem _ _ s a rfl
  | movupsLoad d a => exact hssem _ _ d a rfl
  | movupsStore a s => exact hssem _ _ s a rfl
  | movupdLoad d a => exact hssem _ _ d a rfl
  | movupdStore a s => exact hssem _ _ s a rfl
  | vfmadd213ss d s1 s2 =>
      simpa [encode, encodeVex3XmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0xA9 (modRM 3 (xmmLo d) (xmmLo s2) :: rest) rfl (Or.inr (Or.inl rfl))
  | vfmadd213sd d s1 s2 =>
      simpa [encode, encodeVex3XmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0xA9 (modRM 3 (xmmLo d) (xmmLo s2) :: rest) rfl (Or.inr (Or.inl rfl))
  | vfmadd213ps d s1 s2 =>
      simpa [encode, encodeVex3YmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0xA8 (modRM 3 d.loBit s2.loBit :: rest) rfl (Or.inr (Or.inl rfl))
  | vfmadd213pd d s1 s2 =>
      simpa [encode, encodeVex3YmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0xA8 (modRM 3 d.loBit s2.loBit :: rest) rfl (Or.inr (Or.inl rfl))
  | vaddps d s1 s2 =>
      simpa [encode, encodeVex3YmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x58 (modRM 3 d.loBit s2.loBit :: rest) rfl (Or.inl rfl)
  | vaddpd d s1 s2 =>
      simpa [encode, encodeVex3YmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x58 (modRM 3 d.loBit s2.loBit :: rest) rfl (Or.inl rfl)
  | vmulps d s1 s2 =>
      simpa [encode, encodeVex3YmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x59 (modRM 3 d.loBit s2.loBit :: rest) rfl (Or.inl rfl)
  | vmulpd d s1 s2 =>
      simpa [encode, encodeVex3YmmRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x59 (modRM 3 d.loBit s2.loBit :: rest) rfl (Or.inl rfl)
  | vmovupsRR d s =>
      simpa [encode, encodeVex3YmmUnaryRR, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x10 (modRM 3 d.loBit s.loBit :: rest) rfl (Or.inl rfl)
  | vmovupsLoad d a =>
      simpa [encode, encodeVex3YmmMem, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x10 ((memoryTail d.loBit a).bytes ++ rest) rfl (Or.inl rfl)
  | vmovupsStore a s =>
      simpa [encode, encodeVex3YmmMem, List.append_assoc] using
        isHwFp_vex3_bytes _ 0x11 ((memoryTail s.loBit a).bytes ++ rest) rfl (Or.inl rfl)
  | vaddps512 d s1 s2 =>
      simpa [encode, encodeEvexZmmRR, List.append_assoc] using
        isHwFp_evex_bytes _ 0x58 (modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) rfl
  | vaddpd512 d s1 s2 =>
      simpa [encode, encodeEvexZmmRR, List.append_assoc] using
        isHwFp_evex_bytes _ 0x58 (modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) rfl
  | vmulps512 d s1 s2 =>
      simpa [encode, encodeEvexZmmRR, List.append_assoc] using
        isHwFp_evex_bytes _ 0x59 (modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) rfl
  | vmulpd512 d s1 s2 =>
      simpa [encode, encodeEvexZmmRR, List.append_assoc] using
        isHwFp_evex_bytes _ 0x59 (modRM 3 d.loBit s2.loBit :: rest) (Or.inl rfl) rfl
  | vfmadd213ps512 d s1 s2 =>
      simpa [encode, encodeEvexZmmRR, List.append_assoc] using
        isHwFp_evex_bytes _ 0xA8 (modRM 3 d.loBit s2.loBit :: rest) (Or.inr (Or.inl rfl)) rfl
  | vfmadd213pd512 d s1 s2 =>
      simpa [encode, encodeEvexZmmRR, List.append_assoc] using
        isHwFp_evex_bytes _ 0xA8 (modRM 3 d.loBit s2.loBit :: rest) (Or.inr (Or.inl rfl)) rfl
  | vmovups512Load d a =>
      simpa [encode, encodeEvexZmmMem, List.append_assoc] using
        isHwFp_evex_bytes _ 0x10 ((fpEvexMemTail d.loBit a).bytes ++ rest) (Or.inl rfl) rfl
  | vmovups512Store a s =>
      simpa [encode, encodeEvexZmmMem, List.append_assoc] using
        isHwFp_evex_bytes _ 0x11 ((fpEvexMemTail s.loBit a).bytes ++ rest) (Or.inl rfl) rfl
  | ldmxcsr a =>
      obtain ⟨n, hn⟩ := isDeniedControlAt_ldmxcsr a canonical rest
      simp [isHwFpOpcodeBytes, hn]
  | stmxcsr a =>
      obtain ⟨n, hn⟩ := isDeniedControlAt_stmxcsr a canonical rest
      simp [isHwFpOpcodeBytes, hn]

end IxCC.X86.Fp
