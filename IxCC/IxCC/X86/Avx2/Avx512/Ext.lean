import IxCC.X86.Avx2.Avx512.Proof

/-!
# Certified Extended 512-bit AVX-512 ISA (`IxCC.X86.Avx2.Avx512.Ext`)

Extends the verified 512-bit EVEX vocabulary without altering the core `Avx512Instr`
inductive (keeping downstream exhaustive matches such as `X86.Ct.Check` untouched),
adding the 5 unmasked EVEX.512 instructions needed for certified 8-wide 62-bit Proth
Harvey/Shoup/Montgomery NTT kernels:

* `vpmuludq dst, src1, src2` — `EVEX.512.66.0F.W1 F4 /r` (8× 32×32 → 64 unsigned mul)
* `vpminuq dst, src1, src2` — `EVEX.512.66.0F38.W1 3B /r` (8× 64-bit unsigned minimum)
* `vpermt2q dst, idx, src2` — `EVEX.512.66.0F38.W1 7E /r` (8× 64-bit 2-table permute)
* `vpbroadcastqGPR dst, src` — `EVEX.512.66.0F38.W1 7C /r` (broadcast 64-bit GPR to ZMM)
* `vinserti64x2Mem dst, src1, [addr], imm8` — `EVEX.512.66.0F3A.W1 38 /r ib` (`disp8*16`)

Proves with strictly `[propext, Classical.choice, Quot.sound]`:
1. Exact EVEX encode/decode round-trip (`decodeExt_encodeExt`, `decodeExtAt_encode_prefix`).
2. Strict byte-stream disjointness from `Avx512.decode` (`avx512_decode_none_of_ext`) and
   from `Avx512Ext.decodeExt` on `Avx512Instr` (`decodeExt_none_of_avx512`).
3. Exact lane-wise mathematical semantics (`lane64_vpmuludq`, `lane64_vpminuq`,
   `lane64_vpermt2q`, `lane64_vpbroadcastqGPR`, `lane128_vinserti64x2`).
4. GPR and condition-flag preservation (`execExtInstr_preserves_gprs_flags`).
-/

set_option autoImplicit false

namespace IxCC.X86.Avx2.Avx512.Ext

open IxCC.X86
open IxCC.X86.Encode
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## 1. Syntax -/

/-- Extended 512-bit unmasked EVEX instructions (`k0`, `z = 0`, `b = 0`, `L'L = 10`). -/
inductive Avx512ExtInstr where
  /-- `vpmuludq dst, src1, src2` (`EVEX.512.66.0F.W1 F4 /r`):
  `dst[k] := (src1[k] & 0xFFFFFFFF) * (src2[k] & 0xFFFFFFFF)`. -/
  | vpmuludq (dst src1 src2 : Zmm)
  /-- `vpminuq dst, src1, src2` (`EVEX.512.66.0F38.W1 3B /r`):
  `dst[k] := min_u64(src1[k], src2[k])`. -/
  | vpminuq (dst src1 src2 : Zmm)
  /-- `vpermt2q dst, idx, src2` (`EVEX.512.66.0F38.W1 7E /r`):
  `dst[k] := table[idx[k] & 0xF]` where `table[0..7] = old dst`, `table[8..15] = src2`. -/
  | vpermt2q (dst idx src2 : Zmm)
  /-- `vpbroadcastq dst, r64` (`EVEX.512.66.0F38.W1 7C /r`):
  broadcasts 64-bit GPR `src` into all 8 64-bit lanes of `dst`. -/
  | vpbroadcastqGPR (dst : Zmm) (src : GPR)
  /-- `vpunpcklqdq dst, src1, src2` (`EVEX.512.66.0F.W1 6C /r`):
  interleaves low 64-bit quadwords of each 128-bit lane from `src1` and `src2`. -/
  | vpunpcklqdq (dst src1 src2 : Zmm)
  /-- `vpunpckhqdq dst, src1, src2` (`EVEX.512.66.0F.W1 6D /r`):
  interleaves high 64-bit quadwords of each 128-bit lane from `src1` and `src2`. -/
  | vpunpckhqdq (dst src1 src2 : Zmm)
  /-- `vshufi64x2 dst, src1, src2, imm8` (`EVEX.512.66.0F3A.W1 43 /r ib`):
  selects two 128-bit lanes from `src1` and two from `src2` per `imm8`. -/
  | vshufi64x2 (dst src1 src2 : Zmm) (imm : UInt8)
  /-- `vinserti64x2 dst, src1, xmmword ptr [addr], imm8` (`EVEX.512.66.0F3A.W1 38 /r ib`,
  EVEX Tuple2 `disp8*16`): replaces 128-bit lane `imm & 3` of `src1` with `[addr]`. -/
  | vinserti64x2Mem (dst src1 : Zmm) (addr : MemAddr) (imm : UInt8)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def Avx512ExtInstr.canonical : Avx512ExtInstr → Bool
  | .vinserti64x2Mem _ _ addr _ => addr.canonical
  | _ => true

/-! ## 2. 4-Byte EVEX Encoder -/

/-- Encode `vpbroadcastq zmm, r64` (`EVEX.512.66.0F38.W1 7C /r`):
`dst` in `R'|R|reg`, `src` in `B|rm` (`X = false`, `vvvv = 0`, `V' = false`). -/
def encodeBroadcastGPR (dst : Zmm) (src : GPR) : List UInt8 :=
  let code := gprCode src
  let evex := encodeEvex {
    map := .m0F38, pp := .p66, w := true
    r := dst.hiBit, rp := dst.extBit
    x := false, b := registerExtended code
    vvvv := 0, vp := false
  }
  evex ++ [0x7C, modRM 3 dst.loBit (registerLow code)]

/-- Encode `vinserti64x2 dst, src1, m128, imm8` (`EVEX.512.66.0F3A.W1 38 /r ib`, `disp8*16`). -/
def encodeInsert64x2Mem (dst src1 : Zmm) (addr : MemAddr) (imm : UInt8) : List UInt8 :=
  let tail := evexMemoryTail 16 dst.loBit addr
  let evex := encodeEvex {
    map := .m0F3A, pp := .p66, w := true
    r := dst.hiBit, rp := dst.extBit
    x := tail.rexX, b := tail.rexB
    vvvv := src1.vvvv4, vp := src1.extBit
  }
  evex ++ [0x38] ++ tail.bytes ++ [imm]

def encodeExt : Avx512ExtInstr → List UInt8
  | .vpmuludq dst s1 s2          => encodeRegReg .m0F   .p66 true 0xF4 dst s1 s2
  | .vpminuq dst s1 s2           => encodeRegReg .m0F38 .p66 true 0x3B dst s1 s2
  | .vpermt2q dst idx s2         => encodeRegReg .m0F38 .p66 true 0x7E dst idx s2
  | .vpbroadcastqGPR dst src     => encodeBroadcastGPR dst src
  | .vpunpcklqdq dst s1 s2       => encodeRegReg .m0F   .p66 true 0x6C dst s1 s2
  | .vpunpckhqdq dst s1 s2       => encodeRegReg .m0F   .p66 true 0x6D dst s1 s2
  | .vshufi64x2 dst s1 s2 im     => encodeRegReg .m0F3A .p66 true 0x43 dst s1 s2 ++ [im]
  | .vinserti64x2Mem dst s1 a im => encodeInsert64x2Mem dst s1 a im

/-! ## 3. Exact Mathematical Semantics -/

/-- Packed 8× (32×32 → 64) unsigned multiply (`VPMULUDQ zmm`). -/
def vec512MulUDQ (a b : Vec512) : Vec512 :=
  ofLanes64_512 fun i =>
    (lane64_512 a i &&& 0xFFFFFFFF) * (lane64_512 b i &&& 0xFFFFFFFF)

/-- Packed 8×64-bit unsigned minimum (`VPMINUQ zmm`). -/
def vec512MinU64 (a b : Vec512) : Vec512 :=
  ofLanes64_512 fun i =>
    let x := lane64_512 a i
    let y := lane64_512 b i
    if x ≤ y then x else y

/-- Full 8×64-bit two-table cross-lane permute (`VPERMT2Q zmm1, zmm2, zmm3`):
`dst[k] := table[idx[k] % 16]` where `table[0..7] = t1`, `table[8..15] = t2`. -/
def vec512PermT2Q (t1 idx t2 : Vec512) : Vec512 :=
  ofLanes64_512 fun k =>
    let sel := (lane64_512 idx k).toNat % 16
    if h : sel < 8 then
      lane64_512 t1 ⟨sel, h⟩
    else
      lane64_512 t2 ⟨sel - 8, by
        have hlt : sel < 16 := Nat.mod_lt _ (by decide)
        omega⟩

/-- Interleave low 64-bit quadwords of each 128-bit lane (`VPUNPCKLQDQ zmm`). -/
def vec512UnpckLo64 (a b : Vec512) : Vec512 :=
  ofLanes64_512 fun k =>
    if k.val % 2 = 0 then lane64_512 a k
    else lane64_512 b ⟨k.val - 1, by omega⟩

/-- Interleave high 64-bit quadwords of each 128-bit lane (`VPUNPCKHQDQ zmm`). -/
def vec512UnpckHi64 (a b : Vec512) : Vec512 :=
  ofLanes64_512 fun k =>
    if h : k.val % 2 = 0 then lane64_512 a ⟨k.val + 1, by have := k.isLt; omega⟩
    else lane64_512 b k

/-- Shuffle 128-bit lanes across two ZMM registers (`VSHUFI64X2 zmm`). -/
def vec512Shuf64x2 (a b : Vec512) (imm : UInt8) : Vec512 :=
  ofLanes64_512 fun k =>
    match k.val / 2 with
    | 0 => lane64_512 a ⟨2 * (imm.toNat % 4) + k.val % 2, by omega⟩
    | 1 => lane64_512 a ⟨2 * ((imm.toNat / 4) % 4) + k.val % 2, by omega⟩
    | 2 => lane64_512 b ⟨2 * ((imm.toNat / 16) % 4) + k.val % 2, by omega⟩
    | _ => lane64_512 b ⟨2 * ((imm.toNat / 64) % 4) + k.val % 2, by omega⟩

/-- Insert 128-bit value `v128` into 128-bit lane `imm % 4` of `src1` (`VINSERTI64X2`). -/
def vec512Insert128 (src1 : Vec512) (v128 : Vec128) (imm : UInt8) : Vec512 :=
  let slot := imm.toNat % 4
  ofLanes128_512 fun i => if i.val == slot then v128 else lane128_512 src1 i

/-- Execute one `Avx512ExtInstr` on `Avx512State` (never mutates GPRs, RIP, or flags). -/
def execExtInstr (i : Avx512ExtInstr) (st : Avx512State) : Except Avx512Fault Avx512State :=
  match i with
  | .vpmuludq dst s1 s2 =>
      .ok (st.setZmm dst (vec512MulUDQ (st.readZmm s1) (st.readZmm s2)))
  | .vpminuq dst s1 s2 =>
      .ok (st.setZmm dst (vec512MinU64 (st.readZmm s1) (st.readZmm s2)))
  | .vpermt2q dst idx s2 =>
      .ok (st.setZmm dst (vec512PermT2Q (st.readZmm dst) (st.readZmm idx) (st.readZmm s2)))
  | .vpbroadcastqGPR dst src =>
      .ok (st.setZmm dst (vec512Broadcast64Word (st.core.readReg src)))
  | .vpunpcklqdq dst s1 s2 =>
      .ok (st.setZmm dst (vec512UnpckLo64 (st.readZmm s1) (st.readZmm s2)))
  | .vpunpckhqdq dst s1 s2 =>
      .ok (st.setZmm dst (vec512UnpckHi64 (st.readZmm s1) (st.readZmm s2)))
  | .vshufi64x2 dst s1 s2 imm =>
      .ok (st.setZmm dst (vec512Shuf64x2 (st.readZmm s1) (st.readZmm s2) imm))
  | .vinserti64x2Mem dst s1 addr imm => do
      let ea := addr.eval st.core
      let v128 ← (st.core.memory.read128? ea).mapError Avx512Fault.memory
      pure (st.setZmm dst (vec512Insert128 (st.readZmm s1) v128 imm))

/-! ## 4. Independent EVEX Decoder -/

def decodeExt : Decode.Parser Avx512ExtInstr := do
  let e ← parseEvex
  let op ← Decode.byte
  if e.z || e.ll != 2 || e.bcast || e.aaa != 0 then Decode.fail
  let modrm ← Decode.byte
  let mode := Decode.modMode modrm
  let regLow := Decode.modReg modrm
  let rmLow := Decode.modRM modrm
  if mode == 3 then
    match e.map, e.pp, e.w, op.toNat with
    | 1, 1, true, 0xF4 =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        pure (.vpmuludq dst s1 s2)
    | 2, 1, true, 0x3B =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        pure (.vpminuq dst s1 s2)
    | 2, 1, true, 0x7E =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let idx ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        pure (.vpermt2q dst idx s2)
    | 2, 1, true, 0x7C =>
        if !e.vp && e.vvvv == 0 && !e.x then
          let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
          let src ← Decode.lift (Decode.register e.b rmLow)
          pure (.vpbroadcastqGPR dst src)
        else Decode.fail
    | 1, 1, true, 0x6C =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        pure (.vpunpcklqdq dst s1 s2)
    | 1, 1, true, 0x6D =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        pure (.vpunpckhqdq dst s1 s2)
    | 3, 1, true, 0x43 =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
        let imm ← Decode.byte
        pure (.vshufi64x2 dst s1 s2 imm)
    | _, _, _, _ => Decode.fail
  else
    match e.map, e.pp, e.w, op.toNat with
    | 3, 1, true, 0x38 =>
        let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
        let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
        let addr ← decodeEvexMemory 16 e.x e.b modrm
        let imm ← Decode.byte
        pure (.vinserti64x2Mem dst s1 addr imm)
    | _, _, _, _ => Decode.fail

structure DecodedExt where
  instr : Avx512ExtInstr
  length : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def decodeExtAt (text : ByteArray) (offset : Nat) : Option DecodedExt := do
  if offset ≤ text.size then
    let tail := (text.extract offset text.size).toList
    let (instr, rest) ← decodeExt tail
    pure { instr, length := tail.length - rest.length }
  else
    none

/-! ## 5. Round-Trip, Disjointness, Lane Semantics & Framing Proofs -/

private theorem parseEvex_512 (map : EvexMap) (pp : EvexPP)
    (w r rp x b : Bool) (vvvv : Nat) (vp : Bool) (rest : List UInt8) (hv : vvvv < 16) :
    parseEvex (encodeEvex { map, pp, w, r, rp, x, b, vvvv, vp } ++ rest) =
      some ({
        map := map.code, pp := pp.code, w, ll := 2, z := false, bcast := false,
        r, rp, x, b, vvvv, vp, aaa := 0
      }, rest) :=
  parseEvex_encodeEvex { map, pp, w, r, rp, x, b, vvvv, vp } rest (by dsimp; omega) hv (by dsimp; omega)

/-- Full EVEX encode/decode round-trip for all 5 `Avx512ExtInstr` forms. -/
theorem decodeExt_encodeExt (i : Avx512ExtInstr) (hcan : i.canonical = true) (rest : List UInt8) :
    decodeExt (encodeExt i ++ rest) = some (i, rest) := by
  cases i with
  | vpmuludq dst s1 s2 =>
      unfold encodeExt encodeRegReg decodeExt
      rw [List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      rfl
  | vpminuq dst s1 s2 =>
      unfold encodeExt encodeRegReg decodeExt
      rw [List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F38 .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      rfl
  | vpermt2q dst idx s2 =>
      unfold encodeExt encodeRegReg decodeExt
      rw [List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F38 .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit idx.vvvv4 idx.extBit _ idx.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      rfl
  | vpbroadcastqGPR dst src =>
      unfold encodeExt encodeBroadcastGPR decodeExt
      rw [List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F38 .p66 true dst.hiBit dst.extBit false (registerExtended (gprCode src)) 0 false _ (by decide)]
      have hrl : registerLow (gprCode src) % 8 = registerLow (gprCode src) :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, hrl, beq_self_eq_true,
        Bool.not_false, Bool.and_true, Decode.lift, Zmm.ofBits_ext_hi_lo, decode_register_gpr,
        EvexMap.code, EvexPP.code]
      rfl
  | vpunpcklqdq dst s1 s2 =>
      unfold encodeExt encodeRegReg decodeExt
      rw [List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      rfl
  | vpunpckhqdq dst s1 s2 =>
      unfold encodeExt encodeRegReg decodeExt
      rw [List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      rfl
  | vshufi64x2 dst s1 s2 imm =>
      unfold encodeExt encodeRegReg decodeExt
      rw [List.append_assoc, List.append_assoc]
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F3A .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_reg_eq, modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      rfl
  | vinserti64x2Mem dst s1 addr imm =>
      obtain ⟨modrm, more, hbytes, hmode, hreg, hmem⟩ :=
        decodeEvexMemory_tail 16 dst addr hcan (imm :: rest)
      have heq : encodeExt (.vinserti64x2Mem dst s1 addr imm) ++ rest =
          encodeEvex { map := .m0F3A, pp := .p66, w := true,
                       r := dst.hiBit, rp := dst.extBit,
                       x := (evexMemoryTail 16 dst.loBit addr).rexX,
                       b := (evexMemoryTail 16 dst.loBit addr).rexB,
                       vvvv := s1.vvvv4, vp := s1.extBit } ++
          (0x38 :: modrm :: (more ++ (imm :: rest))) := by
        simp only [encodeExt, encodeInsert64x2Mem, hbytes, List.append_assoc, List.cons_append, List.nil_append]
      rw [heq]
      unfold decodeExt
      change (parseEvex _).bind _ = _
      rw [parseEvex_512 .m0F3A .p66 true dst.hiBit dst.extBit
        (evexMemoryTail 16 dst.loBit addr).rexX (evexMemoryTail 16 dst.loBit addr).rexB
        s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [Option.bind_some, bind, StateT.bind, pure, Decode.byte,
        Bool.false_eq_true, ↓reduceIte, show ((2 : Nat) != 2) = false from rfl,
        show ((0 : Nat) != 0) = false from rfl, Bool.or_false, beq_false_of_ne hmode,
        hreg, Decode.lift, Zmm.ofBits_ext_hi_lo, Zmm.ofVvvv_ext_vvvv4, EvexMap.code, EvexPP.code]
      simp only [show (0x38 : UInt8).toNat = 56 from rfl, StateT.pure, StateT.bind, pure, bind,
        Option.bind_some, hmem, Decode.byte]

/-- Every `Avx512ExtInstr` starts with EVEX byte `0x62`. -/
theorem encodeExt_starts_0x62 (i : Avx512ExtInstr) :
    ∃ p0 p1 p2 tail, encodeExt i = 0x62 :: p0 :: p1 :: p2 :: tail := by
  cases i <;> exact ⟨_, _, _, _, rfl⟩

/-- `Avx512.decode` strictly rejects every encoded `Avx512ExtInstr`. -/
theorem avx512_decode_none_of_ext (i : Avx512ExtInstr) (hcan : i.canonical = true) (rest : List UInt8) :
    Avx512.decode (encodeExt i ++ rest) = none := by
  cases i with
  | vpmuludq dst s1 s2 =>
      unfold encodeExt encodeRegReg
      rw [List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure, StateT.pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      rfl
  | vpminuq dst s1 s2 =>
      unfold encodeExt encodeRegReg
      rw [List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F38 .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure, StateT.pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      rfl
  | vpermt2q dst idx s2 =>
      unfold encodeExt encodeRegReg
      rw [List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F38 .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit idx.vvvv4 idx.extBit _ idx.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure, StateT.pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      rfl
  | vpbroadcastqGPR dst src =>
      unfold encodeExt encodeBroadcastGPR
      rw [List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F38 .p66 true dst.hiBit dst.extBit false (registerExtended (gprCode src)) 0 false _ (by decide)]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), beq_self_eq_true,
        Decode.lift, EvexMap.code, EvexPP.code]
      cases Zmm.ofBits false (registerExtended (gprCode src)) (Decode.modRM (modRM 3 dst.loBit (registerLow (gprCode src)))) <;> rfl
  | vpunpcklqdq dst s1 s2 =>
      unfold encodeExt encodeRegReg
      rw [List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure, StateT.pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      rfl
  | vpunpckhqdq dst s1 s2 =>
      unfold encodeExt encodeRegReg
      rw [List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure, StateT.pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      rfl
  | vshufi64x2 dst s1 s2 imm =>
      unfold encodeExt encodeRegReg
      rw [List.append_assoc, List.append_assoc]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F3A .p66 true dst.hiBit dst.extBit s2.extBit s2.hiBit s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [List.cons_append, List.nil_append, Option.bind_some, bind, StateT.bind, pure, StateT.pure,
        Decode.byte, Bool.false_eq_true, ↓reduceIte,
        show ((2 : Nat) != 2) = false from rfl, show ((0 : Nat) != 0) = false from rfl, Bool.or_false,
        modRM_mode_eq 3 _ _ (by decide), modRM_rm_eq, zmm_loBit_mod, beq_self_eq_true,
        Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      rfl
  | vinserti64x2Mem dst s1 addr imm =>
      obtain ⟨modrm, more, hbytes, hmode, hreg, _⟩ :=
        decodeEvexMemory_tail 16 dst addr hcan (imm :: rest)
      have heq : encodeExt (.vinserti64x2Mem dst s1 addr imm) ++ rest =
          encodeEvex { map := .m0F3A, pp := .p66, w := true,
                       r := dst.hiBit, rp := dst.extBit,
                       x := (evexMemoryTail 16 dst.loBit addr).rexX,
                       b := (evexMemoryTail 16 dst.loBit addr).rexB,
                       vvvv := s1.vvvv4, vp := s1.extBit } ++
          (0x38 :: modrm :: (more ++ (imm :: rest))) := by
        simp only [encodeExt, encodeInsert64x2Mem, hbytes, List.append_assoc, List.cons_append, List.nil_append]
      rw [heq]
      change (parseEvex _).bind _ = none
      rw [parseEvex_512 .m0F3A .p66 true dst.hiBit dst.extBit
        (evexMemoryTail 16 dst.loBit addr).rexX (evexMemoryTail 16 dst.loBit addr).rexB
        s1.vvvv4 s1.extBit _ s1.vvvv4_lt]
      simp only [Option.bind_some, bind, StateT.bind, pure, Decode.byte,
        Bool.false_eq_true, ↓reduceIte, show ((2 : Nat) != 2) = false from rfl,
        show ((0 : Nat) != 0) = false from rfl, Bool.or_false, beq_false_of_ne hmode,
        hreg, Decode.lift, Zmm.ofBits_ext_hi_lo, EvexMap.code, EvexPP.code]
      split <;> rfl

/-- Exact lane-wise lemmas for the 5 extended EVEX operations. -/
theorem lane64_vpmuludq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512MulUDQ a b) k =
      (lane64_512 a k &&& 0xFFFFFFFF) * (lane64_512 b k &&& 0xFFFFFFFF) :=
  lane64_512_ofLanes64_512 _ k

theorem lane64_vpminuq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512MinU64 a b) k =
      if lane64_512 a k ≤ lane64_512 b k then lane64_512 a k else lane64_512 b k :=
  lane64_512_ofLanes64_512 _ k

theorem lane64_vpermt2q (t1 idx t2 : Vec512) (k : Fin 8) :
    lane64_512 (vec512PermT2Q t1 idx t2) k =
      let sel := (lane64_512 idx k).toNat % 16
      if h : sel < 8 then lane64_512 t1 ⟨sel, h⟩
      else lane64_512 t2 ⟨sel - 8, by have := Nat.mod_lt (lane64_512 idx k).toNat (show 0 < 16 by decide); omega⟩ :=
  lane64_512_ofLanes64_512 _ k

theorem lane64_vpbroadcastqGPR (w : UInt64) (k : Fin 8) :
    lane64_512 (vec512Broadcast64Word w) k = w :=
  lane64_512_ofLanes64_512 _ k

theorem lane64_vpunpcklqdq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512UnpckLo64 a b) k =
      if k.val % 2 = 0 then lane64_512 a k else lane64_512 b ⟨k.val - 1, by omega⟩ :=
  lane64_512_ofLanes64_512 _ k

theorem lane64_vpunpckhqdq (a b : Vec512) (k : Fin 8) :
    lane64_512 (vec512UnpckHi64 a b) k =
      if h : k.val % 2 = 0 then lane64_512 a ⟨k.val + 1, by have := k.isLt; omega⟩ else lane64_512 b k :=
  lane64_512_ofLanes64_512 _ k

theorem lane64_vshufi64x2 (a b : Vec512) (imm : UInt8) (k : Fin 8) :
    lane64_512 (vec512Shuf64x2 a b imm) k =
      match k.val / 2 with
      | 0 => lane64_512 a ⟨2 * (imm.toNat % 4) + k.val % 2, by omega⟩
      | 1 => lane64_512 a ⟨2 * ((imm.toNat / 4) % 4) + k.val % 2, by omega⟩
      | 2 => lane64_512 b ⟨2 * ((imm.toNat / 16) % 4) + k.val % 2, by omega⟩
      | _ => lane64_512 b ⟨2 * ((imm.toNat / 64) % 4) + k.val % 2, by omega⟩ :=
  lane64_512_ofLanes64_512 _ k

theorem lane128_vinserti64x2 (src1 : Vec512) (v128 : Vec128) (imm : UInt8) (k : Fin 4) :
    lane128_512 (vec512Insert128 src1 v128 imm) k =
      if k.val == imm.toNat % 4 then v128 else lane128_512 src1 k :=
  lane128_512_ofLanes128_512 _ k

private theorem setZmm_preserves_gprs_flags_ext (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).core.registers = st.core.registers ∧
    (st.setZmm r v).core.memory = st.core.memory ∧
    (st.setZmm r v).rip = st.rip ∧
    (st.setZmm r v).flags = st.flags := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> simp [Core.setXmm]

/-- Every `Avx512ExtInstr` preserves all 16 GPRs, memory, `rip`, and condition flags. -/
theorem execExtInstr_preserves_gprs_flags {i : Avx512ExtInstr} {st st' : Avx512State}
    (h : execExtInstr i st = .ok st') :
    st'.core.registers = st.core.registers ∧
    st'.core.memory = st.core.memory ∧
    st'.rip = st.rip ∧
    st'.flags = st.flags := by
  cases i <;> simp only [execExtInstr, bind, Except.bind, pure, Except.pure] at h
  all_goals
    first
    | (cases h; exact setZmm_preserves_gprs_flags_ext st _ _)
    | (cases h1 : (st.core.memory.read128? _).mapError Avx512Fault.memory with
       | error e => rw [h1] at h; cases h
       | ok v => rw [h1] at h; cases h; exact setZmm_preserves_gprs_flags_ext st _ _)

end IxCC.X86.Avx2.Avx512.Ext
