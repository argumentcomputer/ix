import IxCCAiur.CertifiedBindings23Concrete
import IxCCAiur.CodecPrimSpec

/-! # Stage B Certified Codec & Bytes Bindings (`IxCCAiur.CertifiedBindingsCodecBytes`)

Extends the 23 core certified bindings (`CertifiedBindings23` + `CertifiedBindings23Concrete`)
with **Wave W5 Stage B**: full formal certification of the **9 hot codec & byte-stream intrinsics**
linked under `--preset ixvm --certified-build`:

- **2 `BytesPrim` stream bindings:**
  1. `ixvm.bytes.digest_to_stream` → `IxCCAiur.IxVM.Wire.digestWordsToByteList` (`BytesPrim::digest_to_stream`, O(1))
  2. `ixvm.bytes.prepend_digest` → `IxCCAiur.IxVM.Wire.prependDigestWords` (`BytesPrim::prepend_digest`, O(1))
- **7 `CodecPrim` bindings:**
  3. `ixvm.codec.read_tag0` → `IxCCAiur.IxVM.Wire.parseTagN0` (`IxCodec::read_tag0`, O(1))
  4. `ixvm.codec.read_tag2` → `IxCCAiur.IxVM.Wire.parseTagN2` (`IxCodec::read_tag2`, O(1))
  5. `ixvm.codec.read_tag4` → `IxCCAiur.IxVM.Wire.parseTagN4` (`IxCodec::read_tag4`, O(1))
  6. `ixvm.codec.read_addr32` → `IxCCAiur.IxVM.Wire.parseAddrWords` (`IxCodec::read_addr32`, O(1))
  7. `ixvm.codec.read_bytes_slice` → `IxCCAiur.IxVM.Wire.parseBytesN` (`IxCodec::read_bytes_slice`, linear)
  8. `ixvm.codec.skip_bytes_n` → `IxCCAiur.IxVM.Wire.skipBytesN` (`IxCodec::skip_bytes_n`, linear)
  9. `ixvm.codec.write_u32_le` → `IxCCAiur.IxVM.Wire.prependWordLE` (`IxCodec::write_u32_le`, O(1))

*(Intentionally excludes `ixvm.codec.write_tag0` and `ixvm.codec.write_tag4`, which receive
BigNat-promoted `List UInt64` values and represent <0.1% of trace rows.)*

1. **Section 1 (General `StreamInBridge.ofWitnessIO`):**
   Bridges any monomorphic `DataByteListLayout` (both `.w8` and `.nat` head representations,
   including `Wire.ByteList`) through `WitnessIO.dataByteListToStreamFn` (`_ixvm_<D>_to_stream`),
   complementing `StreamInBridge.ofByteStream` (zero-copy post-Stage-A) and
   `StreamOutBridge.{ofByteStream,ofWitnessIO}`.
2. **Section 2 (Exact Pure-Lean ↔ Chip-Model Equivalences):**
   Proves 100% exact equality (`=`) on **all inputs** (both `ok = true` and `ok = false`)
   between all 9 `IxCCAiur.IxVM.Wire` definitions and the `Blake3.Pure` / `CodecPrimSpec` chip
   specifications.
3. **Section 3 (Symbolic `CertifiedBindingEntry` Builders):**
   Wraps all 9 `CodecBytesBoundSound.*_bigBoundSoundRelative` theorems into
   `CertifiedBindingEntry P cert plan s slope slack maxDepth k`.
4. **Section 4 (Concrete `IxCC.Fir.Code` Bodies + `IxCC.Fir.run` `hBody` Proofs — ZERO `hBody`!):**
   Concrete `IxCC.Fir.Code` bodies, exact kernel-checked `IxCC.Fir.run` simulation proofs, and
   zero-`hBody` `concreteEntry_*` builders for all 9 ops:
   - All 7 O(1) ops at exact `k = 1` tick (`1 ≤ slack`),
   - `skip_bytes_n` via recursive `.jp` at exact `k = Nat.min n bs.length + 1 ≤ 8*(d'+1) + 1` (`7 ≤ slope, 1 ≤ slack`),
   - `read_bytes_slice` via 2 recursive `.jp`s at exact `k ≤ 2 * Nat.min n bs.length + 1 ≤ 16*(d'+1) + 1` (`15 ≤ slope, 1 ≤ slack`),
   - Closed concrete `IxCC.Fir.Program` witness `concreteStageBFirProg` instantiating all 9 ops.
5. **Section 5 (`CertifiedBindingsStageBCert` & `CertifiedBindings32Cert` Assembly):**
   Composes the 9 Stage B entries with `CertifiedBindings23Cert` to deliver the 32-binding
   `BigBoundHookBelow` theorem (`certifiedBindings32_bigBoundHookBelow`) and its certified
   `InlineFuse` `unfusedWorldExcept` world-transport corollary.
6. **Section 6 (`#guard_msgs #print axioms` Fences):**
   Pins every headline theorem strictly to `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBindingsCodecBytes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val Code Alt Arg Rhs Env)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (funName qualified qualifyExprF natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (bigFast paramBigReps retBigRep BigBoundHook)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.BytesPrimSpec (checkBytesPrimWorld)
open IxCC.AiurBackend.CodecPrimSpec
  (checkCodecPrimWorld decodeU64LE decodeTagNWide decodeTagNTail
   decodeTagN0 decodeTagN2 decodeTagN4 decodeAddr32 takeBytesSlice skipBytesN encodeU32LE
   packU32LE packLE tagR1 tagR2 tagR3 tagR4 tagR5 u64Limit)
open IxCC.AiurBackend.CertifiedBindings23
open IxCC.AiurBackend.CertifiedBindings23Concrete
open IxCCAiur.IxVM.Wire

/-! ## Section 1: General `StreamInBridge.ofWitnessIO` (Supports `.w8` AND `.nat` `DataByteListLayout`) -/

section WitnessIOStreamIn

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_var_eq_cb {world : World F} {types : Types} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hl : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world types locals (.var nm) h r h') :
    v = r ∧ h = h' := by
  obtain ⟨hf, rfl⟩ := Gadgets.evalExpr_var_inv ev
  rw [hl, Option.some.injEq, Prod.mk.injEq] at hf
  exact ⟨hf.2, rfl⟩

private theorem evalExpr_call1_inv_cb {world : World F} {locals : Environment F Nat}
    {name : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0]) h r h') :
    ∃ v0 hm, EvalExpr world [] locals e0 h v0 hm ∧ EvalFn world name [v0] hm r h' := by
  obtain ⟨vs, hm, hargs, hcal⟩ := Gadgets.evalExpr_call_inv ev
  cases hargs with | cons a0 t0 =>
  cases t0
  exact ⟨_, _, a0, hcal⟩

private theorem evalExprN_call5_inv_cb {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e0 e1 e2 e3 e4 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalExprN world d [] locals (.call name (some []) [e0, e1, e2, e3, e4]) h r h') :
    ∃ d' v0 v1 v2 v3 v4 h1 h2 h3 h4 hm, d' < d ∧
      Backward.EvalExprN world d [] locals e0 h v0 h1 ∧
      Backward.EvalExprN world d [] locals e1 h1 v1 h2 ∧
      Backward.EvalExprN world d [] locals e2 h2 v2 h3 ∧
      Backward.EvalExprN world d [] locals e3 h3 v3 h4 ∧
      Backward.EvalExprN world d [] locals e4 h4 v4 hm ∧
      Backward.EvalFnN world d' name [v0, v1, v2, v3, v4] hm r h' := by
  cases ev with
  | call hlt hargs hcal =>
    cases hargs with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1 with | cons a2 t2 =>
    cases t2 with | cons a3 t3 =>
    cases t3 with | cons a4 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, a0, a1, a2, a3, a4, hcal⟩

private theorem digitChar_ne_colon_cb {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ ':' := by
  have h : ∀ x : Fin 10, Nat.digitChar x.1 ≠ ':' := by decide
  exact h ⟨a, ha⟩

private theorem natDigits_no_colon_cb : ∀ n c, c ∈ Lower.natDigits n → c ≠ ':' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold Lower.natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact digitChar_ne_colon_cb ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_colon_cb (Nat.mod_lt n (by omega))

private theorem hasDoubleColon_dataName_cb (d : Nat) :
    Lower.hasDoubleColon (dataName d).toList = false := by
  apply Lower.hasDoubleColon_false_of_no_colon
  intro c hc
  simp only [dataName, String.toList_ofList, List.mem_cons] at hc
  rcases hc with rfl | hd
  · decide
  · exact natDigits_no_colon_cb d c hd

private theorem qualifyName_noCol_cb {s : String} (h : Lower.hasDoubleColon s.toList = false) :
    Lower.qualifyName s = qualified s := by
  simp [Lower.qualifyName, h]

private theorem match_tvrDataByteList_step {P : Program} {cert : ShapeCert}
    {world : World F} {d : Nat} {locals : Environment F Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    {scr eNilB eConsB : Aiur.Generic.Expr F} {bVar rVar : String}
    {fv : Val} {w r : SourceValue F} {h h' : Heap F}
    (hScr : ∀ v1 h1, Backward.EvalExprN world d [] locals scr h v1 h1 → v1 = w ∧ h1 = h)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) fv w)
    (ev : Backward.EvalExprN world d [] locals
      (.matchValue scr
        [ (.construct (.named (dataQName dByte) []) (Lower.ctorNameOf idxNil cNil.key) [], eNilB)
        , (.construct (.named (dataQName dByte) []) (Lower.ctorNameOf idxCons cCons.key)
            [.bind bVar, .bind rVar], eConsB) ]) h r h') :
    (∃ c, fv = .ctor c [] ∧ c.key = cNil.key ∧
      Backward.EvalExprN world d [] locals eNilB h r h') ∨
    (∃ c n a vTl wTl,
      fv = .ctor c [.lit (.nat n), vTl] ∧ c.key = cCons.key ∧ n < natLimit ∧
      h[a]? = some wTl ∧
      TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) vTl wTl ∧
      Backward.EvalExprN world d []
        ((bVar, .field (n : F)) :: (rVar, .ptr (.enum (dataQName dByte)) a) :: locals)
        eConsB h r h') := by
  obtain ⟨vx, _, _, _, evX, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
  obtain ⟨rfl, rfl⟩ := hScr vx _ evX
  have hctor : constructorName [] (.named (dataQName dByte) []) = dataQName dByte := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ :=
    TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
  rw [L.hdata, Option.some.injEq] at hd'; subst hd'
  rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
  · cases hfs
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
    · simp only [World.matchPattern, matchPatternWith, hctor,
        bne_self_eq_false, Bool.false_or, List.length_nil, Bool.or_false] at hm
      split at hm
      · simp at hm
      · simp [matchListWith] at hm; subst hm
        exact Or.inl ⟨c', rfl, hkNil, by simpa using evArm⟩
    · exfalso
      rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hm2
      · exact Blake3Spec.selectArm_nil_inv hsel3
  · cases hfs with
    | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
      cases hTl with
      | @consPtr _ _ _ _ _ addr wTl _ _ hat hTailTVR hNil =>
        cases hNil
        have hHdNat : ∃ n : Nat, n < natLimit ∧ vHd = .lit (.nat n) ∧ wHd = .field (n : F) := by
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hHd
            obtain ⟨n, hlt, rfl, rfl⟩ := TypedBackward.TVR_w8_inv hHd
            exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
          · rw [hNat] at hHd
            obtain ⟨n, _, hlt, rfl, rfl⟩ := TypedBackward.TVR_nat_inv hHd
            exact ⟨n, hlt, rfl, rfl⟩
        obtain ⟨n, hnLt, rfl, rfl⟩ := hHdNat
        rw [L.hTailRep] at hTailTVR
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hctor] at hm1
        · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
          · simp only [World.matchPattern, matchPatternWith, hctor,
              bne_self_eq_false, Bool.false_or, List.length_cons, List.length_nil,
              Bool.or_false] at hm2
            split at hm2
            · simp at hm2
            · simp [matchListWith, matchPatternWith] at hm2; subst hm2
              have hTy : Value.type wTl = .enum (dataQName dByte) := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
                  TypedBackward.TVR_data_noPtr_inv L.hnoPtr hTailTVR
                simp
              rw [hTy] at evArm
              exact Or.inr ⟨c', n, addr, _, _, rfl, hkCons, hnLt, hat, hTailTVR, by simpa using evArm⟩
          · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3
      | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
    | consPtr hp _ _ _ =>
      rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
      · rw [h8] at hp; cases hp
      · rw [hNat] at hp; cases hp

private theorem load_tvrDataByteList_inv {P : Program} {cert : ShapeCert}
    {world : World F} {d : Nat} {locals : Environment F Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    {rVar : String} {addr : Nat} {vTl : Val} {wTl v1 : SourceValue F} {h h1 : Heap F}
    (hlk : locals.find? (·.1 == rVar) = some (rVar, .ptr (.enum (dataQName dByte)) addr))
    (hat : h[addr]? = some wTl)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) vTl wTl)
    (ev : Backward.EvalExprN world d [] locals (.load (.var rVar)) h v1 h1) :
    v1 = wTl ∧ h1 = h := by
  obtain ⟨vp, evR, hget⟩ := Backward.evalExprN_load_inv ev
  obtain ⟨hfr, rfl⟩ := Backward.evalExprN_var_inv evR
  rw [hlk, Option.some.injEq, Prod.mk.injEq] at hfr
  obtain ⟨_, rfl⟩ := hfr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
  simp [loadValue, hat, bind, Except.bind, pure, Except.pure] at hget
  exact ⟨hget.symm, rfl⟩

omit [DecidableEq F] in
private theorem byte_nat_eq_of_field {fc : Gadgets.FieldCompatible F}
    {n : Nat} {b : UInt8} (hn : n < natLimit)
    (heq : (Value.field (n : F) : SourceValue F) = Value.field (b.toNat : F)) :
    n = b.toNat :=
  fc.natCast_inj56 hn (lt_trans b.toNat_lt (by unfold natLimit; omega)) (Value.field.inj heq)

private theorem eval_ixvmDataByteListToStream_of_TVR_N {P : Program} {cert : ShapeCert}
    {world : World F} (fc : Gadgets.FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hNoColFn : Lower.hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc))) :
    ∀ (depth : Nat) {v w r : SourceValue F} {fv : Val} {h h' : Heap F},
      v = w →
      TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) fv w →
      Backward.EvalFnN world depth (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc))
        [v] h r h' →
      Heap.Extends h h' ∧
      ∃ bs : List UInt8, FirByteListVal cNil.key cCons.key bs fv ∧ WitnessIO.ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro v w r fv h h' hvw htvr evN
    subst hvw
    have hplain : Lower.isPlainExpr (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact WitnessIO.isPlainExpr_dataByteListToStreamBody L.toWitnessDesc
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn hplain evN
    have hqD : Lower.qualifyName L.toWitnessDesc.enumName = dataQName dByte := by
      simp only [DataByteListLayout.toWitnessDesc, dataQName, Lower.qualifyName,
        hasDoubleColon_dataName_cb, Bool.false_eq_true, ↓reduceIte]
    have hqSelf : Lower.qualifyName (WitnessIO.dataByteListToStreamName L.toWitnessDesc) =
        qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc) :=
      qualifyName_noCol_cb hNoColFn
    have hqNil : Lower.qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
    have hqCons : Lower.qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
    have hqCons2 : Lower.qualifyName "IxVMIO::stream_cons2" = "IxVMIO::stream_cons2" := rfl
    have hqCons4 : Lower.qualifyName "IxVMIO::stream_cons4" = "IxVMIO::stream_cons4" := rfl
    simp only [WitnessIO.dataByteListToStreamBody, Lower.matchE, Lower.callE, Lower.vE,
      qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyTy,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      hqD, hqSelf, hqNil, hqCons, hqCons2, hqCons4] at body
    rcases match_tvrDataByteList_step L (fun v1 h1 evX => by
        obtain ⟨hf, rfl⟩ := Backward.evalExprN_var_inv evX; simp at hf; exact ⟨hf.symm, rfl⟩)
        htvr body with
      ⟨c0, rfl, hk0, evNil⟩ | ⟨c0, n0, a1, v1, w1, rfl, hk0, hn0, hat1, htvr1, ev1⟩
    · -- 0 bytes
      obtain ⟨_, _, evNilFn⟩ := KernelPrimSpec.evalExprN_call0_inv evNil
      obtain ⟨ext0, hStr0⟩ := WitnessIO.ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
      exact ⟨ext0, [], .nil hk0, hStr0⟩
    · rcases match_tvrDataByteList_step L (fun v' h' evL =>
          load_tvrDataByteList_inv L (by simp) hat1 htvr1 evL) htvr1 ev1 with
        ⟨c1, rfl, hk1, ev1Nil⟩ | ⟨c1, n1, a2, v2, w2, rfl, hk1, hn1, hat2, htvr2, ev2⟩
      · -- 1 byte
        obtain ⟨_, _, _, _, _, _, evB0, evNilCall, evConsFn⟩ := KernelPrimSpec.evalExprN_call2_inv ev1Nil
        obtain ⟨hf0, rfl⟩ := Backward.evalExprN_var_inv evB0; simp at hf0; subst hf0
        obtain ⟨_, _, evNilFn⟩ := KernelPrimSpec.evalExprN_call0_inv evNilCall
        obtain ⟨extNil, hNilStr⟩ := WitnessIO.ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
        obtain ⟨extC, b0, hb0Eq, hStr⟩ := WitnessIO.ixvmIo_stream_cons_sound hix hNilStr evConsFn.toEvalFn
        have hEq0 := byte_nat_eq_of_field (fc := fc) hn0 hb0Eq; subst hEq0
        exact ⟨extNil.trans extC, [b0], .cons hk0 (.nil hk1), hStr⟩
      · rcases match_tvrDataByteList_step L (fun v' h' evL =>
            load_tvrDataByteList_inv L (by simp) hat2 htvr2 evL) htvr2 ev2 with
          ⟨c2, rfl, hk2, ev2Nil⟩ | ⟨c2, n2, a3, v3, w3, rfl, hk2, hn2, hat3, htvr3, ev3⟩
        · -- 2 bytes
          obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evNilCall, evC2Fn⟩ :=
            KernelPrimSpec.evalExprN_call3_inv ev2Nil
          obtain ⟨hf0, rfl⟩ := Backward.evalExprN_var_inv evB0; simp at hf0; subst hf0
          obtain ⟨hf1, rfl⟩ := Backward.evalExprN_var_inv evB1; simp at hf1; subst hf1
          obtain ⟨_, _, evNilFn⟩ := KernelPrimSpec.evalExprN_call0_inv evNilCall
          obtain ⟨extNil, hNilStr⟩ := WitnessIO.ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
          obtain ⟨extC2, b0, b1, hb0Eq, hb1Eq, hStr⟩ :=
            WitnessIO.ixvmIo_stream_cons2_sound hix hNilStr evC2Fn.toEvalFn
          have hEq0 := byte_nat_eq_of_field (fc := fc) hn0 hb0Eq; subst hEq0
          have hEq1 := byte_nat_eq_of_field (fc := fc) hn1 hb1Eq; subst hEq1
          exact ⟨extNil.trans extC2, [b0, b1], .cons hk0 (.cons hk1 (.nil hk2)), hStr⟩
        · rcases match_tvrDataByteList_step L (fun v' h' evL =>
              load_tvrDataByteList_inv L (by simp) hat3 htvr3 evL) htvr3 ev3 with
            ⟨c3, rfl, hk3, ev3Nil⟩ | ⟨c3, n3, a4, v4, w4, rfl, hk3, hn3, hat4, htvr4, ev4⟩
          · -- 3 bytes
            obtain ⟨_, _, _, _, _, _, _, _, evB0, evB1, evC1Call, evC2Fn⟩ :=
              KernelPrimSpec.evalExprN_call3_inv ev3Nil
            obtain ⟨hf0, rfl⟩ := Backward.evalExprN_var_inv evB0; simp at hf0; subst hf0
            obtain ⟨hf1, rfl⟩ := Backward.evalExprN_var_inv evB1; simp at hf1; subst hf1
            obtain ⟨_, _, _, _, _, _, evB2, evNilCall, evC1Fn⟩ :=
              KernelPrimSpec.evalExprN_call2_inv evC1Call
            obtain ⟨hf2, rfl⟩ := Backward.evalExprN_var_inv evB2; simp at hf2; subst hf2
            obtain ⟨_, _, evNilFn⟩ := KernelPrimSpec.evalExprN_call0_inv evNilCall
            obtain ⟨extNil, hNilStr⟩ := WitnessIO.ixvmIo_stream_nil_sound hix evNilFn.toEvalFn
            obtain ⟨extC1, b2, hb2Eq, hStr1⟩ :=
              WitnessIO.ixvmIo_stream_cons_sound hix hNilStr evC1Fn.toEvalFn
            obtain ⟨extC2, b0, b1, hb0Eq, hb1Eq, hStr2⟩ :=
              WitnessIO.ixvmIo_stream_cons2_sound hix hStr1 evC2Fn.toEvalFn
            have hEq0 := byte_nat_eq_of_field (fc := fc) hn0 hb0Eq; subst hEq0
            have hEq1 := byte_nat_eq_of_field (fc := fc) hn1 hb1Eq; subst hEq1
            have hEq2 := byte_nat_eq_of_field (fc := fc) hn2 hb2Eq; subst hEq2
            exact ⟨(extNil.trans extC1).trans extC2, [b0, b1, b2],
              .cons hk0 (.cons hk1 (.cons hk2 (.nil hk3))), hStr2⟩
          · -- 4+ bytes (recursive call)
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, evB0, evB1, evB2, evB3, evRecCall, evC4Fn⟩ :=
              evalExprN_call5_inv_cb ev4
            obtain ⟨hf0, rfl⟩ := Backward.evalExprN_var_inv evB0; simp at hf0; subst hf0
            obtain ⟨hf1, rfl⟩ := Backward.evalExprN_var_inv evB1; simp at hf1; subst hf1
            obtain ⟨hf2, rfl⟩ := Backward.evalExprN_var_inv evB2; simp at hf2; subst hf2
            obtain ⟨hf3, rfl⟩ := Backward.evalExprN_var_inv evB3; simp at hf3; subst hf3
            obtain ⟨dRec, vRest, _, hltRec, evLoad4, calRec⟩ :=
              KernelPrimSpec.evalExprN_call1_inv evRecCall
            obtain ⟨rfl, rfl⟩ := load_tvrDataByteList_inv L (by simp) hat4 htvr4 evLoad4
            obtain ⟨extRec, restBs, hFirRest, hStrRest⟩ := ih dRec hltRec rfl htvr4 calRec
            obtain ⟨extC4, b0, b1, b2, b3, hb0Eq, hb1Eq, hb2Eq, hb3Eq, hStr⟩ :=
              WitnessIO.ixvmIo_stream_cons4_sound hix hStrRest evC4Fn.toEvalFn
            have hEq0 := byte_nat_eq_of_field (fc := fc) hn0 hb0Eq; subst hEq0
            have hEq1 := byte_nat_eq_of_field (fc := fc) hn1 hb1Eq; subst hEq1
            have hEq2 := byte_nat_eq_of_field (fc := fc) hn2 hb2Eq; subst hEq2
            have hEq3 := byte_nat_eq_of_field (fc := fc) hn3 hb3Eq; subst hEq3
            exact ⟨extRec.trans extC4, b0 :: b1 :: b2 :: b3 :: restBs,
              .cons hk0 (.cons hk1 (.cons hk2 (.cons hk3 hFirRest))), hStr⟩

/-- **General `StreamInBridge.ofWitnessIO`** for ANY monomorphic `DataByteListLayout`
(both `.w8` and `.nat` head representations, including `IxCCAiur.IxVM.Wire.ByteList`),
using the verified 4-byte unrolled `WitnessIO.dataByteListToStreamFn` (`_ixvm_<D>_to_stream`). -/
def StreamInBridge.ofWitnessIO {P : Program} {cert : ShapeCert} {world : World F}
    (fc : Gadgets.FieldCompatible F) (hix : WitnessIO.IxVMIOWorld world)
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hNoColFn : Lower.hasDoubleColon (WitnessIO.dataByteListToStreamName L.toWitnessDesc).toList = false)
    (hfn : WorldHasFn world (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) ["xs"]
      (qualifyExprF F (WitnessIO.dataByteListToStreamBody L.toWitnessDesc))) :
    StreamInBridge P cert world (.data dByte) where
  firBytes := fun v bs => FirByteListVal cNil.key cCons.key bs v
  unwrapExpr := fun nm =>
    .call (qualified (WitnessIO.dataByteListToStreamName L.toWitnessDesc)) (some []) [.var nm]
  isPlain_unwrap := fun _ => by simp [Lower.isPlainExpr, Lower.isPlainList]
  eval_unwrap := fun _ _ _ _ _ _ _ hlk htvr ev => by
    obtain ⟨va, _, evA, evCal⟩ := evalExpr_call1_inv_cb ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq_cb hlk evA
    obtain ⟨depth, evN⟩ := Backward.EvalFnN.ofEvalFn evCal
    exact eval_ixvmDataByteListToStream_of_TVR_N fc hix L hNoColFn hfn depth rfl htvr evN

end WitnessIOStreamIn

/-! ## Section 2: Pure Lean ↔ Chip-Model Exact Equivalences (All 9 Stage B Ops) -/

section PureModelEquivalencesStageB

private theorem wordBytes_toList_cb (w : UInt32) :
    (Blake3.Pure.wordBytes w).toList =
      [ (Blake3.Pure.wordBytes w)[0], (Blake3.Pure.wordBytes w)[1]
      , (Blake3.Pure.wordBytes w)[2], (Blake3.Pure.wordBytes w)[3] ] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 4 := by simpa using hi1
  interval_cases i <;> rfl

private theorem wordBytes_sum_eq_cb (w : UInt32) :
    (Blake3.Pure.wordBytes w)[0].toNat +
      256 * ((Blake3.Pure.wordBytes w)[1].toNat +
        256 * ((Blake3.Pure.wordBytes w)[2].toNat +
          256 * (Blake3.Pure.wordBytes w)[3].toNat)) = w.toNat := by
  have h := congrArg UInt32.toNat (Aiur.Library.Blake3.wordOfBytes_wordBytes w)
  simp only [Aiur.Library.Blake3.wordOfBytes_toNat, Aiur.Library.U32.pack] at h
  omega

/-- Helper: `encodeU32LE` of a `UInt32` equals `(Blake3.Pure.wordBytes w).toList`. -/
theorem encodeU32LE_eq_wordBytes (w : UInt32) :
    encodeU32LE w.toNat = (Blake3.Pure.wordBytes w).toList := by
  rw [wordBytes_toList_cb, encodeU32LE]
  have hsum := wordBytes_sum_eq_cb w
  have h0 := (Blake3.Pure.wordBytes w)[0].toNat_lt
  have h1 := (Blake3.Pure.wordBytes w)[1].toNat_lt
  have h2 := (Blake3.Pure.wordBytes w)[2].toNat_lt
  have h3 := (Blake3.Pure.wordBytes w)[3].toNat_lt
  have hb : ∀ x : UInt8, UInt8.ofNat x.toNat = x := fun x =>
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
      (by rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt x.toNat_lt]))
  have e0 : w.toNat % 256 = (Blake3.Pure.wordBytes w)[0].toNat := by omega
  have e1 : (w.toNat / 256) % 256 = (Blake3.Pure.wordBytes w)[1].toNat := by omega
  have e2 : (w.toNat / 65536) % 256 = (Blake3.Pure.wordBytes w)[2].toNat := by omega
  have e3 : (w.toNat / 16777216) % 256 = (Blake3.Pure.wordBytes w)[3].toNat := by omega
  rw [e0, e1, e2, e3, hb, hb, hb, hb]

/-- Helper: `(Blake3.Pure.cvBytes ws).toList` equals the concatenation of the 8 LE words. -/
theorem cvBytes_toList_eq_encodeU32LE (ws : Blake3.Pure.CV) :
    (Blake3.Pure.cvBytes ws).toList =
      encodeU32LE ws[0].toNat ++ encodeU32LE ws[1].toNat ++
      encodeU32LE ws[2].toNat ++ encodeU32LE ws[3].toNat ++
      encodeU32LE ws[4].toNat ++ encodeU32LE ws[5].toNat ++
      encodeU32LE ws[6].toNat ++ encodeU32LE ws[7].toNat := by
  rw [encodeU32LE_eq_wordBytes, encodeU32LE_eq_wordBytes, encodeU32LE_eq_wordBytes,
      encodeU32LE_eq_wordBytes, encodeU32LE_eq_wordBytes, encodeU32LE_eq_wordBytes,
      encodeU32LE_eq_wordBytes, encodeU32LE_eq_wordBytes]
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 32 := by simpa using hi1
  simp only [wordBytes_toList_cb, List.cons_append, List.nil_append, Vector.getElem_toList,
    Blake3.Pure.cvBytes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

/-- **Stage B Pure Equivalence 1 (`ixvm.bytes.digest_to_stream`):**
`Wire.digestWordsToByteList (digestWordsOfCV ws)` equals `byteListOfUInt8List (cvBytes ws).toList`. -/
theorem digestWordsToByteList_eq_cvBytes (ws : Blake3.Pure.CV) :
    digestWordsToByteList (digestWordsOfCV ws) =
      byteListOfUInt8List (Blake3.Pure.cvBytes ws).toList :=
  CertifiedBindings23.digestWordsToByteList_ofCV ws

/-- **Stage B Pure Equivalence 2 (`ixvm.bytes.prepend_digest`):**
`Wire.prependDigestWords (digestWordsOfCV ws)` prepends `(cvBytes ws).toList` onto `tailBs`. -/
theorem prependDigestWords_eq_cvBytes (ws : Blake3.Pure.CV) (tailBs : List UInt8) :
    prependDigestWords (digestWordsOfCV ws) (byteListOfUInt8List tailBs) =
      byteListOfUInt8List ((Blake3.Pure.cvBytes ws).toList ++ tailBs) :=
  CertifiedBindings23.prependDigestWords_ofCV ws tailBs

/-- **Stage B Pure Equivalence 3 (`ixvm.codec.write_u32_le`):**
`Wire.prependWordLE w` prepends `CodecPrimSpec.encodeU32LE w` onto `tailBs` (for all `w : Nat`). -/
theorem prependWordLE_eq_encodeU32LE (w : Nat) (tailBs : List UInt8) :
    prependWordLE w (byteListOfUInt8List tailBs) =
      byteListOfUInt8List (encodeU32LE w ++ tailBs) := by
  have hb : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt x (by decide))]
  have hd1 : (w / 256) / 256 = w / 65536 := by rw [Nat.div_div_eq_div_mul]
  have hd2 : (w / 65536) / 256 = w / 16777216 := by rw [Nat.div_div_eq_div_mul]
  unfold prependWordLE splitWord4 encodeU32LE
  simp only [List.cons_append, List.nil_append, byteListOfUInt8List, hb,
    show Nat.mod w 256 = w % 256 from rfl,
    show Nat.div w 256 = w / 256 from rfl,
    show ∀ a, Nat.mod a 256 = a % 256 from fun _ => rfl,
    show ∀ a, Nat.div a 256 = a / 256 from fun _ => rfl,
    hd1, hd2]

private theorem popWordLE_ofUInt8List_4 (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    popWordLE (byteListOfUInt8List (b0 :: b1 :: b2 :: b3 :: rest)) =
      { ok := true, word := packU32LE b0 b1 b2 b3, rest := byteListOfUInt8List rest } := by
  simp only [byteListOfUInt8List, popWordLE, packWordLE, packU32LE]
  congr 1
  omega

private theorem popWordLE_ofUInt8List_short {bs : List UInt8} (h : bs.length < 4) :
    popWordLE (byteListOfUInt8List bs) =
      { ok := false, word := 0, rest := byteListOfUInt8List bs } := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [List.length_cons] at h; omega

private theorem parseAddrWords_fail_of_short {bs : List UInt8} (h : bs.length < 32) :
    parseAddrWords (byteListOfUInt8List bs) =
      { ok := false, addr := zeroDigestWords, rest := byteListOfUInt8List bs } := by
  have hpop : ∀ (xs : List UInt8),
      (xs.length < 4 ∧ popWordLE (byteListOfUInt8List xs) =
        { ok := false, word := 0, rest := byteListOfUInt8List xs }) ∨
      (∃ b0 b1 b2 b3 rest, xs = b0 :: b1 :: b2 :: b3 :: rest ∧
        popWordLE (byteListOfUInt8List xs) =
          { ok := true, word := packU32LE b0 b1 b2 b3, rest := byteListOfUInt8List rest }) := by
    intro xs
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inr ⟨b0, b1, b2, b3, rest, rfl, popWordLE_ofUInt8List_4 b0 b1 b2 b3 rest⟩
  unfold parseAddrWords
  dsimp only
  rcases hpop bs with ⟨_, hp0⟩ | ⟨_, _, _, _, r1, rfl, hp0⟩
  · rw [hp0]; dsimp only; rw [hp0, hp0, hp0, hp0, hp0, hp0, hp0]
  · rw [hp0]; dsimp only
    rcases hpop r1 with ⟨_, hp1⟩ | ⟨_, _, _, _, r2, rfl, hp1⟩
    · rw [hp1]; dsimp only; rw [hp1, hp1, hp1, hp1, hp1, hp1]
    · rw [hp1]; dsimp only
      rcases hpop r2 with ⟨_, hp2⟩ | ⟨_, _, _, _, r3, rfl, hp2⟩
      · rw [hp2]; dsimp only; rw [hp2, hp2, hp2, hp2, hp2]
      · rw [hp2]; dsimp only
        rcases hpop r3 with ⟨_, hp3⟩ | ⟨_, _, _, _, r4, rfl, hp3⟩
        · rw [hp3]; dsimp only; rw [hp3, hp3, hp3, hp3]
        · rw [hp3]; dsimp only
          rcases hpop r4 with ⟨_, hp4⟩ | ⟨_, _, _, _, r5, rfl, hp4⟩
          · rw [hp4]; dsimp only; rw [hp4, hp4, hp4]
          · rw [hp4]; dsimp only
            rcases hpop r5 with ⟨_, hp5⟩ | ⟨_, _, _, _, r6, rfl, hp5⟩
            · rw [hp5]; dsimp only; rw [hp5, hp5]
            · rw [hp5]; dsimp only
              rcases hpop r6 with ⟨_, hp6⟩ | ⟨_, _, _, _, r7, rfl, hp6⟩
              · rw [hp6]; dsimp only; rw [hp6]
              · rw [hp6]; dsimp only
                rcases hpop r7 with ⟨_, hp7⟩ | ⟨_, _, _, _, r8, rfl, hp7⟩
                · rw [hp7]
                · simp only [List.length_cons] at h; omega

/-- **Stage B Pure Equivalence 4 (`ixvm.codec.read_addr32`):**
`Wire.parseAddrWords` matches `CodecPrimSpec.decodeAddr32` identically on ALL inputs
(both `some` and `none`). -/
theorem parseAddrWords_eq_decodeAddr32 (bs : List UInt8) :
    parseAddrWords (byteListOfUInt8List bs) =
      match decodeAddr32 bs with
      | some (ws, restBs) =>
        { ok := true
          addr := { w0 := ws.getD 0 0, w1 := ws.getD 1 0, w2 := ws.getD 2 0, w3 := ws.getD 3 0,
                    w4 := ws.getD 4 0, w5 := ws.getD 5 0, w6 := ws.getD 6 0, w7 := ws.getD 7 0 }
          rest := byteListOfUInt8List restBs }
      | none =>
        { ok := false, addr := zeroDigestWords, rest := byteListOfUInt8List bs } := by
  by_cases hlen : bs.length < 32
  · have hnone : decodeAddr32 bs = none := by
      cases hdec : decodeAddr32 bs with
      | none => rfl
      | some p =>
        unfold decodeAddr32 at hdec
        split at hdec
        · simp only [List.length_cons] at hlen; omega
        · cases hdec
    rw [hnone, parseAddrWords_fail_of_short hlen]
  · have hge : 32 ≤ bs.length := Nat.le_of_not_lt hlen
    -- Unpack all 32 bytes directly via pattern matching
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
      _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
      _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
      _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp only [List.length_nil, List.length_cons] at hge; omega)
    unfold decodeAddr32 parseAddrWords
    dsimp only
    rw [popWordLE_ofUInt8List_4 b0 b1 b2 b3,
        popWordLE_ofUInt8List_4 b4 b5 b6 b7,
        popWordLE_ofUInt8List_4 b8 b9 b10 b11,
        popWordLE_ofUInt8List_4 b12 b13 b14 b15,
        popWordLE_ofUInt8List_4 b16 b17 b18 b19,
        popWordLE_ofUInt8List_4 b20 b21 b22 b23,
        popWordLE_ofUInt8List_4 b24 b25 b26 b27,
        popWordLE_ofUInt8List_4 b28 b29 b30 b31]
    rfl

private theorem byteListRevAppend_ofUInt8List (xs acc : List UInt8) :
    byteListRevAppend (byteListOfUInt8List xs) (byteListOfUInt8List acc) =
      byteListOfUInt8List (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [byteListOfUInt8List, byteListRevAppend, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (b :: acc)

private theorem byteListReverse_ofUInt8List (xs : List UInt8) :
    byteListReverse (byteListOfUInt8List xs) = byteListOfUInt8List xs.reverse := by
  simpa [byteListReverse, byteListOfUInt8List] using byteListRevAppend_ofUInt8List xs []

private theorem parseBytesNAux_ofUInt8List : ∀ (n : Nat) (acc bs : List UInt8),
    parseBytesNAux (byteListOfUInt8List acc) n (byteListOfUInt8List bs) =
      if n ≤ bs.length then
        { ok := true
          bytes := byteListOfUInt8List (acc.reverse ++ bs.take n)
          rest := byteListOfUInt8List (bs.drop n) }
      else
        { ok := false, bytes := .nil, rest := .nil }
  | 0, acc, bs => by
    simp [parseBytesNAux, byteListReverse_ofUInt8List]
  | n + 1, acc, [] => by
    simp [parseBytesNAux, byteListOfUInt8List]
  | n + 1, acc, b :: rest => by
    simp only [byteListOfUInt8List, parseBytesNAux]
    have ih := parseBytesNAux_ofUInt8List n (b :: acc) rest
    simpa [byteListOfUInt8List, List.reverse_cons, List.append_assoc,
      List.length_cons, Nat.succ_le_succ_iff] using ih

/-- **Stage B Pure Equivalence 5 (`ixvm.codec.read_bytes_slice`):**
`Wire.parseBytesN` matches `CodecPrimSpec.takeBytesSlice` identically on ALL inputs
(both `some` and `none`). -/
theorem parseBytesN_eq_takeBytesSlice (n : Nat) (bs : List UInt8) :
    parseBytesN n (byteListOfUInt8List bs) =
      match takeBytesSlice n bs with
      | some (slBs, restBs) =>
        { ok := true, bytes := byteListOfUInt8List slBs, rest := byteListOfUInt8List restBs }
      | none =>
        { ok := false, bytes := .nil, rest := byteListOfUInt8List bs } := by
  unfold parseBytesN takeBytesSlice
  have haux := parseBytesNAux_ofUInt8List n [] bs
  simp only [byteListOfUInt8List, List.reverse_nil, List.nil_append] at haux
  rw [haux]
  split <;> rfl

private theorem skipBytesNAux_ofUInt8List : ∀ (n : Nat) (bs : List UInt8),
    skipBytesNAux n (byteListOfUInt8List bs) =
      if n ≤ bs.length then
        { ok := true, rest := byteListOfUInt8List (bs.drop n) }
      else
        { ok := false, rest := .nil }
  | 0, bs => by simp [skipBytesNAux]
  | n + 1, [] => by simp [skipBytesNAux, byteListOfUInt8List]
  | n + 1, b :: rest => by
    simp only [byteListOfUInt8List, skipBytesNAux]
    have ih := skipBytesNAux_ofUInt8List n rest
    simpa [List.length_cons, Nat.succ_le_succ_iff] using ih

/-- **Stage B Pure Equivalence 6 (`ixvm.codec.skip_bytes_n`):**
`Wire.skipBytesN` matches `CodecPrimSpec.skipBytesN` identically on ALL inputs
(both `some` and `none`). -/
theorem skipBytesN_eq_spec (n : Nat) (bs : List UInt8) :
    IxCCAiur.IxVM.Wire.skipBytesN n (byteListOfUInt8List bs) =
      match CodecPrimSpec.skipBytesN n bs with
      | some restBs => { ok := true, rest := byteListOfUInt8List restBs }
      | none => { ok := false, rest := byteListOfUInt8List bs } := by
  unfold IxCCAiur.IxVM.Wire.skipBytesN CodecPrimSpec.skipBytesN
  rw [skipBytesNAux_ofUInt8List]
  split <;> rfl

private theorem decodeU64LE_2 (b0 b1 : UInt8) (rest : List UInt8) :
    decodeU64LE 2 (b0 :: b1 :: rest) = some (packLE [b0, b1], rest) := rfl

private theorem decodeU64LE_3 (b0 b1 b2 : UInt8) (rest : List UInt8) :
    decodeU64LE 3 (b0 :: b1 :: b2 :: rest) = some (packLE [b0, b1, b2], rest) := rfl

private theorem decodeU64LE_4 (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    decodeU64LE 4 (b0 :: b1 :: b2 :: b3 :: rest) = some (packLE [b0, b1, b2, b3], rest) := rfl

private theorem decodeU64LE_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) :
    decodeU64LE 8 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
      some (packLE [b0, b1, b2, b3, b4, b5, b6, b7], rest) := rfl

private theorem split4_bytes (bs : List UInt8) :
    bs.length < 4 ∨ ∃ b0 b1 b2 b3 rest, bs = b0 :: b1 :: b2 :: b3 :: rest := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inr ⟨b0, b1, b2, b3, rest, rfl⟩

private theorem decodeU64LE_4_short {bs : List UInt8} (h : bs.length < 4) :
    decodeU64LE 4 bs = none := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
  all_goals first | rfl | (simp only [List.length_cons] at h; omega)

private theorem decodeU64LE_8_short {bs : List UInt8} (h : bs.length < 8) :
    decodeU64LE 8 bs = none := by
  rcases split4_bytes bs with h4 | ⟨b0, b1, b2, b3, rest4, rfl⟩
  · rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    all_goals first | rfl | (simp only [List.length_cons] at h4; omega)
  · rcases rest4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    all_goals first | rfl | (simp only [List.length_cons] at h; omega)

private theorem decodeU64LE_lt_u32 {k : Nat} (hk : k = 2 ∨ k = 3 ∨ k = 4)
    {bs : List UInt8} {x : Nat} {rest : List UInt8} (h : decodeU64LE k bs = some (x, rest)) :
    x < 4294967296 := by
  rcases hk with rfl | rfl | rfl
  · rcases bs with _ | ⟨b0, _ | ⟨b1, r⟩⟩
    · cases h
    · cases h
    · rw [decodeU64LE_2] at h; injection h with h'; injection h' with hx _
      have := b0.toNat_lt; have := b1.toNat_lt; rw [← hx, CodecPrimSpec.packLE_2]; omega
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, r⟩⟩⟩
    · cases h
    · cases h
    · cases h
    · rw [decodeU64LE_3] at h; injection h with h'; injection h' with hx _
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; rw [← hx, CodecPrimSpec.packLE_3]; omega
  · rcases split4_bytes bs with h4 | ⟨b0, b1, b2, b3, r, rfl⟩
    · rw [decodeU64LE_4_short h4] at h; cases h
    · rw [decodeU64LE_4] at h; injection h with h'; injection h' with hx _
      rw [← hx, CodecPrimSpec.packLE_4]; exact CodecPrimSpec.packU32LE_lt b0 b1 b2 b3

private theorem popWordLE_ofUInt8List (bs : List UInt8) :
    popWordLE (byteListOfUInt8List bs) =
      match decodeU64LE 4 bs with
      | some (w, rest) => { ok := true, word := w, rest := byteListOfUInt8List rest }
      | none => { ok := false, word := 0, rest := byteListOfUInt8List bs } := by
  rcases split4_bytes bs with h4 | ⟨b0, b1, b2, b3, rest, rfl⟩
  · rw [decodeU64LE_4_short h4]
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    all_goals first | rfl | (simp only [List.length_cons] at h4; omega)
  · rw [popWordLE_ofUInt8List_4, decodeU64LE_4, CodecPrimSpec.packLE_4]

private theorem decodeU64LE_8_eq_two4 (bs : List UInt8) :
    decodeU64LE 8 bs =
      match decodeU64LE 4 bs with
      | none => none
      | some (lo, r4) =>
        match decodeU64LE 4 r4 with
        | none => none
        | some (hi, r8) => some (lo + 4294967296 * hi, r8) := by
  rcases split4_bytes bs with h4 | ⟨b0, b1, b2, b3, r4, rfl⟩
  · rw [decodeU64LE_4_short h4, decodeU64LE_8_short (by omega)]
  · rw [decodeU64LE_4]
    dsimp only
    rcases split4_bytes r4 with h4' | ⟨b4, b5, b6, b7, r8, rfl⟩
    · rw [decodeU64LE_4_short h4', decodeU64LE_8_short (by simp only [List.length_cons]; omega)]
    · rw [decodeU64LE_4, decodeU64LE_8]
      dsimp only
      congr 1; congr 1
      rw [CodecPrimSpec.packLE_8, CodecPrimSpec.packLE_4, CodecPrimSpec.packLE_4]
      unfold packU32LE natLimit; omega

private theorem parseU32TrimmedLE_2 (bs : List UInt8) :
    parseU32TrimmedLE 2 (byteListOfUInt8List bs) =
      match decodeU64LE 2 bs with
      | some (x, rest) => { ok := true, val := x, rest := byteListOfUInt8List rest }
      | none => { ok := false, val := 0, rest := byteListOfUInt8List bs } := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · rfl
  · rfl
  · simp [parseU32TrimmedLE, decodeU64LE_2, CodecPrimSpec.packLE_2, byteListOfUInt8List]

private theorem parseU32TrimmedLE_3 (bs : List UInt8) :
    parseU32TrimmedLE 3 (byteListOfUInt8List bs) =
      match decodeU64LE 3 bs with
      | some (x, rest) => { ok := true, val := x, rest := byteListOfUInt8List rest }
      | none => { ok := false, val := 0, rest := byteListOfUInt8List bs } := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only [parseU32TrimmedLE, decodeU64LE_3, CodecPrimSpec.packLE_3, byteListOfUInt8List]
    congr 1; omega

private theorem parseU32TrimmedLE_4 (bs : List UInt8) :
    parseU32TrimmedLE 4 (byteListOfUInt8List bs) =
      match decodeU64LE 4 bs with
      | some (x, rest) => { ok := true, val := x, rest := byteListOfUInt8List rest }
      | none => { ok := false, val := 0, rest := byteListOfUInt8List bs } := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [parseU32TrimmedLE, decodeU64LE_4, CodecPrimSpec.packLE_4, packWordLE, packU32LE, byteListOfUInt8List]
    congr 1; omega

private theorem addU64Split_eq (offHi offLo hi32 lo32 : Nat)
    (hoffLo : offLo < 4294967296) (hlo32 : lo32 < 4294967296) :
    addU64Split offHi offLo hi32 lo32 =
      if offHi + hi32 + (offLo + lo32) / 4294967296 < 4294967296 then
        { ok := true, hi := offHi + hi32 + (offLo + lo32) / 4294967296, lo := (offLo + lo32) % 4294967296 }
      else { ok := false, hi := 0, lo := 0 } := by
  dsimp only [addU64Split, two32]
  by_cases hlt : offLo + lo32 < 4294967296
  · simp only [hlt, ↓reduceIte, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_zero]
    rfl
  · have hdiv : (offLo + lo32) / 4294967296 = 1 := by omega
    have hmod : (offLo + lo32) % 4294967296 = offLo + lo32 - 4294967296 := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod]
    rfl

private theorem addU64Split_of_lt {offHi offLo hi32 lo32 : Nat}
    (hoffLo : offLo < 4294967296) (hlo32 : lo32 < 4294967296)
    (h : offHi + hi32 + (offLo + lo32) / 4294967296 < 4294967296) :
    addU64Split offHi offLo hi32 lo32 =
      { ok := true, hi := offHi + hi32 + (offLo + lo32) / 4294967296, lo := (offLo + lo32) % 4294967296 } := by
  rw [addU64Split_eq _ _ _ _ hoffLo hlo32]; simp only [h, ↓reduceIte]

private theorem addU64Split_of_ge {offHi offLo hi32 lo32 : Nat}
    (hoffLo : offLo < 4294967296) (hlo32 : lo32 < 4294967296)
    (h : ¬(offHi + hi32 + (offLo + lo32) / 4294967296 < 4294967296)) :
    addU64Split offHi offLo hi32 lo32 = { ok := false, hi := 0, lo := 0 } := by
  rw [addU64Split_eq _ _ _ _ hoffLo hlo32]; simp only [h, ↓reduceIte]

private theorem parseTagNWide_3 (flag r2 r3 r4 r5Lo : Nat) (s : ByteList) :
    parseTagNWide flag 3 r2 r3 r4 r5Lo s =
      let pLo := popWordLE s
      match pLo.ok with
      | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s }
      | true =>
        let pHi := popWordLE pLo.rest
        match pHi.ok with
        | true =>
          let r := addU64Split 1 r5Lo pHi.word pLo.word
          { ok := r.ok, flag := flag, lo32 := r.lo, hi32 := r.hi, rest := pHi.rest }
        | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := s } := rfl

private theorem decodeTagNWide_3 (h : Nat) (bs : List UInt8) :
    decodeTagNWide 3 h bs =
      match decodeU64LE 8 bs with
      | some (x, rest) =>
        let v := tagR5 h + x
        if v < u64Limit then some (v, rest) else none
      | none => none := rfl

private theorem parseTagNWide_0_eq {flag h r2 r3 r4 r5Lo : Nat}
    (hr2 : r2 = tagR2 h) (hr2Lt : r2 < 4294967296) (bs : List UInt8) (orig : ByteList) :
    (match (parseTagNWide flag 0 r2 r3 r4 r5Lo (byteListOfUInt8List bs)).ok with
     | true => parseTagNWide flag 0 r2 r3 r4 r5Lo (byteListOfUInt8List bs)
     | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig }) =
    match decodeTagNWide 0 h bs with
    | some (val, restBs) =>
      { ok := true, flag := flag, lo32 := val % 4294967296, hi32 := val / 4294967296,
        rest := byteListOfUInt8List restBs }
    | none => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig } := by
  dsimp only [parseTagNWide, decodeTagNWide]
  rw [parseU32TrimmedLE_2]
  cases hx : decodeU64LE 2 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨x, restBs⟩
    have hxLt := decodeU64LE_lt_u32 (Or.inl rfl) hx
    dsimp only
    have hhi : 0 + 0 + (tagR2 h + x) / 4294967296 < 4294967296 := by omega
    rw [hr2, addU64Split_of_lt (hr2 ▸ hr2Lt) hxLt hhi]
    simp only [Nat.zero_add, Option.map_some]

private theorem parseTagNWide_1_eq {flag h r2 r3 r4 r5Lo : Nat}
    (hr3 : r3 = tagR3 h) (hr3Lt : r3 < 4294967296) (bs : List UInt8) (orig : ByteList) :
    (match (parseTagNWide flag 1 r2 r3 r4 r5Lo (byteListOfUInt8List bs)).ok with
     | true => parseTagNWide flag 1 r2 r3 r4 r5Lo (byteListOfUInt8List bs)
     | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig }) =
    match decodeTagNWide 1 h bs with
    | some (val, restBs) =>
      { ok := true, flag := flag, lo32 := val % 4294967296, hi32 := val / 4294967296,
        rest := byteListOfUInt8List restBs }
    | none => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig } := by
  dsimp only [parseTagNWide, decodeTagNWide]
  rw [parseU32TrimmedLE_3]
  cases hx : decodeU64LE 3 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨x, restBs⟩
    have hxLt := decodeU64LE_lt_u32 (Or.inr (Or.inl rfl)) hx
    dsimp only
    have hhi : 0 + 0 + (tagR3 h + x) / 4294967296 < 4294967296 := by omega
    rw [hr3, addU64Split_of_lt (hr3 ▸ hr3Lt) hxLt hhi]
    simp only [Nat.zero_add, Option.map_some]

private theorem parseTagNWide_2_eq {flag h r2 r3 r4 r5Lo : Nat}
    (hr4 : r4 = tagR4 h) (hr4Lt : r4 < 4294967296) (bs : List UInt8) (orig : ByteList) :
    (match (parseTagNWide flag 2 r2 r3 r4 r5Lo (byteListOfUInt8List bs)).ok with
     | true => parseTagNWide flag 2 r2 r3 r4 r5Lo (byteListOfUInt8List bs)
     | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig }) =
    match decodeTagNWide 2 h bs with
    | some (val, restBs) =>
      { ok := true, flag := flag, lo32 := val % 4294967296, hi32 := val / 4294967296,
        rest := byteListOfUInt8List restBs }
    | none => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig } := by
  dsimp only [parseTagNWide, decodeTagNWide]
  rw [parseU32TrimmedLE_4]
  cases hx : decodeU64LE 4 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨x, restBs⟩
    have hxLt := decodeU64LE_lt_u32 (Or.inr (Or.inr rfl)) hx
    dsimp only
    have hhi : 0 + 0 + (tagR4 h + x) / 4294967296 < 4294967296 := by omega
    rw [hr4, addU64Split_of_lt (hr4 ▸ hr4Lt) hxLt hhi]
    simp only [Nat.zero_add, Option.map_some]

private theorem parseTagNWide_3_step (flag r2 r3 r4 r5Lo lo hi : Nat) (s r4bs r8bs : ByteList)
    (hpLo : popWordLE s = { ok := true, word := lo, rest := r4bs })
    (hpHi : popWordLE r4bs = { ok := true, word := hi, rest := r8bs }) :
    parseTagNWide flag 3 r2 r3 r4 r5Lo s =
      let r := addU64Split 1 r5Lo hi lo
      { ok := r.ok, flag := flag, lo32 := r.lo, hi32 := r.hi, rest := r8bs } := by
  rw [parseTagNWide_3, hpLo]
  dsimp only
  rw [hpHi]

private theorem decodeTagNWide_3_of_two4 (h lo hi : Nat) (bs r4bs r8bs : List UInt8)
    (hLo : decodeU64LE 4 bs = some (lo, r4bs))
    (hHi : decodeU64LE 4 r4bs = some (hi, r8bs)) :
    decodeTagNWide 3 h bs =
      if tagR5 h + (lo + 4294967296 * hi) < u64Limit then
        some (tagR5 h + (lo + 4294967296 * hi), r8bs)
      else none := by
  rw [decodeTagNWide_3, decodeU64LE_8_eq_two4, hLo]
  dsimp only
  rw [hHi]

private theorem parseTagNWide_3_ok {flag h r2 r3 r4 r5Lo : Nat}
    (hr5 : 4294967296 + r5Lo = tagR5 h) (hr5LoLt : r5Lo < 4294967296) (bs : List UInt8) :
    match decodeTagNWide 3 h bs with
    | some (val, restBs) =>
      parseTagNWide flag 3 r2 r3 r4 r5Lo (byteListOfUInt8List bs) =
        { ok := true, flag := flag, lo32 := val % 4294967296, hi32 := val / 4294967296,
          rest := byteListOfUInt8List restBs }
    | none =>
      (parseTagNWide flag 3 r2 r3 r4 r5Lo (byteListOfUInt8List bs)).ok = false := by
  cases hLo : decodeU64LE 4 bs with
  | none =>
    have hdec : decodeTagNWide 3 h bs = none := by rw [decodeTagNWide_3, decodeU64LE_8_eq_two4, hLo]
    have hpLo : popWordLE (byteListOfUInt8List bs) = { ok := false, word := 0, rest := byteListOfUInt8List bs } := by
      rw [popWordLE_ofUInt8List, hLo]
    rw [hdec, parseTagNWide_3, hpLo]
  | some pLo =>
    rcases pLo with ⟨lo, r4bs⟩
    have hloLt := decodeU64LE_lt_u32 (Or.inr (Or.inr rfl)) hLo
    have hpLo : popWordLE (byteListOfUInt8List bs) = { ok := true, word := lo, rest := byteListOfUInt8List r4bs } := by
      rw [popWordLE_ofUInt8List, hLo]
    cases hHi : decodeU64LE 4 r4bs with
    | none =>
      have hdec : decodeTagNWide 3 h bs = none := by
        rw [decodeTagNWide_3, decodeU64LE_8_eq_two4, hLo]; dsimp only; rw [hHi]
      have hpHi : popWordLE (byteListOfUInt8List r4bs) = { ok := false, word := 0, rest := byteListOfUInt8List r4bs } := by
        rw [popWordLE_ofUInt8List, hHi]
      rw [hdec, parseTagNWide_3, hpLo]
      dsimp only
      rw [hpHi]
    | some pHi =>
      rcases pHi with ⟨hi, r8bs⟩
      have hhiLt := decodeU64LE_lt_u32 (Or.inr (Or.inr rfl)) hHi
      have hpHi : popWordLE (byteListOfUInt8List r4bs) = { ok := true, word := hi, rest := byteListOfUInt8List r8bs } := by
        rw [popWordLE_ofUInt8List, hHi]
      have hstep := parseTagNWide_3_step flag r2 r3 r4 r5Lo lo hi
        (byteListOfUInt8List bs) (byteListOfUInt8List r4bs) (byteListOfUInt8List r8bs) hpLo hpHi
      have hdec := decodeTagNWide_3_of_two4 h lo hi bs r4bs r8bs hLo hHi
      have hrearr : tagR5 h + (lo + 4294967296 * hi) =
          (r5Lo + lo) + 4294967296 * (1 + hi) := by omega
      have hpos : 0 < 4294967296 := by omega
      have hmod : (tagR5 h + (lo + 4294967296 * hi)) % 4294967296 =
          (r5Lo + lo) % 4294967296 := by
        rw [hrearr, Nat.add_mul_mod_self_left]
      have hdiv : (tagR5 h + (lo + 4294967296 * hi)) / 4294967296 =
          1 + hi + (r5Lo + lo) / 4294967296 := by
        rw [hrearr, Nat.add_mul_div_left _ _ hpos, Nat.add_comm]
      have hiff : (1 + hi + (r5Lo + lo) / 4294967296 < 4294967296) ↔
          (tagR5 h + (lo + 4294967296 * hi) < u64Limit) := by
        have hdm := Nat.div_add_mod (r5Lo + lo) 4294967296
        have hmlt := Nat.mod_lt (r5Lo + lo) hpos
        rw [hrearr]; unfold u64Limit; omega
      by_cases hov : 1 + hi + (r5Lo + lo) / 4294967296 < 4294967296
      · have hov' := hiff.mp hov
        have hdec' : decodeTagNWide 3 h bs = some (tagR5 h + (lo + 4294967296 * hi), r8bs) := by
          rw [hdec]; simp only [hov', ↓reduceIte]
        rw [hdec', hstep, addU64Split_of_lt hr5LoLt hloLt hov]
        dsimp only
        rw [hmod, hdiv]
      · have hov' : ¬(tagR5 h + (lo + 4294967296 * hi) < u64Limit) :=
          fun hc => hov (hiff.mpr hc)
        have hdec' : decodeTagNWide 3 h bs = none := by
          rw [hdec]; simp only [hov', ↓reduceIte]
        rw [hdec', hstep, addU64Split_of_ge hr5LoLt hloLt hov]

private theorem parseTagNWide_3_eq {flag h r2 r3 r4 r5Lo : Nat}
    (hr5 : 4294967296 + r5Lo = tagR5 h) (hr5LoLt : r5Lo < 4294967296)
    (bs : List UInt8) (orig : ByteList) :
    (match (parseTagNWide flag 3 r2 r3 r4 r5Lo (byteListOfUInt8List bs)).ok with
     | true => parseTagNWide flag 3 r2 r3 r4 r5Lo (byteListOfUInt8List bs)
     | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig }) =
    match decodeTagNWide 3 h bs with
    | some (val, restBs) =>
      { ok := true, flag := flag, lo32 := val % 4294967296, hi32 := val / 4294967296,
        rest := byteListOfUInt8List restBs }
    | none => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig } := by
  have h3 := parseTagNWide_3_ok (flag := flag) (r2 := r2) (r3 := r3) (r4 := r4) hr5 hr5LoLt bs
  cases hdec : decodeTagNWide 3 h bs with
  | none =>
    rw [hdec] at h3; dsimp only at h3; rw [h3]
  | some p =>
    rcases p with ⟨val, restBs⟩
    rw [hdec] at h3; dsimp only at h3; rw [h3]

private theorem parseTagNWide_eq_decodeTagNWide {flag c h r2 r3 r4 r5Lo : Nat}
    (hr2 : r2 = tagR2 h) (hr3 : r3 = tagR3 h) (hr4 : r4 = tagR4 h)
    (hr5 : 4294967296 + r5Lo = tagR5 h) (hr2Lt : r2 < 4294967296) (hr3Lt : r3 < 4294967296)
    (hr4Lt : r4 < 4294967296) (hr5LoLt : r5Lo < 4294967296)
    (bs : List UInt8) (orig : ByteList) :
    (match (parseTagNWide flag c r2 r3 r4 r5Lo (byteListOfUInt8List bs)).ok with
     | true => parseTagNWide flag c r2 r3 r4 r5Lo (byteListOfUInt8List bs)
     | false => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig }) =
    match decodeTagNWide c h bs with
    | some (val, restBs) =>
      { ok := true, flag := flag, lo32 := val % 4294967296, hi32 := val / 4294967296,
        rest := byteListOfUInt8List restBs }
    | none => { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := orig } := by
  rcases c with _ | _ | _ | _ | c4
  · exact parseTagNWide_0_eq hr2 hr2Lt bs orig
  · exact parseTagNWide_1_eq hr3 hr3Lt bs orig
  · exact parseTagNWide_2_eq hr4 hr4Lt bs orig
  · exact parseTagNWide_3_eq hr5 hr5LoLt bs orig
  · rfl

/-- **Stage B Pure Equivalence 7 (`ixvm.codec.read_tag0`):**
`Wire.parseTagN0` matches `CodecPrimSpec.decodeTagN0` identically on ALL inputs
(both `some` and `none`). -/
theorem parseTagN0_eq_decodeTagN0 (bs : List UInt8) :
    parseTagN0 (byteListOfUInt8List bs) =
      match decodeTagN0 bs with
      | some (val, restBs) =>
        { ok := true, flag := 0, lo32 := val % 4294967296, hi32 := val / 4294967296,
          rest := byteListOfUInt8List restBs }
      | none =>
        { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := byteListOfUInt8List bs } := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hbLt := b.toNat_lt
    unfold parseTagN0 decodeTagN0 decodeTagNTail
    simp only [byteListOfUInt8List]
    by_cases h128 : b.toNat < 128
    · simp only [h128, ↓reduceIte]
      have hmod : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by omega)
      have hdiv : b.toNat / 4294967296 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, hdiv]
    · simp only [h128, ↓reduceIte]
      by_cases h192 : b.toNat < 192
      · have hq64 : b.toNat - 128 < 64 := by omega
        simp only [h192, hq64, ↓reduceIte]
        cases rest with
        | nil => rfl
        | cons lo rest2 =>
          have hloLt := lo.toNat_lt
          simp only [byteListOfUInt8List, tagR1]
          congr 1 <;> omega
      · have hnq64 : ¬(b.toNat - 128 < 64) := by omega
        simp only [h192, hnq64, ↓reduceIte, show b.toNat - 128 - 64 = b.toNat - 192 by omega]
        have hw := parseTagNWide_eq_decodeTagNWide (flag := 0) (c := b.toNat - 192) (h := 64)
          (r2 := 16512) (r3 := 82048) (r4 := 16859264) (r5Lo := 16859264)
          (by unfold tagR2; omega) (by unfold tagR3 tagR2; omega)
          (by unfold tagR4 tagR3 tagR2; omega) (by unfold tagR5 tagR4 tagR3 tagR2; omega)
          (by omega) (by omega) (by omega) (by omega)
          rest (.cons b.toNat (byteListOfUInt8List rest))
        generalize parseTagNWide 0 (b.toNat - 192) 16512 82048 16859264 16859264 (byteListOfUInt8List rest) = r at hw ⊢
        generalize decodeTagNWide (b.toNat - 192) 64 rest = d at hw ⊢
        trans
        · exact hw
        · cases d <;> rfl

/-- **Stage B Pure Equivalence 8 (`ixvm.codec.read_tag2`):**
`Wire.parseTagN2` matches `CodecPrimSpec.decodeTagN2` identically on ALL inputs
(both `some` and `none`). -/
theorem parseTagN2_eq_decodeTagN2 (bs : List UInt8) :
    parseTagN2 (byteListOfUInt8List bs) =
      match decodeTagN2 bs with
      | some (fl, val, restBs) =>
        { ok := true, flag := fl, lo32 := val % 4294967296, hi32 := val / 4294967296,
          rest := byteListOfUInt8List restBs }
      | none =>
        { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := byteListOfUInt8List bs } := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hbLt := b.toNat_lt
    unfold parseTagN2 splitTag2 decodeTagN2 decodeTagNTail
    simp only [byteListOfUInt8List,
      show Nat.div b.toNat 64 = b.toNat / 64 from rfl,
      show Nat.mod b.toNat 64 = b.toNat % 64 from rfl]
    by_cases h32 : b.toNat % 64 < 32
    · have hblt : Nat.blt (b.toNat % 64) 32 = true := Nat.ble_eq_true_of_le h32
      simp only [h32, hblt, ↓reduceIte]
      have hmod : (b.toNat % 64) % 4294967296 = b.toNat % 64 := Nat.mod_eq_of_lt (by omega)
      have hdiv : (b.toNat % 64) / 4294967296 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, hdiv]
    · have hblt32 : Nat.blt (b.toNat % 64) 32 = false := by
        unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => h32 (Nat.le_of_ble_eq_true hc)
      simp only [h32, hblt32, ↓reduceIte]
      by_cases h48 : b.toNat % 64 < 48
      · have hblt48 : Nat.blt (b.toNat % 64) 48 = true := Nat.ble_eq_true_of_le h48
        have hq16 : b.toNat % 64 - 32 < 16 := by omega
        simp only [hblt48, hq16, ↓reduceIte]
        cases rest with
        | nil => rfl
        | cons lo rest2 =>
          have hloLt := lo.toNat_lt
          simp only [byteListOfUInt8List, Option.map_some, tagR1]
          congr 1 <;> omega
      · have hblt48 : Nat.blt (b.toNat % 64) 48 = false := by
          unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => h48 (Nat.le_of_ble_eq_true hc)
        have hnq16 : ¬(b.toNat % 64 - 32 < 16) := by omega
        simp only [hblt48, hnq16, ↓reduceIte,
          show b.toNat % 64 - 32 - 16 = b.toNat % 64 - 48 by omega]
        have hw := parseTagNWide_eq_decodeTagNWide (flag := b.toNat / 64)
          (c := b.toNat % 64 - 48) (h := 16)
          (r2 := 4128) (r3 := 69664) (r4 := 16846880) (r5Lo := 16846880)
          (by unfold tagR2; omega) (by unfold tagR3 tagR2; omega)
          (by unfold tagR4 tagR3 tagR2; omega) (by unfold tagR5 tagR4 tagR3 tagR2; omega)
          (by omega) (by omega) (by omega) (by omega)
          rest (.cons b.toNat (byteListOfUInt8List rest))
        trans
        · exact hw
        · cases decodeTagNWide (b.toNat % 64 - 48) 16 rest <;> rfl

/-- **Stage B Pure Equivalence 9 (`ixvm.codec.read_tag4`):**
`Wire.parseTagN4` matches `CodecPrimSpec.decodeTagN4` identically on ALL inputs
(both `some` and `none`). -/
theorem parseTagN4_eq_decodeTagN4 (bs : List UInt8) :
    parseTagN4 (byteListOfUInt8List bs) =
      match decodeTagN4 bs with
      | some (fl, val, restBs) =>
        { ok := true, flag := fl, lo32 := val % 4294967296, hi32 := val / 4294967296,
          rest := byteListOfUInt8List restBs }
      | none =>
        { ok := false, flag := 0, lo32 := 0, hi32 := 0, rest := byteListOfUInt8List bs } := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hbLt := b.toNat_lt
    unfold parseTagN4 splitTag4 decodeTagN4 decodeTagNTail
    simp only [byteListOfUInt8List,
      show Nat.div b.toNat 16 = b.toNat / 16 from rfl,
      show Nat.mod b.toNat 16 = b.toNat % 16 from rfl]
    by_cases h8 : b.toNat % 16 < 8
    · have hblt : Nat.blt (b.toNat % 16) 8 = true := Nat.ble_eq_true_of_le h8
      simp only [h8, hblt, ↓reduceIte]
      have hmod : (b.toNat % 16) % 4294967296 = b.toNat % 16 := Nat.mod_eq_of_lt (by omega)
      have hdiv : (b.toNat % 16) / 4294967296 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, hdiv]
    · have hblt8 : Nat.blt (b.toNat % 16) 8 = false := by
        unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => h8 (Nat.le_of_ble_eq_true hc)
      simp only [h8, hblt8, ↓reduceIte]
      by_cases h12 : b.toNat % 16 < 12
      · have hblt12 : Nat.blt (b.toNat % 16) 12 = true := Nat.ble_eq_true_of_le h12
        have hq4 : b.toNat % 16 - 8 < 4 := by omega
        simp only [hblt12, hq4, ↓reduceIte]
        cases rest with
        | nil => rfl
        | cons lo rest2 =>
          have hloLt := lo.toNat_lt
          simp only [byteListOfUInt8List, Option.map_some, tagR1]
          congr 1 <;> omega
      · have hblt12 : Nat.blt (b.toNat % 16) 12 = false := by
          unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => h12 (Nat.le_of_ble_eq_true hc)
        have hnq4 : ¬(b.toNat % 16 - 8 < 4) := by omega
        simp only [hblt12, hnq4, ↓reduceIte,
          show b.toNat % 16 - 8 - 4 = b.toNat % 16 - 12 by omega]
        have hw := parseTagNWide_eq_decodeTagNWide (flag := b.toNat / 16)
          (c := b.toNat % 16 - 12) (h := 4)
          (r2 := 1032) (r3 := 66568) (r4 := 16843784) (r5Lo := 16843784)
          (by unfold tagR2; omega) (by unfold tagR3 tagR2; omega)
          (by unfold tagR4 tagR3 tagR2; omega) (by unfold tagR5 tagR4 tagR3 tagR2; omega)
          (by omega) (by omega) (by omega) (by omega)
          rest (.cons b.toNat (byteListOfUInt8List rest))
        trans
        · exact hw
        · cases decodeTagNWide (b.toNat % 16 - 12) 4 rest <;> rfl

end PureModelEquivalencesStageB

/-! ## Section 3: Symbolic `CertifiedBindingEntry` Builders for All 9 Stage B Ops -/

section StageBEntryBuilders

variable {F : Type} [Field F] [DecidableEq F]

private theorem bigBoundSoundRelative_toBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {g : FunId} {chip : String}
    {slope slack maxDepth : Nat}
    (h : BigBoundSoundRelative P cert plan world g chip slope slack) :
    BigBoundSoundRelativeBelow P cert plan world g chip slope slack maxDepth := by
  obtain ⟨firSpec, h1, h2, h3⟩ := h
  exact ⟨firSpec, fun fd hfun d' _ => h1 fd hfun d', h2, fun d' _ => h3 d'⟩

/-- 1. `CertifiedBindingEntry` for `ixvm.bytes.digest_to_stream`. -/
def CertifiedBindingEntry.ofDigestToStream {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (Lower.ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (sOut.firOut (Blake3.Pure.cvBytes ws).toList)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestToStream where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (bytesPrim_digest_to_stream_bigBoundSoundRelative fc hchk hslots hlay sOut hwf hParam hRet
        hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 2. `CertifiedBindingEntry` for `ixvm.bytes.prepend_digest`. -/
def CertifiedBindingEntry.ofPrependDigest {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {dNm tNm : String}
    {slope slack maxDepth : Nat} {rTail rOut : Rep} {dIn idx b : Nat} {cIn : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (Lower.ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : Val) (tailBs : List UInt8),
      c'.key = cIn.key → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (sOut.firOut ((Blake3.Pure.cvBytes ws).toList ++ tailBs))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesPrependDigest where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (bytesPrim_prepend_digest_bigBoundSoundRelative fc hchk hslots hlay sIn sOut hdt htFresh hwf
        hParam hRet hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 3. `CertifiedBindingEntry` for `ixvm.codec.read_tag0`. -/
def CertifiedBindingEntry.ofReadTag0 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {hasFlag splitTagToU32 : Bool}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN0 bs with
         | some (val, restBs) => L.firVal sOut true 0 val restBs
         | none => L.firVal sOut false 0 0 bs)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag0 where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_read_tag0_bigBoundSoundRelative fc hchk hslots sIn sOut L hwf hParam hRet hBody
        (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 4. `CertifiedBindingEntry` for `ixvm.codec.read_tag2`. -/
def CertifiedBindingEntry.ofReadTag2 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {splitTagToU32 : Bool}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN2 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag2 where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_read_tag2_bigBoundSoundRelative fc hchk hslots sIn sOut L hwf hParam hRet hBody
        (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 5. `CertifiedBindingEntry` for `ixvm.codec.read_tag4`. -/
def CertifiedBindingEntry.ofReadTag4 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {splitTagToU32 : Bool}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeTagN4 bs with
         | some (fl, val, restBs) => L.firVal sOut true fl val restBs
         | none => L.firVal sOut false 0 0 bs)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag4 where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_read_tag4_bigBoundSoundRelative fc hchk hslots sIn sOut L hwf hParam hRet hBody
        (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 6. `CertifiedBindingEntry` for `ixvm.codec.read_addr32`. -/
def CertifiedBindingEntry.ofReadAddr32 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx dWords idxW bW : Nat}
    {cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (Lower.ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (Lower.ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ v0 bs, sIn.firBytes v0 bs →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [v0] = .ok
        (match decodeAddr32 bs with
         | some (ws, restBs) =>
           .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords ws, sOut.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), sOut.firOut bs])) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadAddr32 where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_read_addr32_bigBoundSoundRelative fc hchk hslots sIn sOut L hwf hParam hRet hBody
        (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 7. `CertifiedBindingEntry` for `ixvm.codec.read_bytes_slice` (depth-indexed linear bound). -/
def CertifiedBindingEntry.ofReadBytesSlice {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {nNm sNm : String}
    {slope slack maxDepth : Nat} {bIn : Nat} {rIn rOk rSlice rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (Lower.ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      Nat.min n bs.length ≤ 8 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match takeBytesSlice n bs with
         | some (slBs, restBs) =>
           .ctor cOut [L.okL.firBool true, sSlice.firOut slBs, sRest.firOut restBs]
         | none =>
           .ctor cOut [L.okL.firBool false, sSlice.firOut [], sRest.firOut bs])) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadBytesSlice where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_read_bytes_slice_bigBoundSoundRelative fc hchk hslots sIn sSlice sRest L hns hwf
        hParam hRet hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 8. `CertifiedBindingEntry` for `ixvm.codec.skip_bytes_n` (depth-indexed linear bound). -/
def CertifiedBindingEntry.ofSkipBytesN {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {nNm sNm : String}
    {slope slack maxDepth : Nat} {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sRest : StreamOutBridge P cert s.world rRest)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (Lower.ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vS : Val) (bs : List UInt8),
      n < natLimit → sIn.firBytes vS bs →
      Nat.min n bs.length ≤ 8 * (d' + 1) →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run P k g [.lit (.nat n), vS] = .ok
        (match CodecPrimSpec.skipBytesN n bs with
         | some restBs => .ctor cOut [L.okL.firBool true, sRest.firOut restBs]
         | none => .ctor cOut [L.okL.firBool false, sRest.firOut bs])) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecSkipBytesN where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_skip_bytes_n_bigBoundSoundRelative fc hchk hslots sIn sRest L hns hwf hParam hRet
        hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- 9. `CertifiedBindingEntry` for `ixvm.codec.write_u32_le`. -/
def CertifiedBindingEntry.ofWriteU32Le {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {wNm tNm : String}
    {slope slack maxDepth : Nat} {bW : Nat} {rIn rOut : Rep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut)
    (hBody : ∀ (n : Nat) (vTail : Val) (tailBs : List UInt8),
      n < 4294967296 → sIn.firBytes vTail tailBs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] = .ok (sOut.firOut (encodeU32LE n ++ tailBs))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecWriteU32Le where
  fid := g
  chip := qualified (funName g)
  soundBelow :=
    bigBoundSoundRelative_toBelow
      (codecPrim_write_u32_le_bigBoundSoundRelative fc hchk hslots sIn sOut hwt hwf hParam hRet
        hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

end StageBEntryBuilders

/-! ## Section 4: Concrete `IxCC.Fir.Code` Bodies + `IxCC.Fir.run` `hBody` Proofs (All 9 Ops — ZERO `hBody`!) -/

section ConcreteStageB

variable {F : Type} [Field F] [DecidableEq F]

/-- Input stream bridge matches canonical `firByteList cNil cCons`. -/
abbrev FirStreamInMatches {P : Program} {cert : ShapeCert} {world : World F} {rIn : Rep}
    (sIn : StreamInBridge P cert world rIn) (cNil cCons : CtorInfo) : Prop :=
  ∀ v bs, sIn.firBytes v bs → v = firByteList cNil cCons bs

/-- Output stream bridge matches canonical `firByteList cNil cCons`. -/
abbrev FirStreamOutMatches {P : Program} {cert : ShapeCert} {world : World F} {rOut : Rep}
    (sOut : StreamOutBridge P cert world rOut) (cNil cCons : CtorInfo) : Prop :=
  ∀ bs, sOut.firOut bs = firByteList cNil cCons bs

/-- Boolean output layout matches either field-`Nat` (`0`/`1`) or enum (`cFalse`/`cTrue`). -/
abbrev FirBoolLayoutMatches {P : Program} {cert : ShapeCert} {rOk : Rep}
    (okL : BoolOutLayout P cert rOk) (cFalse cTrue : CtorInfo) (asFieldNat : Bool) : Prop :=
  ∀ b : Bool, okL.firBool b =
    if asFieldNat then .lit (.nat (if b then 1 else 0)) else firBoolVal cFalse cTrue b

theorem firBoolLayoutMatches_field {P : Program} {cert : ShapeCert} {b : Nat} (hb : 2 ≤ b)
    (cFalse cTrue : CtorInfo) :
    FirBoolLayoutMatches (BoolOutLayout.field (P := P) (cert := cert) hb) cFalse cTrue true := by
  intro x; cases x <;> rfl

theorem firBoolLayoutMatches_enum {P : Program} {cert : ShapeCert} {ind : IxCC.Src.CId}
    {ks : List IxCC.Key.CtorKey} {cFalse cTrue : CtorInfo} {idxF idxT : Nat}
    {eF eT : IxCC.Lam.CtorInfo}
    (h1 : cert.enum? ind = some ks) (h2 : cFalse.key ∈ ks) (h3 : cTrue.key ∈ ks)
    (h4 : P.ctors[idxF]? = some eF) (h5 : P.ctors[idxT]? = some eT)
    (h6 : eF.key = cFalse.key) (h7 : eT.key = cTrue.key)
    (h8 : eF.arity = 0) (h9 : eT.arity = 0) :
    FirBoolLayoutMatches
      (BoolOutLayout.ofEnum cFalse cTrue idxF idxT eF eT h1 h2 h3 h4 h5 h6 h7 h8 h9)
      cFalse cTrue false := by
  intro x; cases x <;> rfl

/-! ### 4.0 Reusable Zero-Tick Fir Building Blocks -/

/-- Bind constant Boolean `b` into variable `v` (0 ticks), supporting both `.field` and `.enum`. -/
def bindBoolConstCode (cFalse cTrue : CtorInfo) (asFieldNat : Bool) (b : Bool)
    (v : Nat) (k : Code) : Code :=
  if asFieldNat then
    .bind v (.prim .natAdd [.lit (.nat (if b then 1 else 0)), .lit (.nat 0)]) k
  else
    .bind v (.ctor (if b then cTrue else cFalse) []) k

theorem firEval_bindBoolConstCode {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {asFieldNat b : Bool} {v : Nat} {cont : Code}
    (hp : FirBoolPins P cFalse cTrue) :
    IxCC.Fir.eval P k ρ J (bindBoolConstCode cFalse cTrue asFieldNat b v cont) =
      IxCC.Fir.eval P k
        (ρ.insert v (if asFieldNat then .lit (.nat (if b then 1 else 0)) else firBoolVal cFalse cTrue b))
        J cont := by
  unfold bindBoolConstCode
  cases asFieldNat with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natAdd rfl rfl)]
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases b with
    | false =>
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rfl
    | true =>
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      rfl

/-- Prepend the 4 LE bytes of `wVar` onto `tailVar`, storing the resulting `ByteList` in `outVar`
(using temporary registers `tmp .. tmp+9`, consuming 0 ticks). -/
def prependWordLECode (cCons : CtorInfo) (wVar tailVar outVar tmp : Nat) (cont : Code) : Code :=
  .bind tmp       (.prim .natMod [.var wVar, .lit (.nat 256)]) <|
  .bind (tmp + 1) (.prim .natDiv [.var wVar, .lit (.nat 256)]) <|
  .bind (tmp + 2) (.prim .natMod [.var (tmp + 1), .lit (.nat 256)]) <|
  .bind (tmp + 3) (.prim .natDiv [.var (tmp + 1), .lit (.nat 256)]) <|
  .bind (tmp + 4) (.prim .natMod [.var (tmp + 3), .lit (.nat 256)]) <|
  .bind (tmp + 5) (.prim .natDiv [.var (tmp + 3), .lit (.nat 256)]) <|
  .bind (tmp + 6) (.prim .natMod [.var (tmp + 5), .lit (.nat 256)]) <|
  .bind (tmp + 7) (.ctor cCons [.var (tmp + 6), .var tailVar]) <|
  .bind (tmp + 8) (.ctor cCons [.var (tmp + 4), .var (tmp + 7)]) <|
  .bind (tmp + 9) (.ctor cCons [.var (tmp + 2), .var (tmp + 8)]) <|
  .bind outVar    (.ctor cCons [.var tmp,       .var (tmp + 9)]) cont

theorem firEval_prependWordLECode {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {wVar tailVar outVar tmp : Nat} {cont : Code}
    {w : Nat} {tailBs : List UInt8}
    (hConsAr : cCons.arity = 2)
    (hwLt : wVar < tmp) (htLt : tailVar < tmp)
    (hw : ρ.get? wVar = some (.lit (.nat w)))
    (ht : ρ.get? tailVar = some (firByteList cNil cCons tailBs)) :
    ∃ ρ',
      (∀ x < tmp, x ≠ outVar → ρ'.get? x = ρ.get? x) ∧
      ρ'.get? outVar = some (firByteList cNil cCons (encodeU32LE w ++ tailBs)) ∧
      IxCC.Fir.eval P k ρ J (prependWordLECode cCons wVar tailVar outVar tmp cont) =
        IxCC.Fir.eval P k ρ' J cont := by
  have hb : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt x (by decide))]
  have hd1 : (w / 256) / 256 = w / 65536 := by rw [Nat.div_div_eq_div_mul]
  have hd2 : (w / 65536) / 256 = w / 16777216 := by rw [Nat.div_div_eq_div_mul]
  unfold prependWordLECode
  have hneW : wVar ≠ tmp := by omega
  have hneT0 : tailVar ≠ tmp := by omega
  have hneT1 : tailVar ≠ tmp + 1 := by omega
  have hneT2 : tailVar ≠ tmp + 2 := by omega
  have hneT3 : tailVar ≠ tmp + 3 := by omega
  have hneT4 : tailVar ≠ tmp + 4 := by omega
  have hneT5 : tailVar ≠ tmp + 5 := by omega
  have hneT6 : tailVar ≠ tmp + 6 := by omega
  rw [firEval_bind_prim (evalRhs_natMod (m := w) (n := 256) (by simp [Arg.eval, hw]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := w) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hneW, hw]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := w / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := w / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := (w / 256) / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := (w / 256) / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := ((w / 256) / 256) / 256) (n := 256) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (((w / 256) / 256) / 256 % 256)), firByteList cNil cCons tailBs])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
              hneT0, hneT1, hneT2, hneT3, hneT4, hneT5, hneT6, ht])
        (by simp [hConsAr])]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat ((w / 256) / 256 % 256)),
                .ctor cCons [.lit (.nat (((w / 256) / 256) / 256 % 256)), firByteList cNil cCons tailBs]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hConsAr])]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (w / 256 % 256)),
                .ctor cCons [.lit (.nat ((w / 256) / 256 % 256)),
                  .ctor cCons [.lit (.nat (((w / 256) / 256) / 256 % 256)), firByteList cNil cCons tailBs]]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hConsAr])]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (w % 256)),
                .ctor cCons [.lit (.nat (w / 256 % 256)),
                  .ctor cCons [.lit (.nat ((w / 256) / 256 % 256)),
                    .ctor cCons [.lit (.nat (((w / 256) / 256) / 256 % 256)), firByteList cNil cCons tailBs]]]])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hConsAr])]
  refine ⟨_, ?_, ?_, rfl⟩
  · intro x hx hneOut
    simp [IxCC.Src.NatMap.get?_insert, hneOut,
      show x ≠ tmp by omega, show x ≠ tmp + 1 by omega, show x ≠ tmp + 2 by omega,
      show x ≠ tmp + 3 by omega, show x ≠ tmp + 4 by omega, show x ≠ tmp + 5 by omega,
      show x ≠ tmp + 6 by omega, show x ≠ tmp + 7 by omega, show x ≠ tmp + 8 by omega,
      show x ≠ tmp + 9 by omega]
  · simp [IxCC.Src.NatMap.get?_insert_self, encodeU32LE, firByteList, hb, hd1, hd2]

/-! ### 4.1 `ixvm.codec.write_u32_le` (exact `k = 1` tick) -/

/-- Canonical O(1) Fir body for `ixvm.codec.write_u32_le` (params `[0 = w, 1 = tail]`). -/
def firCodeWriteU32Le (cCons : CtorInfo) : Code :=
  prependWordLECode cCons 0 1 2 10 (.ret (.var 2))

theorem firRun_writeU32Le {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeWriteU32Le cCons)
    (n : Nat) (tailBs : List UInt8) :
    IxCC.Fir.run P 1 g [.lit (.nat n), firByteList cNil cCons tailBs] =
      .ok (firByteList cNil cCons (encodeU32LE n ++ tailBs)) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeWriteU32Le]
  obtain ⟨ρ', _, hOut, hEv⟩ := firEval_prependWordLECode (P := P) (k := 0)
    (ρ := (IxCC.Src.NatMap.leaf.insert 0 (.lit (.nat n))).insert 1 (firByteList cNil cCons tailBs))
    (J := []) (cNil := cNil) (cCons := cCons) (wVar := 0) (tailVar := 1) (outVar := 2) (tmp := 10)
    (w := n) (tailBs := tailBs)
    (cont := .ret (.var 2)) hConsAr (by omega) (by omega)
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
  rw [hEv]
  exact firEval_ret_var hOut

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.write_u32_le` (exact `k = 1` tick).** -/
def concreteEntry_writeU32Le {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {wNm tNm : String}
    {slope slack maxDepth : Nat} {bW : Nat} {rIn rOut : Rep}
    {cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeWriteU32Le cCons)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hsIn : FirStreamInMatches sIn cNil cCons)
    (hsOut : FirStreamOutMatches sOut cNil cCons)
    (hwt : wNm ≠ tNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, tNm]
      (sOut.wrapExpr (.call "IxCodec::write_u32_le" (some []) [.var wNm, sIn.unwrapExpr tNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.nat bW, rIn])
    (hRet : funRetRep P cert g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecWriteU32Le :=
  CertifiedBindingEntry.ofWriteU32Le fc hchk hslots sIn sOut hwt hwf hParam hRet
    fun n vTail tailBs _ hfb =>
      ⟨1, hSlack, by
        rw [hsIn vTail tailBs hfb, hsOut]
        exact firRun_writeU32Le hConsAr hfun hparams hbody n tailBs⟩

/-! ### 4.2 `ixvm.bytes.prepend_digest` & `ixvm.bytes.digest_to_stream` (exact `k = 1` tick) -/

/-- Canonical O(1) Fir body for `ixvm.bytes.prepend_digest` (params `[0 = d, 1 = tail]`). -/
def firCodePrependDigest (cIn cCons : CtorInfo) : Code :=
  .bind 2  (.proj 0 cIn.key 0) <|
  .bind 3  (.proj 0 cIn.key 1) <|
  .bind 4  (.proj 0 cIn.key 2) <|
  .bind 5  (.proj 0 cIn.key 3) <|
  .bind 6  (.proj 0 cIn.key 4) <|
  .bind 7  (.proj 0 cIn.key 5) <|
  .bind 8  (.proj 0 cIn.key 6) <|
  .bind 9  (.proj 0 cIn.key 7) <|
  prependWordLECode cCons 9 1  10 20 <|
  prependWordLECode cCons 8 10 11 20 <|
  prependWordLECode cCons 7 11 12 20 <|
  prependWordLECode cCons 6 12 13 20 <|
  prependWordLECode cCons 5 13 14 20 <|
  prependWordLECode cCons 4 14 15 20 <|
  prependWordLECode cCons 3 15 16 20 <|
  prependWordLECode cCons 2 16 17 20 (.ret (.var 17))

/-- Canonical O(1) Fir body for `ixvm.bytes.digest_to_stream` (param `[0 = d]`). -/
def firCodeDigestToStream (cIn cNil cCons : CtorInfo) : Code :=
  .bind 1 (.ctor cNil []) (firCodePrependDigest cIn cCons)

private theorem firEval_prependDigestCore {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cIn c' cNil cCons : CtorInfo} {ws : Vector UInt32 8} {tailBs : List UInt8}
    (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (h0 : ρ.get? 0 = some (firDigestWordsNat c' (ws.toList.map UInt32.toNat)))
    (h1 : ρ.get? 1 = some (firByteList cNil cCons tailBs)) :
    IxCC.Fir.eval P k ρ J (firCodePrependDigest cIn cCons) =
      .ok (firByteList cNil cCons ((Blake3.Pure.cvBytes ws).toList ++ tailBs)) := by
  have hfs : (ws.toList.map UInt32.toNat).map (fun n => Val.lit (.nat n)) =
      [.lit (.nat ws[0].toNat), .lit (.nat ws[1].toNat), .lit (.nat ws[2].toNat),
       .lit (.nat ws[3].toNat), .lit (.nat ws[4].toNat), .lit (.nat ws[5].toNat),
       .lit (.nat ws[6].toNat), .lit (.nat ws[7].toNat)] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi8 : i < 8 := by simpa using hi
    interval_cases i <;> simp [Vector.getElem_toList]
  unfold firCodePrependDigest
  have h0' : ρ.get? 0 = some (.ctor c'
      [.lit (.nat ws[0].toNat), .lit (.nat ws[1].toNat), .lit (.nat ws[2].toNat),
       .lit (.nat ws[3].toNat), .lit (.nat ws[4].toNat), .lit (.nat ws[5].toNat),
       .lit (.nat ws[6].toNat), .lit (.nat ws[7].toNat)]) := by
    simpa [firDigestWordsNat, hfs] using h0
  rw [firEval_bind_proj h0' hck (v := .lit (.nat ws[0].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[1].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[2].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[3].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[4].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[5].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[6].toNat)) rfl]
  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert, h0']; rfl) hck (v := .lit (.nat ws[7].toNat)) rfl]
  set ρ0 := ((((((((ρ.insert 2 (.lit (.nat ws[0].toNat))).insert 3 (.lit (.nat ws[1].toNat))).insert 4
    (.lit (.nat ws[2].toNat))).insert 5 (.lit (.nat ws[3].toNat))).insert 6 (.lit (.nat ws[4].toNat))).insert 7
    (.lit (.nat ws[5].toNat))).insert 8 (.lit (.nat ws[6].toNat))).insert 9 (.lit (.nat ws[7].toNat)))
  obtain ⟨ρ1, h1Keep, h10, hEv1⟩ := firEval_prependWordLECode (ρ := ρ0) (cNil := cNil) (cCons := cCons)
    (wVar := 9) (tailVar := 1) (outVar := 10) (tmp := 20) (w := ws[7].toNat) (tailBs := tailBs)
    hConsAr (by omega) (by omega)
    (by simp [ρ0, IxCC.Src.NatMap.get?_insert]) (by simp [ρ0, IxCC.Src.NatMap.get?_insert, h1])
  rw [hEv1]
  obtain ⟨ρ2, h2Keep, h11, hEv2⟩ := firEval_prependWordLECode (ρ := ρ1) (cNil := cNil) (cCons := cCons)
    (wVar := 8) (tailVar := 10) (outVar := 11) (tmp := 20) (w := ws[6].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h1Keep 8 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h10
  rw [hEv2]
  obtain ⟨ρ3, h3Keep, h12, hEv3⟩ := firEval_prependWordLECode (ρ := ρ2) (cNil := cNil) (cCons := cCons)
    (wVar := 7) (tailVar := 11) (outVar := 12) (tmp := 20) (w := ws[5].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h2Keep 7 (by omega) (by omega), h1Keep 7 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h11
  rw [hEv3]
  obtain ⟨ρ4, h4Keep, h13, hEv4⟩ := firEval_prependWordLECode (ρ := ρ3) (cNil := cNil) (cCons := cCons)
    (wVar := 6) (tailVar := 12) (outVar := 13) (tmp := 20) (w := ws[4].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h3Keep 6 (by omega) (by omega), h2Keep 6 (by omega) (by omega),
            h1Keep 6 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h12
  rw [hEv4]
  obtain ⟨ρ5, h5Keep, h14, hEv5⟩ := firEval_prependWordLECode (ρ := ρ4) (cNil := cNil) (cCons := cCons)
    (wVar := 5) (tailVar := 13) (outVar := 14) (tmp := 20) (w := ws[3].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h4Keep 5 (by omega) (by omega), h3Keep 5 (by omega) (by omega),
            h2Keep 5 (by omega) (by omega), h1Keep 5 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h13
  rw [hEv5]
  obtain ⟨ρ6, h6Keep, h15, hEv6⟩ := firEval_prependWordLECode (ρ := ρ5) (cNil := cNil) (cCons := cCons)
    (wVar := 4) (tailVar := 14) (outVar := 15) (tmp := 20) (w := ws[2].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h5Keep 4 (by omega) (by omega), h4Keep 4 (by omega) (by omega),
            h3Keep 4 (by omega) (by omega), h2Keep 4 (by omega) (by omega),
            h1Keep 4 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h14
  rw [hEv6]
  obtain ⟨ρ7, h7Keep, h16, hEv7⟩ := firEval_prependWordLECode (ρ := ρ6) (cNil := cNil) (cCons := cCons)
    (wVar := 3) (tailVar := 15) (outVar := 16) (tmp := 20) (w := ws[1].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h6Keep 3 (by omega) (by omega), h5Keep 3 (by omega) (by omega),
            h4Keep 3 (by omega) (by omega), h3Keep 3 (by omega) (by omega),
            h2Keep 3 (by omega) (by omega), h1Keep 3 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h15
  rw [hEv7]
  obtain ⟨ρ8, _, h17, hEv8⟩ := firEval_prependWordLECode (ρ := ρ7) (cNil := cNil) (cCons := cCons)
    (wVar := 2) (tailVar := 16) (outVar := 17) (tmp := 20) (w := ws[0].toNat)
    hConsAr (by omega) (by omega)
    (by rw [h7Keep 2 (by omega) (by omega), h6Keep 2 (by omega) (by omega),
            h5Keep 2 (by omega) (by omega), h4Keep 2 (by omega) (by omega),
            h3Keep 2 (by omega) (by omega), h2Keep 2 (by omega) (by omega),
            h1Keep 2 (by omega) (by omega)]; simp [ρ0, IxCC.Src.NatMap.get?_insert]) h16
  rw [hEv8, firEval_ret_var h17, cvBytes_toList_eq_encodeU32LE]
  simp only [List.append_assoc]

theorem firRun_prependDigest {P : Program} {g : FunId} {fd : Fun}
    {cIn c' cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodePrependDigest cIn cCons)
    (ws : Vector UInt32 8) (tailBs : List UInt8) :
    IxCC.Fir.run P 1 g
        [firDigestWordsNat c' (ws.toList.map UInt32.toNat), firByteList cNil cCons tailBs] =
      .ok (firByteList cNil cCons ((Blake3.Pure.cvBytes ws).toList ++ tailBs)) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll]
  exact firEval_prependDigestCore hConsAr hck
    (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])

theorem firRun_digestToStream {P : Program} {g : FunId} {fd : Fun}
    {cIn c' cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hck : c'.key = cIn.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeDigestToStream cIn cNil cCons)
    (ws : Vector UInt32 8) :
    IxCC.Fir.run P 1 g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
      .ok (firByteList cNil cCons (Blake3.Pure.cvBytes ws).toList) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeDigestToStream]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
  have h := firEval_prependDigestCore (P := P) (k := 0)
    (ρ := (IxCC.Src.NatMap.leaf.insert 0 (firDigestWordsNat c' (ws.toList.map UInt32.toNat))).insert 1 (.ctor cNil []))
    (J := [])
    (cIn := cIn) (c' := c') (cNil := cNil) (cCons := cCons) (ws := ws) (tailBs := [])
    hConsAr hck (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert, firByteList])
  simpa using h

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.bytes.digest_to_stream` (`k = 1` tick).** -/
def concreteEntry_digestToStream {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {argNm : String}
    {slope slack maxDepth : Nat} {rOut : Rep} {dIn idx b : Nat}
    {cIn cNil cCons : CtorInfo} {entry : IxCC.Lam.CtorInfo} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeDigestToStream cIn cNil cCons)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hsOut : FirStreamOutMatches sOut cNil cCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (Lower.ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var argNm) fun ed =>
        .call "BytesPrim::digest_to_stream" (some []) [ed]))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.data dIn])
    (hRet : funRetRep P cert g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestToStream :=
  CertifiedBindingEntry.ofDigestToStream fc hchk hslots hlay sOut hwf hParam hRet
    fun c' ws hck =>
      ⟨1, hSlack, by
        rw [hsOut]
        exact firRun_digestToStream hNilAr hConsAr hck hfun hparams hbody ws⟩

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.bytes.prepend_digest` (`k = 1` tick).** -/
def concreteEntry_prependDigest {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {dNm tNm : String}
    {slope slack maxDepth : Nat} {rTail rOut : Rep} {dIn idx b : Nat}
    {cIn cNil cCons : CtorInfo} {entry : IxCC.Lam.CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodePrependDigest cIn cCons)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (sIn : StreamInBridge P cert s.world rTail)
    (sOut : StreamOutBridge P cert s.world rOut)
    (hsIn : FirStreamInMatches sIn cNil cCons)
    (hsOut : FirStreamOutMatches sOut cNil cCons)
    (hdt : dNm ≠ tNm)
    (htFresh : tNm ∉ (List.range 8).map fun i => s!"_bp_{"d"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm, tNm]
      (sOut.wrapExpr <|
        unpackDigestWordsBody dIn (Lower.ctorNameOf idx cIn.key)
          (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
        .call "BytesPrim::prepend_digest" (some []) [ed, sIn.unwrapExpr tNm]))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.data dIn, rTail])
    (hRet : funRetRep P cert g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesPrependDigest :=
  CertifiedBindingEntry.ofPrependDigest fc hchk hslots hlay sIn sOut hdt htFresh hwf hParam hRet
    fun c' ws vTail tailBs hck hfb =>
      ⟨1, hSlack, by
        rw [hsIn vTail tailBs hfb, hsOut]
        exact firRun_prependDigest hConsAr hck hfun hparams hbody ws tailBs⟩

/-! ### 4.3 Reusable Byte-Popping Helpers (0-Tick Non-Recursive Failure Jump) -/

/-- Pop 1 byte from `sVar` into `(bVar, rVar)`, jumping to non-recursive `jFail` on `cNil` (0 ticks). -/
def pop1ByteCode (cNil cCons : CtorInfo) (jFail : IxCC.Fir.JoinId)
    (sVar bVar rVar : Nat) (cont : Code) : Code :=
  .case sVar
    [ .mk cNil.key (.jmp jFail [])
    , .mk cCons.key
        (.bind bVar (.proj sVar cCons.key 0)
          (.bind rVar (.proj sVar cCons.key 1) cont)) ]
    none

private theorem firEval_pop1Byte_nil {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {jFail : IxCC.Fir.JoinId} {sVar bVar rVar : Nat} {cont : Code}
    (hs : ρ.get? sVar = some (firByteList cNil cCons [])) :
    IxCC.Fir.eval P k ρ J (pop1ByteCode cNil cCons jFail sVar bVar rVar cont) =
      IxCC.Fir.eval P k ρ J (.jmp jFail []) :=
  firEval_case_byteList_nil hs

private theorem firEval_pop1Byte_cons {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {jFail : IxCC.Fir.JoinId} {sVar bVar rVar : Nat} {cont : Code}
    {b : UInt8} {rest : List UInt8}
    (hne : cNil.key ≠ cCons.key) (hsb : sVar ≠ bVar)
    (hs : ρ.get? sVar = some (firByteList cNil cCons (b :: rest))) :
    IxCC.Fir.eval P k ρ J (pop1ByteCode cNil cCons jFail sVar bVar rVar cont) =
      IxCC.Fir.eval P k ((ρ.insert bVar (.lit (.nat b.toNat))).insert rVar (firByteList cNil cCons rest))
        J cont := by
  unfold pop1ByteCode
  rw [firEval_case_byteList_cons hne hs]
  rw [firEval_bind_proj2_0 hs rfl]
  rw [firEval_bind_proj2_1 (by simp [IxCC.Src.NatMap.get?_insert, hsb, hs]; rfl) rfl]

/-- Pop 4 LE bytes from `sVar`, pack into `wVar = packU32LE b0 b1 b2 b3`, store tail in `rVar`
(using temporaries `tmp .. tmp+11`, jumping to `jFail` on `< 4` bytes, 0 ticks). -/
def popWordLECode (cNil cCons : CtorInfo) (jFail : IxCC.Fir.JoinId)
    (sVar wVar rVar tmp : Nat) (cont : Code) : Code :=
  pop1ByteCode cNil cCons jFail sVar tmp       (tmp + 1) <|
  pop1ByteCode cNil cCons jFail (tmp + 1) (tmp + 2) (tmp + 3) <|
  pop1ByteCode cNil cCons jFail (tmp + 3) (tmp + 4) (tmp + 5) <|
  pop1ByteCode cNil cCons jFail (tmp + 5) (tmp + 6) rVar <|
  .bind (tmp + 7)  (.prim .natMul [.lit (.nat 256), .var (tmp + 6)]) <|
  .bind (tmp + 8)  (.prim .natAdd [.var (tmp + 4), .var (tmp + 7)]) <|
  .bind (tmp + 9)  (.prim .natMul [.lit (.nat 256), .var (tmp + 8)]) <|
  .bind (tmp + 10) (.prim .natAdd [.var (tmp + 2), .var (tmp + 9)]) <|
  .bind (tmp + 11) (.prim .natMul [.lit (.nat 256), .var (tmp + 10)]) <|
  .bind wVar       (.prim .natAdd [.var tmp,       .var (tmp + 11)]) cont

theorem firEval_popWordLE_short {P : Program} {k : Nat} {ρ ρ0 : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {jFail : IxCC.Fir.JoinId} {failBody cont : Code}
    {sVar wVar rVar tmp : Nat} {bs : List UInt8}
    (hne : cNil.key ≠ cCons.key) (hsLt : sVar < tmp)
    (hs : ρ.get? sVar = some (firByteList cNil cCons bs))
    (hshort : bs.length < 4) :
    IxCC.Fir.eval P k ρ
      ({ id := jFail, charged := false, env := ρ0, params := [], body := failBody, isRec := false } :: J)
      (popWordLECode cNil cCons jFail sVar wVar rVar tmp cont) =
      IxCC.Fir.eval P k ρ0 J failBody := by
  unfold popWordLECode
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · rw [firEval_pop1Byte_nil hs, firEval_jmp_head_nonrec rfl rfl]; rfl
  · rw [firEval_pop1Byte_cons hne (by omega) hs,
        firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_jmp_head_nonrec rfl rfl]; rfl
  · rw [firEval_pop1Byte_cons hne (by omega) hs,
        firEval_pop1Byte_cons (b := b1) (rest := []) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_jmp_head_nonrec rfl rfl]; rfl
  · rw [firEval_pop1Byte_cons hne (by omega) hs,
        firEval_pop1Byte_cons (b := b1) (rest := [b2]) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_pop1Byte_cons (b := b2) (rest := []) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_jmp_head_nonrec rfl rfl]; rfl
  · simp only [List.length_cons] at hshort; omega

theorem firEval_popWordLE_ok {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {jFail : IxCC.Fir.JoinId} {cont : Code}
    {sVar wVar rVar tmp : Nat} {b0 b1 b2 b3 : UInt8} {rest : List UInt8}
    (hne : cNil.key ≠ cCons.key) (hsLt : sVar < tmp) (hrLt : rVar < tmp) (hwr : wVar ≠ rVar)
    (hs : ρ.get? sVar = some (firByteList cNil cCons (b0 :: b1 :: b2 :: b3 :: rest))) :
    ∃ ρ',
      (∀ x < tmp, x ≠ wVar → x ≠ rVar → ρ'.get? x = ρ.get? x) ∧
      ρ'.get? wVar = some (.lit (.nat (packU32LE b0 b1 b2 b3))) ∧
      ρ'.get? rVar = some (firByteList cNil cCons rest) ∧
      IxCC.Fir.eval P k ρ J (popWordLECode cNil cCons jFail sVar wVar rVar tmp cont) =
        IxCC.Fir.eval P k ρ' J cont := by
  unfold popWordLECode
  rw [firEval_pop1Byte_cons hne (by omega) hs]
  rw [firEval_pop1Byte_cons (b := b1) (rest := b2 :: b3 :: rest) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self])]
  rw [firEval_pop1Byte_cons (b := b2) (rest := b3 :: rest) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self])]
  rw [firEval_pop1Byte_cons (b := b3) (rest := rest) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self])]
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b3.toNat) rfl
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show tmp + 6 ≠ rVar by omega]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := b2.toNat) (n := 256 * b3.toNat)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show tmp + 4 ≠ rVar by omega])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b2.toNat + 256 * b3.toNat) rfl
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := b1.toNat) (n := 256 * (b2.toNat + 256 * b3.toNat))
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show tmp + 2 ≠ rVar by omega])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_prim (evalRhs_natMul (m := 256) (n := b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) rfl
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  rw [firEval_bind_prim (evalRhs_natAdd (m := b0.toNat)
        (n := 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show tmp ≠ rVar by omega])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]))]
  refine ⟨_, ?_, ?_, ?_, rfl⟩
  · intro x hx hxw hxr
    simp [IxCC.Src.NatMap.get?_insert, hxw, hxr,
      show x ≠ tmp by omega, show x ≠ tmp + 1 by omega, show x ≠ tmp + 2 by omega,
      show x ≠ tmp + 3 by omega, show x ≠ tmp + 4 by omega, show x ≠ tmp + 5 by omega,
      show x ≠ tmp + 6 by omega, show x ≠ tmp + 7 by omega, show x ≠ tmp + 8 by omega,
      show x ≠ tmp + 9 by omega, show x ≠ tmp + 10 by omega, show x ≠ tmp + 11 by omega]
  · have hpack : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) =
        packU32LE b0 b1 b2 b3 := by unfold packU32LE; omega
    simp [IxCC.Src.NatMap.get?_insert_self, hpack]
  · simp [IxCC.Src.NatMap.get?_insert, hwr.symm,
      show rVar ≠ tmp + 11 by omega, show rVar ≠ tmp + 10 by omega,
      show rVar ≠ tmp + 9 by omega, show rVar ≠ tmp + 8 by omega,
      show rVar ≠ tmp + 7 by omega]

/-! ### 4.4 `ixvm.codec.read_addr32` (exact `k = 1` tick) -/

/-- Canonical O(1) Fir body for `ixvm.codec.read_addr32` (param `[0 = s]`). -/
def firCodeReadAddr32 (cNil cCons cFalse cTrue cWords cOut : CtorInfo) (asFieldNat : Bool) : Code :=
  let failBody : Code :=
    bindBoolConstCode cFalse cTrue asFieldNat false 30 <|
    .bind 31 (.ctor cWords (List.replicate 8 (.lit (.nat 0)))) <|
    .bind 32 (.ctor cOut [.var 30, .var 31, .var 0]) <|
    .ret (.var 32)
  .jp 0 [] false failBody <|
    popWordLECode cNil cCons 0 0  1 10 40 <|
    popWordLECode cNil cCons 0 10 2 11 40 <|
    popWordLECode cNil cCons 0 11 3 12 40 <|
    popWordLECode cNil cCons 0 12 4 13 40 <|
    popWordLECode cNil cCons 0 13 5 14 40 <|
    popWordLECode cNil cCons 0 14 6 15 40 <|
    popWordLECode cNil cCons 0 15 7 16 40 <|
    popWordLECode cNil cCons 0 16 8 17 40 <|
    bindBoolConstCode cFalse cTrue asFieldNat true 30 <|
    .bind 31 (.ctor cWords [.var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8]) <|
    .bind 32 (.ctor cOut [.var 30, .var 31, .var 17]) <|
    .ret (.var 32)

theorem firRun_readAddr32 {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cWords cOut : CtorInfo} {asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hWordsAr : cWords.arity = 8) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadAddr32 cNil cCons cFalse cTrue cWords cOut asFieldNat)
    (bs : List UInt8) :
    IxCC.Fir.run P 1 g [firByteList cNil cCons bs] = .ok
      (match decodeAddr32 bs with
       | some (ws, restBs) =>
         .ctor cOut
           [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
            firDigestWordsNat cWords ws, firByteList cNil cCons restBs]
       | none =>
         .ctor cOut
           [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
            firDigestWordsNat cWords (List.replicate 8 0), firByteList cNil cCons bs]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeReadAddr32]
  rw [firEval_jp_nonrec]
  have hFail : IxCC.Fir.eval P 0 (IxCC.Src.NatMap.leaf.insert 0 (firByteList cNil cCons bs)) []
      (bindBoolConstCode cFalse cTrue asFieldNat false 30 <|
        .bind 31 (.ctor cWords (List.replicate 8 (.lit (.nat 0)))) <|
        .bind 32 (.ctor cOut [.var 30, .var 31, .var 0]) <| .ret (.var 32)) =
      .ok (.ctor cOut
        [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
         firDigestWordsNat cWords (List.replicate 8 0), firByteList cNil cCons bs]) := by
    rw [firEval_bindBoolConstCode hp]
    rw [firEval_bind_ctor (vs := List.replicate 8 (.lit (.nat 0))) rfl (by simp [hWordsAr])]
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                  .ctor cWords (List.replicate 8 (.lit (.nat 0))), firByteList cNil cCons bs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    rfl
  have hstep : ∀ xs : List UInt8,
      xs.length < 4 ∨ ∃ b0 b1 b2 b3 rest, xs = b0 :: b1 :: b2 :: b3 :: rest := by
    intro xs
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨b0, b1, b2, b3, rest, rfl⟩
  have hnoneOf : ∀ xs : List UInt8, xs.length < 32 → decodeAddr32 xs = none := by
    intro xs hlt
    cases hd : decodeAddr32 xs with
    | none => rfl
    | some _ => unfold decodeAddr32 at hd; split at hd <;> [ (simp only [List.length_cons] at hlt; omega) ; cases hd ]
  rcases hstep bs with hlt0 | ⟨b0, b1, b2, b3, r1, rfl⟩
  · rw [hnoneOf bs (by omega),
        firEval_popWordLE_short (sVar := 0) (wVar := 1) (rVar := 10) (tmp := 40)
          hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self]) hlt0]
    exact hFail
  · obtain ⟨ρ1, hK1, hw1, hr1, hEv1⟩ := firEval_popWordLE_ok (sVar := 0) (wVar := 1) (rVar := 10) (tmp := 40)
      hne (by omega) (by omega) (by omega)
      (IxCC.Src.NatMap.get?_insert_self IxCC.Src.NatMap.leaf 0 (firByteList cNil cCons (b0 :: b1 :: b2 :: b3 :: r1)))
    rw [hEv1]
    rcases hstep r1 with hlt1 | ⟨b4, b5, b6, b7, r2, rfl⟩
    · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr1 hlt1]; exact hFail
    · obtain ⟨ρ2, hK2, hw2, hr2, hEv2⟩ := firEval_popWordLE_ok (sVar := 10) (wVar := 2) (rVar := 11) (tmp := 40)
        hne (by omega) (by omega) (by omega) hr1
      rw [hEv2]
      rcases hstep r2 with hlt2 | ⟨b8, b9, b10, b11, r3, rfl⟩
      · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr2 hlt2]; exact hFail
      · obtain ⟨ρ3, hK3, hw3, hr3, hEv3⟩ := firEval_popWordLE_ok (sVar := 11) (wVar := 3) (rVar := 12) (tmp := 40)
          hne (by omega) (by omega) (by omega) hr2
        rw [hEv3]
        rcases hstep r3 with hlt3 | ⟨b12, b13, b14, b15, r4, rfl⟩
        · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr3 hlt3]; exact hFail
        · obtain ⟨ρ4, hK4, hw4, hr4, hEv4⟩ := firEval_popWordLE_ok (sVar := 12) (wVar := 4) (rVar := 13) (tmp := 40)
            hne (by omega) (by omega) (by omega) hr3
          rw [hEv4]
          rcases hstep r4 with hlt4 | ⟨b16, b17, b18, b19, r5, rfl⟩
          · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr4 hlt4]; exact hFail
          · obtain ⟨ρ5, hK5, hw5, hr5, hEv5⟩ := firEval_popWordLE_ok (sVar := 13) (wVar := 5) (rVar := 14) (tmp := 40)
              hne (by omega) (by omega) (by omega) hr4
            rw [hEv5]
            rcases hstep r5 with hlt5 | ⟨b20, b21, b22, b23, r6, rfl⟩
            · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr5 hlt5]; exact hFail
            · obtain ⟨ρ6, hK6, hw6, hr6, hEv6⟩ := firEval_popWordLE_ok (sVar := 14) (wVar := 6) (rVar := 15) (tmp := 40)
                hne (by omega) (by omega) (by omega) hr5
              rw [hEv6]
              rcases hstep r6 with hlt6 | ⟨b24, b25, b26, b27, r7, rfl⟩
              · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr6 hlt6]; exact hFail
              · obtain ⟨ρ7, hK7, hw7, hr7, hEv7⟩ := firEval_popWordLE_ok (sVar := 15) (wVar := 7) (rVar := 16) (tmp := 40)
                  hne (by omega) (by omega) (by omega) hr6
                rw [hEv7]
                rcases hstep r7 with hlt7 | ⟨b28, b29, b30, b31, r8, rfl⟩
                · rw [hnoneOf _ (by simp; omega), firEval_popWordLE_short hne (by omega) hr7 hlt7]; exact hFail
                · obtain ⟨ρ8, hK8, hw8, hr8, hEv8⟩ := firEval_popWordLE_ok (sVar := 16) (wVar := 8) (rVar := 17) (tmp := 40)
                    hne (by omega) (by omega) (by omega) hr7
                  rw [hEv8]
                  have hg1 : ρ8.get? 1 = some (.lit (.nat (packU32LE b0 b1 b2 b3))) := by
                    rw [hK8 1 (by omega) (by omega) (by omega), hK7 1 (by omega) (by omega) (by omega),
                        hK6 1 (by omega) (by omega) (by omega), hK5 1 (by omega) (by omega) (by omega),
                        hK4 1 (by omega) (by omega) (by omega), hK3 1 (by omega) (by omega) (by omega),
                        hK2 1 (by omega) (by omega) (by omega)]; exact hw1
                  have hg2 : ρ8.get? 2 = some (.lit (.nat (packU32LE b4 b5 b6 b7))) := by
                    rw [hK8 2 (by omega) (by omega) (by omega), hK7 2 (by omega) (by omega) (by omega),
                        hK6 2 (by omega) (by omega) (by omega), hK5 2 (by omega) (by omega) (by omega),
                        hK4 2 (by omega) (by omega) (by omega), hK3 2 (by omega) (by omega) (by omega)]; exact hw2
                  have hg3 : ρ8.get? 3 = some (.lit (.nat (packU32LE b8 b9 b10 b11))) := by
                    rw [hK8 3 (by omega) (by omega) (by omega), hK7 3 (by omega) (by omega) (by omega),
                        hK6 3 (by omega) (by omega) (by omega), hK5 3 (by omega) (by omega) (by omega),
                        hK4 3 (by omega) (by omega) (by omega)]; exact hw3
                  have hg4 : ρ8.get? 4 = some (.lit (.nat (packU32LE b12 b13 b14 b15))) := by
                    rw [hK8 4 (by omega) (by omega) (by omega), hK7 4 (by omega) (by omega) (by omega),
                        hK6 4 (by omega) (by omega) (by omega), hK5 4 (by omega) (by omega) (by omega)]; exact hw4
                  have hg5 : ρ8.get? 5 = some (.lit (.nat (packU32LE b16 b17 b18 b19))) := by
                    rw [hK8 5 (by omega) (by omega) (by omega), hK7 5 (by omega) (by omega) (by omega),
                        hK6 5 (by omega) (by omega) (by omega)]; exact hw5
                  have hg6 : ρ8.get? 6 = some (.lit (.nat (packU32LE b20 b21 b22 b23))) := by
                    rw [hK8 6 (by omega) (by omega) (by omega), hK7 6 (by omega) (by omega) (by omega)]; exact hw6
                  have hg7 : ρ8.get? 7 = some (.lit (.nat (packU32LE b24 b25 b26 b27))) := by
                    rw [hK8 7 (by omega) (by omega) (by omega)]; exact hw7
                  rw [firEval_bindBoolConstCode hp]
                  rw [firEval_bind_ctor
                        (vs := [.lit (.nat (packU32LE b0 b1 b2 b3)), .lit (.nat (packU32LE b4 b5 b6 b7)),
                                .lit (.nat (packU32LE b8 b9 b10 b11)), .lit (.nat (packU32LE b12 b13 b14 b15)),
                                .lit (.nat (packU32LE b16 b17 b18 b19)), .lit (.nat (packU32LE b20 b21 b22 b23)),
                                .lit (.nat (packU32LE b24 b25 b26 b27)), .lit (.nat (packU32LE b28 b29 b30 b31))])
                        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
                              hg1, hg2, hg3, hg4, hg5, hg6, hg7, hw8])
                        (by simp [hWordsAr])]
                  rw [firEval_bind_ctor
                        (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                                firDigestWordsNat cWords
                                  [packU32LE b0 b1 b2 b3, packU32LE b4 b5 b6 b7,
                                   packU32LE b8 b9 b10 b11, packU32LE b12 b13 b14 b15,
                                   packU32LE b16 b17 b18 b19, packU32LE b20 b21 b22 b23,
                                   packU32LE b24 b25 b26 b27, packU32LE b28 b29 b30 b31],
                                firByteList cNil cCons r8])
                        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
                              hr8, firDigestWordsNat])
                        (by simp [hOutAr])]
                  rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
                  rfl

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.read_addr32` (`k = 1` tick).** -/
def concreteEntry_readAddr32 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx dWords idxW bW : Nat}
    {cNil cCons cFalse cTrue cOut cWords : CtorInfo} {entry eW : IxCC.Lam.CtorInfo}
    {asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hWordsAr : cWords.arity = 8) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadAddr32 cNil cCons cFalse cTrue cWords cOut asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sOut : StreamOutBridge P cert s.world rRest)
    (hsIn : FirStreamInMatches sIn cNil cCons)
    (hsOut : FirStreamOutMatches sOut cNil cCons)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW rRest)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call "IxCodec::read_addr32" (some []) [sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (wrapWords8Body dWords (Lower.ctorNameOf idxW cWords.key) "_c_ws") <|
       .letValue (.bind "_c_rest_w") (sOut.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (Lower.ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadAddr32 :=
  CertifiedBindingEntry.ofReadAddr32 fc hchk hslots sIn sOut L hwf hParam hRet
    fun v0 bs hfb =>
      ⟨1, hSlack, by
        rw [hsIn v0 bs hfb]
        have h := firRun_readAddr32 hp hne hWordsAr hOutAr hfun hparams hbody bs
        rw [h]
        cases decodeAddr32 bs with
        | none => simp [hOkM false, hsOut bs]
        | some p => rcases p with ⟨ws, restBs⟩; simp [hOkM true, hsOut restBs]⟩

/-! ### 4.5 `ixvm.codec.read_tag0`, `read_tag2`, `read_tag4` (exact `k = 1` tick) -/

/-- Return a `ParseTagNLayout` success value from `(flVar, valVar, restVar)` (0 ticks). -/
def retTagOkCode (cFalse cTrue cOut : CtorInfo) (hasFlag splitTagToU32 asFieldNat : Bool)
    (flVar valVar restVar : Nat) : Code :=
  let limbBase := if splitTagToU32 then 4294967296 else natLimit
  bindBoolConstCode cFalse cTrue asFieldNat true 90 <|
  .bind 91 (.prim .natMod [.var valVar, .lit (.nat limbBase)]) <|
  .bind 92 (.prim .natDiv [.var valVar, .lit (.nat limbBase)]) <|
  if hasFlag then
    .bind 93 (.ctor cOut [.var 90, .var flVar, .var 91, .var 92, .var restVar]) (.ret (.var 93))
  else
    .bind 93 (.ctor cOut [.var 90, .var 91, .var 92, .var restVar]) (.ret (.var 93))

private theorem firEval_retTagOkCode {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {hasFlag splitTagToU32 asFieldNat : Bool}
    {flVar valVar restVar : Nat} {fl val : Nat} {restBs : List UInt8}
    (hp : FirBoolPins P cFalse cTrue)
    (hOutAr : cOut.arity = if hasFlag then 5 else 4)
    (hflLt : flVar < 90) (hvalLt : valVar < 90) (hrestLt : restVar < 90)
    (hfl : ρ.get? flVar = some (.lit (.nat fl)))
    (hval : ρ.get? valVar = some (.lit (.nat val)))
    (hrest : ρ.get? restVar = some (firByteList cNil cCons restBs)) :
    IxCC.Fir.eval P k ρ J
      (retTagOkCode cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat flVar valVar restVar) =
      .ok (let (lo, hi) := tagLimbs splitTagToU32 val
           if hasFlag then
             .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                         .lit (.nat fl), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]
           else
             .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                         .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]) := by
  unfold retTagOkCode
  rw [firEval_bindBoolConstCode hp]
  rw [firEval_bind_prim (evalRhs_natMod (m := val) (n := if splitTagToU32 then 4294967296 else natLimit)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show valVar ≠ 90 by omega, hval]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := val) (n := if splitTagToU32 then 4294967296 else natLimit)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, show valVar ≠ 91 by omega,
              show valVar ≠ 90 by omega, hval]) rfl)]
  cases hasFlag with
  | true =>
    simp only [↓reduceIte] at hOutAr ⊢
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  .lit (.nat fl),
                  .lit (.nat (val % (if splitTagToU32 then 4294967296 else natLimit))),
                  .lit (.nat (val / (if splitTagToU32 then 4294967296 else natLimit))),
                  firByteList cNil cCons restBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
                show flVar ≠ 92 by omega, show flVar ≠ 91 by omega, show flVar ≠ 90 by omega,
                show restVar ≠ 92 by omega, show restVar ≠ 91 by omega, show restVar ≠ 90 by omega,
                hfl, hrest])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    cases splitTagToU32 <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOutAr ⊢
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  .lit (.nat (val % (if splitTagToU32 then 4294967296 else natLimit))),
                  .lit (.nat (val / (if splitTagToU32 then 4294967296 else natLimit))),
                  firByteList cNil cCons restBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
                show restVar ≠ 92 by omega, show restVar ≠ 91 by omega, show restVar ≠ 90 by omega,
                hrest])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    cases splitTagToU32 <;> rfl

/-- Shared 0-tick Fir body for `decodeTagNTail` + `decodeTagNWide` parameterized by `h ∈ {64, 16, 4}`:
expects `0 = origS`, `1 = rest`, `2 = flag`, `3 = q` (`payload - tagR1 h`) and non-recursive `jFail = 0`. -/
def firCodeTagTail (cNil cCons cFalse cTrue cOut : CtorInfo)
    (hParam : Nat) (hasFlag splitTagToU32 asFieldNat : Bool) : Code :=
  let retOk := retTagOkCode cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat 2 20 21
  .bind 4 (.prim .natBlt [.var 3, .lit (.nat hParam)]) <|
  .case 4
    [ .mk cTrue.key
        (pop1ByteCode cNil cCons 0 1 10 21 <|
         .bind 11 (.prim .natMul [.lit (.nat 256), .var 3]) <|
         .bind 12 (.prim .natAdd [.lit (.nat (tagR1 hParam)), .var 11]) <|
         .bind 20 (.prim .natAdd [.var 12, .var 10]) retOk)
    , .mk cFalse.key
        (.bind 5 (.prim .natSub [.var 3, .lit (.nat hParam)]) <|
         .bind 6 (.prim .natBeq [.var 5, .lit (.nat 0)]) <|
         .case 6
           [ .mk cTrue.key
               -- c = 0: 2 LE bytes
               (pop1ByteCode cNil cCons 0 1 10 11 <|
                pop1ByteCode cNil cCons 0 11 12 21 <|
                .bind 13 (.prim .natMul [.lit (.nat 256), .var 12]) <|
                .bind 14 (.prim .natAdd [.var 10, .var 13]) <|
                .bind 20 (.prim .natAdd [.lit (.nat (tagR2 hParam)), .var 14]) retOk)
           , .mk cFalse.key
               (.bind 7 (.prim .natBeq [.var 5, .lit (.nat 1)]) <|
                .case 7
                  [ .mk cTrue.key
                      -- c = 1: 3 LE bytes
                      (pop1ByteCode cNil cCons 0 1 10 11 <|
                       pop1ByteCode cNil cCons 0 11 12 13 <|
                       pop1ByteCode cNil cCons 0 13 14 21 <|
                       .bind 15 (.prim .natMul [.lit (.nat 256), .var 14]) <|
                       .bind 16 (.prim .natAdd [.var 12, .var 15]) <|
                       .bind 17 (.prim .natMul [.lit (.nat 256), .var 16]) <|
                       .bind 18 (.prim .natAdd [.var 10, .var 17]) <|
                       .bind 20 (.prim .natAdd [.lit (.nat (tagR3 hParam)), .var 18]) retOk)
                  , .mk cFalse.key
                      (.bind 8 (.prim .natBeq [.var 5, .lit (.nat 2)]) <|
                       .case 8
                         [ .mk cTrue.key
                             -- c = 2: 4 LE bytes
                             (popWordLECode cNil cCons 0 1 18 21 50 <|
                              .bind 20 (.prim .natAdd [.lit (.nat (tagR4 hParam)), .var 18]) retOk)
                         , .mk cFalse.key
                             (.bind 9 (.prim .natBeq [.var 5, .lit (.nat 3)]) <|
                              .case 9
                                [ .mk cTrue.key
                                    -- c = 3: 8 LE bytes + u64 overflow check
                                    (popWordLECode cNil cCons 0 1 18 19 50 <|
                                     popWordLECode cNil cCons 0 19 22 21 50 <|
                                     .bind 23 (.prim .natMul [.lit (.nat 4294967296), .var 22]) <|
                                     .bind 24 (.prim .natAdd [.var 18, .var 23]) <|
                                     .bind 20 (.prim .natAdd [.lit (.nat (tagR5 hParam)), .var 24]) <|
                                     .bind 25 (.prim .natBlt [.var 20, .lit (.nat u64Limit)]) <|
                                     .case 25
                                       [ .mk cTrue.key retOk
                                       , .mk cFalse.key (.jmp 0 []) ]
                                       none)
                                , .mk cFalse.key (.jmp 0 []) ]
                                none) ]
                         none) ]
                  none) ]
           none) ]
    none

private theorem firEval_tagTail_c2 {P : Program} {k : Nat} {ρ ρ0 : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {failBody : Code}
    {hParam : Nat} {hasFlag splitTagToU32 asFieldNat : Bool}
    {flag : Nat} {restBs : List UInt8}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = if hasFlag then 5 else 4)
    (h1 : ρ.get? 1 = some (firByteList cNil cCons restBs))
    (h2 : ρ.get? 2 = some (.lit (.nat flag))) :
    IxCC.Fir.eval P k ρ
      ({ id := 0, charged := false, env := ρ0, params := [], body := failBody, isRec := false } :: J)
      (popWordLECode cNil cCons 0 1 18 21 50 <|
       .bind 20 (.prim .natAdd [.lit (.nat (tagR4 hParam)), .var 18])
         (retTagOkCode cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat 2 20 21)) =
      match (decodeU64LE 4 restBs).map fun (x, r) => (tagR4 hParam + x, r) with
      | some (val, tailBs) =>
        .ok (let (lo, hi) := tagLimbs splitTagToU32 val
             if hasFlag then
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           .lit (.nat flag), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons tailBs]
             else
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons tailBs])
      | none => IxCC.Fir.eval P k ρ0 J failBody := by
  rcases split4_bytes restBs with hlt | ⟨b0, b1, b2, b3, rest4, rfl⟩
  · rw [decodeU64LE_4_short hlt, firEval_popWordLE_short (bs := restBs) hne (by omega) h1 hlt]; rfl
  · obtain ⟨ρ', hK', hw18, hr21, hEv⟩ := firEval_popWordLE_ok (ρ := ρ) (sVar := 1) (wVar := 18) (rVar := 21) (tmp := 50)
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (rest := rest4)
      hne (by omega) (by omega) (by omega) h1
    rw [hEv]
    rw [firEval_bind_prim (evalRhs_natAdd rfl (by simp [Arg.eval, hw18]; rfl))]
    have hfl' : ρ'.get? 2 = some (.lit (.nat flag)) := by
      rw [hK' 2 (by omega) (by omega) (by omega)]; exact h2
    simpa [decodeU64LE_4, CodecPrimSpec.packLE_4] using
      firEval_retTagOkCode hp hOutAr (by omega) (by omega) (by omega)
        (by simp [IxCC.Src.NatMap.get?_insert, hfl'])
        (by simp [IxCC.Src.NatMap.get?_insert_self])
        (by simp [IxCC.Src.NatMap.get?_insert, hr21])

private theorem decodeTagNWide_3_of_8 (r5Val lim : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest8 : List UInt8) :
    (match decodeU64LE 8 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest8) with
     | some (x, r) => if r5Val + x < lim then some (r5Val + x, r) else none
     | none => none) =
      if r5Val + packLE [b0, b1, b2, b3, b4, b5, b6, b7] < lim then
        some (r5Val + packLE [b0, b1, b2, b3, b4, b5, b6, b7], rest8)
      else none := rfl

private theorem firEval_tagTail_c3 {P : Program} {k : Nat} {ρ ρ0 : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {failBody : Code}
    {hParam : Nat} {hasFlag splitTagToU32 asFieldNat : Bool}
    {flag : Nat} {restBs : List UInt8}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = if hasFlag then 5 else 4)
    (h1 : ρ.get? 1 = some (firByteList cNil cCons restBs))
    (h2 : ρ.get? 2 = some (.lit (.nat flag))) :
    IxCC.Fir.eval P k ρ
      ({ id := 0, charged := false, env := ρ0, params := [], body := failBody, isRec := false } :: J)
      (popWordLECode cNil cCons 0 1 18 19 50 <|
       popWordLECode cNil cCons 0 19 22 21 50 <|
       .bind 23 (.prim .natMul [.lit (.nat 4294967296), .var 22]) <|
       .bind 24 (.prim .natAdd [.var 18, .var 23]) <|
       .bind 20 (.prim .natAdd [.lit (.nat (tagR5 hParam)), .var 24]) <|
       .bind 25 (.prim .natBlt [.var 20, .lit (.nat u64Limit)]) <|
       .case 25
         [ .mk cTrue.key (retTagOkCode cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat 2 20 21)
         , .mk cFalse.key (.jmp 0 []) ]
         none) =
      match (match decodeU64LE 8 restBs with
             | some (x, r) => if tagR5 hParam + x < u64Limit then some (tagR5 hParam + x, r) else none
             | none => none) with
      | some (val, tailBs) =>
        .ok (let (lo, hi) := tagLimbs splitTagToU32 val
             if hasFlag then
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           .lit (.nat flag), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons tailBs]
             else
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons tailBs])
      | none => IxCC.Fir.eval P k ρ0 J failBody := by
  generalize tagR5 hParam = r5Val
  generalize u64Limit = lim
  rcases split4_bytes restBs with hlt | ⟨b0, b1, b2, b3, rest4, rfl⟩
  · rw [decodeU64LE_8_short (by omega), firEval_popWordLE_short (bs := restBs) hne (by omega) h1 hlt]
  · obtain ⟨ρ1, hK1, hw18, hr19, hEv1⟩ := firEval_popWordLE_ok (ρ := ρ) (sVar := 1) (wVar := 18) (rVar := 19) (tmp := 50)
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (rest := rest4)
      hne (by omega) (by omega) (by omega) h1
    rw [hEv1]
    rcases split4_bytes rest4 with hlt2 | ⟨b4, b5, b6, b7, rest8, rfl⟩
    · rw [decodeU64LE_8_short (by simp only [List.length_cons]; omega),
          firEval_popWordLE_short (bs := rest4) hne (by omega) hr19 hlt2]
    · obtain ⟨ρ2, hK2, hw22, hr21, hEv2⟩ := firEval_popWordLE_ok (ρ := ρ1) (sVar := 19) (wVar := 22) (rVar := 21) (tmp := 50)
        (b0 := b4) (b1 := b5) (b2 := b6) (b3 := b7) (rest := rest8)
        hne (by omega) (by omega) (by omega) hr19
      rw [hEv2]
      have hw18' : ρ2.get? 18 = some (.lit (.nat (packU32LE b0 b1 b2 b3))) := by
        rw [hK2 18 (by omega) (by omega) (by omega)]; exact hw18
      have hfl' : ρ2.get? 2 = some (.lit (.nat flag)) := by
        rw [hK2 2 (by omega) (by omega) (by omega), hK1 2 (by omega) (by omega) (by omega)]; exact h2
      rw [firEval_bind_prim (evalRhs_natMul rfl (by simp [Arg.eval, hw22]; rfl))]
      rw [firEval_bind_prim (evalRhs_natAdd (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, hw18']; rfl)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
      rw [firEval_bind_prim (evalRhs_natAdd rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
      rw [firEval_bind_prim (evalRhs_natBlt hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      have hpack8 : packU32LE b0 b1 b2 b3 + 4294967296 * packU32LE b4 b5 b6 b7 =
          packLE [b0, b1, b2, b3, b4, b5, b6, b7] := by
        rw [CodecPrimSpec.packLE_8]; unfold packU32LE natLimit; omega
      rw [decodeTagNWide_3_of_8, hpack8]
      generalize packLE [b0, b1, b2, b3, b4, b5, b6, b7] = x8
      by_cases hov : r5Val + x8 < lim
      · have hovB : Nat.blt (r5Val + x8) lim = true := Nat.ble_eq_true_of_le hov
        have hite : (if r5Val + x8 < lim then some (r5Val + x8, rest8) else none) =
            some (r5Val + x8, rest8) := by simp only [hov, ↓reduceIte]
        rw [hovB, hite]
        simp only [↓reduceIte]
        exact firEval_retTagOkCode hp hOutAr (by omega) (by omega) (by omega)
          (by simp [IxCC.Src.NatMap.get?_insert, hfl'])
          (by simp [IxCC.Src.NatMap.get?_insert])
          (by simp [IxCC.Src.NatMap.get?_insert, hr21])
      · have hovB : Nat.blt (r5Val + x8) lim = false := by
          unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => hov (Nat.le_of_ble_eq_true hc)
        have hite : (if r5Val + x8 < lim then some (r5Val + x8, rest8) else none) = none := by
          simp only [hov, ↓reduceIte]
        rw [hovB, hite]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [firEval_jmp_head_nonrec rfl rfl]; rfl

private theorem firEval_tagTail {P : Program} {k : Nat} {ρ ρ0 : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {failBody : Code}
    {hParam : Nat} {hasFlag splitTagToU32 asFieldNat : Bool}
    {flag q : Nat} {restBs : List UInt8}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = if hasFlag then 5 else 4)
    (h1 : ρ.get? 1 = some (firByteList cNil cCons restBs))
    (h2 : ρ.get? 2 = some (.lit (.nat flag)))
    (h3 : ρ.get? 3 = some (.lit (.nat q))) :
    IxCC.Fir.eval P k ρ
      ({ id := 0, charged := false, env := ρ0, params := [], body := failBody, isRec := false } :: J)
      (firCodeTagTail cNil cCons cFalse cTrue cOut hParam hasFlag splitTagToU32 asFieldNat) =
      match decodeTagNTail q hParam restBs with
      | some (val, tailBs) =>
        .ok (let (lo, hi) := tagLimbs splitTagToU32 val
             if hasFlag then
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           .lit (.nat flag), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons tailBs]
             else
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons tailBs])
      | none => IxCC.Fir.eval P k ρ0 J failBody := by
  unfold firCodeTagTail decodeTagNTail
  rw [firEval_bind_prim (evalRhs_natBlt hp (by simp [Arg.eval, h3]; rfl) rfl)]
  rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
  by_cases hq : q < hParam
  · have hqB : Nat.blt q hParam = true := Nat.ble_eq_true_of_le hq
    simp only [hq, hqB, ↓reduceIte]
    cases restBs with
    | nil =>
      rw [firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert, h1]),
          firEval_jmp_head_nonrec rfl rfl]; rfl
    | cons lo rest2 =>
      rw [firEval_pop1Byte_cons (b := lo) (rest := rest2) hne (by omega)
            (by simp [IxCC.Src.NatMap.get?_insert, h1])]
      rw [firEval_bind_prim (evalRhs_natMul rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h3]; rfl))]
      rw [firEval_bind_prim (evalRhs_natAdd rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
      rw [firEval_bind_prim (evalRhs_natAdd (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl))]
      exact firEval_retTagOkCode hp hOutAr (by omega) (by omega) (by omega)
        (by simp [IxCC.Src.NatMap.get?_insert, h2])
        (by simp [IxCC.Src.NatMap.get?_insert_self])
        (by simp [IxCC.Src.NatMap.get?_insert])
  · have hqB : Nat.blt q hParam = false := by
      unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => hq (Nat.le_of_ble_eq_true hc)
    simp only [hq, hqB, Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h3]; rfl) rfl)]
    generalize hcDef : q - hParam = c
    unfold decodeTagNWide
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    rcases c with _ | _ | _ | _ | c4
    · -- c = 0
      simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte]
      rcases restBs with _ | ⟨b0, _ | ⟨b1, rest2⟩⟩
      · rw [firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_jmp_head_nonrec rfl rfl]; rfl
      · rw [firEval_pop1Byte_cons (b := b0) (rest := []) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
            firEval_jmp_head_nonrec rfl rfl]; rfl
      · rw [firEval_pop1Byte_cons (b := b0) (rest := b1 :: rest2) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_pop1Byte_cons (b := b1) (rest := rest2) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert_self])]
        rw [firEval_bind_prim (evalRhs_natMul rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl))]
        rw [firEval_bind_prim (evalRhs_natAdd (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
        rw [firEval_bind_prim (evalRhs_natAdd rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
        simpa [decodeU64LE_2, CodecPrimSpec.packLE_2] using firEval_retTagOkCode hp hOutAr (by omega) (by omega) (by omega)
          (by simp [IxCC.Src.NatMap.get?_insert, h2])
          (by simp [IxCC.Src.NatMap.get?_insert_self])
          (by simp [IxCC.Src.NatMap.get?_insert])
    · -- c = 1
      simp only [show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [show Nat.beq 1 1 = true from rfl, ↓reduceIte]
      rcases restBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest3⟩⟩⟩
      · rw [firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_jmp_head_nonrec rfl rfl]; rfl
      · rw [firEval_pop1Byte_cons (b := b0) (rest := []) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
            firEval_jmp_head_nonrec rfl rfl]; rfl
      · rw [firEval_pop1Byte_cons (b := b0) (rest := [b1]) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_pop1Byte_cons (b := b1) (rest := []) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert_self]),
            firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
            firEval_jmp_head_nonrec rfl rfl]; rfl
      · rw [firEval_pop1Byte_cons (b := b0) (rest := b1 :: b2 :: rest3) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert, h1]),
            firEval_pop1Byte_cons (b := b1) (rest := b2 :: rest3) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert_self]),
            firEval_pop1Byte_cons (b := b2) (rest := rest3) hne (by omega)
              (by simp [IxCC.Src.NatMap.get?_insert_self])]
        rw [firEval_bind_prim (evalRhs_natMul rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl))]
        rw [firEval_bind_prim (evalRhs_natAdd (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
        rw [firEval_bind_prim (evalRhs_natMul rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
        rw [firEval_bind_prim (evalRhs_natAdd (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
        rw [firEval_bind_prim (evalRhs_natAdd rfl (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl))]
        have hp3 : b0.toNat + 256 * (b1.toNat + 256 * b2.toNat) = packLE [b0, b1, b2] := by
          rw [CodecPrimSpec.packLE_3]; omega
        rw [hp3]
        simpa [decodeU64LE_3] using firEval_retTagOkCode hp hOutAr (by omega) (by omega) (by omega)
          (by simp [IxCC.Src.NatMap.get?_insert, h2])
          (by simp [IxCC.Src.NatMap.get?_insert_self])
          (by simp [IxCC.Src.NatMap.get?_insert])
    · -- c = 2
      simp only [show Nat.beq 2 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [show Nat.beq 2 1 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [show Nat.beq 2 2 = true from rfl, ↓reduceIte]
      exact firEval_tagTail_c2 hp hne hOutAr
        (by simp [IxCC.Src.NatMap.get?_insert, h1]) (by simp [IxCC.Src.NatMap.get?_insert, h2])
    · -- c = 3
      simp only [show Nat.beq 3 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [show Nat.beq 3 1 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [show Nat.beq 3 3 = true from rfl, ↓reduceIte]
      exact firEval_tagTail_c3 hp hne hOutAr
        (by simp [IxCC.Src.NatMap.get?_insert, h1]) (by simp [IxCC.Src.NatMap.get?_insert, h2])
    · -- c ≥ 4
      have hb0 : Nat.beq (c4 + 1 + 1 + 1 + 1) 0 = false := rfl
      have hb1 : Nat.beq (c4 + 1 + 1 + 1 + 1) 1 = false := rfl
      have hb2 : Nat.beq (c4 + 1 + 1 + 1 + 1) 2 = false := rfl
      have hb3 : Nat.beq (c4 + 1 + 1 + 1 + 1) 3 = false := rfl
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      simp only [hb3, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_jmp_head_nonrec rfl rfl]; rfl

/-- Canonical O(1) Fir body for `ixvm.codec.read_tag0` (param `[0 = s]`, `k = 1` tick). -/
def firCodeReadTag0 (cNil cCons cFalse cTrue cOut : CtorInfo)
    (hasFlag splitTagToU32 asFieldNat : Bool) : Code :=
  let failBody : Code :=
    bindBoolConstCode cFalse cTrue asFieldNat false 90 <|
    if hasFlag then
      .bind 93 (.ctor cOut [.var 90, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 0]) (.ret (.var 93))
    else
      .bind 93 (.ctor cOut [.var 90, .lit (.nat 0), .lit (.nat 0), .var 0]) (.ret (.var 93))
  .jp 0 [] false failBody <|
    pop1ByteCode cNil cCons 0 0 30 1 <|
    .bind 2 (.prim .natAdd [.lit (.nat 0), .lit (.nat 0)]) <|
    .bind 31 (.prim .natBlt [.var 30, .lit (.nat 128)]) <|
    .case 31
      [ .mk cTrue.key
          (retTagOkCode cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat 2 30 1)
      , .mk cFalse.key
          (.bind 3 (.prim .natSub [.var 30, .lit (.nat 128)])
            (firCodeTagTail cNil cCons cFalse cTrue cOut 64 hasFlag splitTagToU32 asFieldNat)) ]
      none

/-- Canonical O(1) Fir body for `ixvm.codec.read_tag2` (`div=64, r1=32, h=16`) or
`ixvm.codec.read_tag4` (`div=16, r1=8, h=4`) (param `[0 = s]`, `k = 1` tick). -/
def firCodeReadTagF (cNil cCons cFalse cTrue cOut : CtorInfo)
    (hParam : Nat) (splitTagToU32 asFieldNat : Bool) : Code :=
  let failBody : Code :=
    bindBoolConstCode cFalse cTrue asFieldNat false 90 <|
    .bind 93 (.ctor cOut [.var 90, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 0]) (.ret (.var 93))
  let payloadMod := 4 * hParam
  let r1 := 2 * hParam
  .jp 0 [] false failBody <|
    pop1ByteCode cNil cCons 0 0 30 1 <|
    .bind 2  (.prim .natDiv [.var 30, .lit (.nat payloadMod)]) <|
    .bind 31 (.prim .natMod [.var 30, .lit (.nat payloadMod)]) <|
    .bind 32 (.prim .natBlt [.var 31, .lit (.nat r1)]) <|
    .case 32
      [ .mk cTrue.key
          (retTagOkCode cFalse cTrue cOut true splitTagToU32 asFieldNat 2 31 1)
      , .mk cFalse.key
          (.bind 3 (.prim .natSub [.var 31, .lit (.nat r1)])
            (firCodeTagTail cNil cCons cFalse cTrue cOut hParam true splitTagToU32 asFieldNat)) ]
      none

theorem firRun_readTag0 {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {hasFlag splitTagToU32 asFieldNat : Bool}
    {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = if hasFlag then 5 else 4)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTag0 cNil cCons cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat)
    (bs : List UInt8) :
    IxCC.Fir.run P 1 g [firByteList cNil cCons bs] = .ok
      (match decodeTagN0 bs with
       | some (val, restBs) =>
         let (lo, hi) := tagLimbs splitTagToU32 val
         if hasFlag then
           .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                       .lit (.nat 0), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]
         else
           .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                       .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]
       | none =>
         if hasFlag then
           .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                       .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]
         else
           .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                       .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeReadTag0]
  rw [firEval_jp_nonrec]
  have hFail : IxCC.Fir.eval P 0 (IxCC.Src.NatMap.leaf.insert 0 (firByteList cNil cCons bs)) []
      (bindBoolConstCode cFalse cTrue asFieldNat false 90 <|
        if hasFlag then
          .bind 93 (.ctor cOut [.var 90, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 0]) (.ret (.var 93))
        else
          .bind 93 (.ctor cOut [.var 90, .lit (.nat 0), .lit (.nat 0), .var 0]) (.ret (.var 93))) =
      .ok (if hasFlag then
             .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                         .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]
           else
             .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                         .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]) := by
    rw [firEval_bindBoolConstCode hp]
    cases hasFlag with
    | true =>
      simp only [↓reduceIte] at hOutAr ⊢
      rw [firEval_bind_ctor
            (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                    .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hOutAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOutAr ⊢
      rw [firEval_bind_ctor
            (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                    .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hOutAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
  cases bs with
  | nil =>
    rw [firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_jmp_head_nonrec rfl rfl]
    unfold decodeTagN0
    exact hFail
  | cons b rest =>
    rw [firEval_pop1Byte_cons (b := b) (rest := rest) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    rw [firEval_bind_prim (evalRhs_natAdd rfl rfl)]
    rw [firEval_bind_prim (evalRhs_natBlt hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    unfold decodeTagN0
    by_cases h128 : b.toNat < 128
    · have h128B : Nat.blt b.toNat 128 = true := Nat.ble_eq_true_of_le h128
      simp only [h128, h128B, ↓reduceIte]
      exact firEval_retTagOkCode hp hOutAr (by omega) (by omega) (by omega)
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
    · have h128B : Nat.blt b.toNat 128 = false := by
        unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => h128 (Nat.le_of_ble_eq_true hc)
      simp only [h128, h128B, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_tagTail hp hne hOutAr
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      cases decodeTagNTail (b.toNat - 128) 64 rest with
      | none => exact hFail
      | some p => rfl

private theorem firRun_readTagF {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {hParam : Nat} {splitTagToU32 asFieldNat : Bool}
    {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = 5)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTagF cNil cCons cFalse cTrue cOut hParam splitTagToU32 asFieldNat)
    (bs : List UInt8) :
    IxCC.Fir.run P 1 g [firByteList cNil cCons bs] = .ok
      (match bs with
       | [] =>
         .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                     .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons []]
       | b :: rest =>
         let fl := b.toNat / (4 * hParam)
         let p := b.toNat % (4 * hParam)
         match (if p < 2 * hParam then some (fl, p, rest)
                else (decodeTagNTail (p - 2 * hParam) hParam rest).map fun (v, r) => (fl, v, r)) with
         | some (fl', val, restBs) =>
           let (lo, hi) := tagLimbs splitTagToU32 val
           .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                       .lit (.nat fl'), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]
         | none =>
           .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                       .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons (b :: rest)]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeReadTagF]
  rw [firEval_jp_nonrec]
  have hFail : IxCC.Fir.eval P 0 (IxCC.Src.NatMap.leaf.insert 0 (firByteList cNil cCons bs)) []
      (bindBoolConstCode cFalse cTrue asFieldNat false 90 <|
        .bind 93 (.ctor cOut [.var 90, .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), .var 0]) (.ret (.var 93))) =
      .ok (.ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                       .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]) := by
    rw [firEval_bindBoolConstCode hp]
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                  .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hOutAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
  cases bs with
  | nil =>
    rw [firEval_pop1Byte_nil (by simp [IxCC.Src.NatMap.get?_insert_self]),
        firEval_jmp_head_nonrec rfl rfl]
    exact hFail
  | cons b rest =>
    rw [firEval_pop1Byte_cons (b := b) (rest := rest) hne (by omega) (by simp [IxCC.Src.NatMap.get?_insert_self])]
    rw [firEval_bind_prim (evalRhs_natDiv (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_bind_prim (evalRhs_natMod (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_bind_prim (evalRhs_natBlt hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    by_cases hpLt : b.toNat % (4 * hParam) < 2 * hParam
    · have hpLtB : Nat.blt (b.toNat % (4 * hParam)) (2 * hParam) = true := Nat.ble_eq_true_of_le hpLt
      simp only [hpLt, hpLtB, ↓reduceIte]
      exact firEval_retTagOkCode hp (by simpa using hOutAr) (by omega) (by omega) (by omega)
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
    · have hpLtB : Nat.blt (b.toNat % (4 * hParam)) (2 * hParam) = false := by
        unfold Nat.blt; exact Bool.eq_false_iff.mpr fun hc => hpLt (Nat.le_of_ble_eq_true hc)
      simp only [hpLt, hpLtB, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_tagTail hp hne (by simpa using hOutAr)
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
            (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      cases decodeTagNTail (b.toNat % (4 * hParam) - 2 * hParam) hParam rest with
      | none => exact hFail
      | some p => rfl

/-- Canonical O(1) Fir body for `ixvm.codec.read_tag2` (`k = 1` tick). -/
def firCodeReadTag2 (cNil cCons cFalse cTrue cOut : CtorInfo) (splitTagToU32 asFieldNat : Bool) : Code :=
  firCodeReadTagF cNil cCons cFalse cTrue cOut 16 splitTagToU32 asFieldNat

/-- Canonical O(1) Fir body for `ixvm.codec.read_tag4` (`k = 1` tick). -/
def firCodeReadTag4 (cNil cCons cFalse cTrue cOut : CtorInfo) (splitTagToU32 asFieldNat : Bool) : Code :=
  firCodeReadTagF cNil cCons cFalse cTrue cOut 4 splitTagToU32 asFieldNat

theorem firRun_readTag2 {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {splitTagToU32 asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 5)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTag2 cNil cCons cFalse cTrue cOut splitTagToU32 asFieldNat)
    (bs : List UInt8) :
    IxCC.Fir.run P 1 g [firByteList cNil cCons bs] = .ok
      (match decodeTagN2 bs with
       | some (fl, val, restBs) =>
         let (lo, hi) := tagLimbs splitTagToU32 val
         .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                     .lit (.nat fl), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]
       | none =>
         .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                     .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]) := by
  have h := firRun_readTagF (hParam := 16) hp hne hOutAr hfun hparams hbody bs
  cases bs <;> simpa [decodeTagN2] using h

theorem firRun_readTag4 {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {splitTagToU32 asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 5)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTag4 cNil cCons cFalse cTrue cOut splitTagToU32 asFieldNat)
    (bs : List UInt8) :
    IxCC.Fir.run P 1 g [firByteList cNil cCons bs] = .ok
      (match decodeTagN4 bs with
       | some (fl, val, restBs) =>
         let (lo, hi) := tagLimbs splitTagToU32 val
         .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                     .lit (.nat fl), .lit (.nat lo), .lit (.nat hi), firByteList cNil cCons restBs]
       | none =>
         .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                     .lit (.nat 0), .lit (.nat 0), .lit (.nat 0), firByteList cNil cCons bs]) := by
  have h := firRun_readTagF (hParam := 4) hp hne hOutAr hfun hparams hbody bs
  cases bs <;> simpa [decodeTagN4] using h

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.read_tag0` (`k = 1` tick).** -/
def concreteEntry_readTag0 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = if hasFlag then 5 else 4)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTag0 cNil cCons cFalse cTrue cOut hasFlag splitTagToU32 asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn) (sOut : StreamOutBridge P cert s.world rRest)
    (hsIn : FirStreamInMatches sIn cNil cCons) (hsOut : FirStreamOutMatches sOut cNil cCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag0" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut false)))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag0 :=
  CertifiedBindingEntry.ofReadTag0 fc hchk hslots sIn sOut L hwf hParam hRet
    fun v0 bs hfb =>
      ⟨1, hSlack, by
        rw [hsIn v0 bs hfb]
        have h := firRun_readTag0 hp hne hOutAr hfun hparams hbody bs
        rw [h]
        cases decodeTagN0 bs with
        | none => cases hasFlag <;> simp [ParseTagNLayout.firVal, hOkM false, hsOut]
        | some p => rcases p with ⟨val, restBs⟩; cases hasFlag <;> simp [ParseTagNLayout.firVal, hOkM true, hsOut]⟩

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.read_tag2` (`k = 1` tick).** -/
def concreteEntry_readTag2 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = 5)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTag2 cNil cCons cFalse cTrue cOut splitTagToU32 asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn) (sOut : StreamOutBridge P cert s.world rRest)
    (hsIn : FirStreamInMatches sIn cNil cCons) (hsOut : FirStreamOutMatches sOut cNil cCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag2" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag2 :=
  CertifiedBindingEntry.ofReadTag2 fc hchk hslots sIn sOut L hwf hParam hRet
    fun v0 bs hfb =>
      ⟨1, hSlack, by
        rw [hsIn v0 bs hfb]
        have h := firRun_readTag2 hp hne hOutAr hfun hparams hbody bs
        rw [h]
        cases decodeTagN2 bs with
        | none => simp [ParseTagNLayout.firVal, hOkM false, hsOut]
        | some p => rcases p with ⟨fl, val, restBs⟩; simp [ParseTagNLayout.firVal, hOkM true, hsOut]⟩

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.read_tag4` (`k = 1` tick).** -/
def concreteEntry_readTag4 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {sNm : String}
    {slope slack maxDepth : Nat} {rIn rOk rRest : Rep} {dOut idx bNum : Nat}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {splitTagToU32 asFieldNat : Bool} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack) (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hOutAr : cOut.arity = 5)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeReadTag4 cNil cCons cFalse cTrue cOut splitTagToU32 asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn) (sOut : StreamOutBridge P cert s.world rRest)
    (hsIn : FirStreamInMatches sIn cNil cCons) (hsOut : FirStreamOutMatches sOut cNil cCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry true splitTagToU32 rOk bNum rRest)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat)
    (hwf : WorldHasFn s.world (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call "IxCodec::read_tag4" (some []) [sIn.unwrapExpr sNm])
        (mkTagResultBody L sOut true)))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag4 :=
  CertifiedBindingEntry.ofReadTag4 fc hchk hslots sIn sOut L hwf hParam hRet
    fun v0 bs hfb =>
      ⟨1, hSlack, by
        rw [hsIn v0 bs hfb]
        have h := firRun_readTag4 hp hne hOutAr hfun hparams hbody bs
        rw [h]
        cases decodeTagN4 bs with
        | none => simp [ParseTagNLayout.firVal, hOkM false, hsOut]
        | some p => rcases p with ⟨fl, val, restBs⟩; simp [ParseTagNLayout.firVal, hOkM true, hsOut]⟩

/-! ### 4.6 `ixvm.codec.skip_bytes_n` (recursive `.jp`, exact `k = Nat.min n bs.length + 1` ticks) -/

/-- Canonical recursive-`.jp` Fir body for `ixvm.codec.skip_bytes_n` (params `[0 = n, 1 = s]`).
Preserves original `s` (`var 1`) on short buffer (`ok = false`). -/
def firCodeSkipBytesN (cNil cCons cFalse cTrue cOut : CtorInfo) (asFieldNat : Bool) : Code :=
  let loopBody : Code :=
    .bind 4 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
    .case 4
      [ .mk cTrue.key
          (bindBoolConstCode cFalse cTrue asFieldNat true 5 <|
           .bind 6 (.ctor cOut [.var 5, .var 3]) (.ret (.var 6)))
      , .mk cFalse.key
          (.case 3
            [ .mk cNil.key
                (bindBoolConstCode cFalse cTrue asFieldNat false 5 <|
                 .bind 6 (.ctor cOut [.var 5, .var 1]) (.ret (.var 6)))
            , .mk cCons.key
                (.bind 5 (.prim .natSub [.var 2, .lit (.nat 1)]) <|
                 .bind 6 (.proj 3 cCons.key 1) <|
                 .jmp 0 [.var 5, .var 6]) ]
            none) ]
      none
  .jp 0 [2, 3] true loopBody (.jmp 0 [.var 0, .var 1])

private theorem firEval_skipBytesNLoop {P : Program} {ρj : Env}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {origBs : List UInt8}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hOrig : ρj.get? 1 = some (firByteList cNil cCons origBs)) :
    let loopBody : Code :=
      .bind 4 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
      .case 4
        [ .mk cTrue.key
            (bindBoolConstCode cFalse cTrue asFieldNat true 5 <|
             .bind 6 (.ctor cOut [.var 5, .var 3]) (.ret (.var 6)))
        , .mk cFalse.key
            (.case 3
              [ .mk cNil.key
                  (bindBoolConstCode cFalse cTrue asFieldNat false 5 <|
                   .bind 6 (.ctor cOut [.var 5, .var 1]) (.ret (.var 6)))
              , .mk cCons.key
                  (.bind 5 (.prim .natSub [.var 2, .lit (.nat 1)]) <|
                   .bind 6 (.proj 3 cCons.key 1) <|
                   .jmp 0 [.var 5, .var 6]) ]
              none) ]
        none
    ∀ (n : Nat) (curBs : List UInt8),
      IxCC.Fir.eval P (Nat.min n curBs.length)
        (IxCC.Fir.bindAll ρj [2, 3] [.lit (.nat n), firByteList cNil cCons curBs])
        [{ id := 0, charged := true, env := ρj, params := [2, 3], body := loopBody, isRec := true }]
        loopBody =
        .ok (match CodecPrimSpec.skipBytesN n curBs with
             | some restBs =>
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           firByteList cNil cCons restBs]
             | none =>
               .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                           firByteList cNil cCons origBs]) := by
  intro loopBody n
  induction n with
  | zero =>
    intro curBs
    dsimp only [loopBody, IxCC.Fir.bindAll]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte]
    rw [firEval_bindBoolConstCode hp]
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  firByteList cNil cCons curBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp [CodecPrimSpec.skipBytesN]
  | succ m ih =>
    intro curBs
    dsimp only [loopBody, IxCC.Fir.bindAll]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq (m + 1) 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases curBs with
    | nil =>
      rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
      rw [firEval_bindBoolConstCode hp]
      rw [firEval_bind_ctor
            (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                    firByteList cNil cCons origBs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hOrig])
            (by simp [hOutAr])]
      rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      rfl
    | cons b rest =>
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
      rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons rest)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      have hmin : Nat.min (m + 1) (b :: rest).length = Nat.min m rest.length + 1 := by
        simp [List.length_cons]
      rw [hmin]
      rw [firEval_jmp_head_rec_charged
            (vs := [.lit (.nat m), firByteList cNil cCons rest])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
      simpa [CodecPrimSpec.skipBytesN, List.length_cons, Nat.succ_le_succ_iff] using ih rest

theorem firRun_skipBytesN {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeSkipBytesN cNil cCons cFalse cTrue cOut asFieldNat)
    (n : Nat) (bs : List UInt8) :
    IxCC.Fir.run P (Nat.min n bs.length + 1) g [.lit (.nat n), firByteList cNil cCons bs] =
      .ok (match CodecPrimSpec.skipBytesN n bs with
           | some restBs =>
             .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                         firByteList cNil cCons restBs]
           | none =>
             .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                         firByteList cNil cCons bs]) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeSkipBytesN]
  rw [firEval_jp_rec]
  rw [firEval_jmp_head_rec_uncharged
        (vs := [.lit (.nat n), firByteList cNil cCons bs])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
  exact firEval_skipBytesNLoop hp hne hOutAr (by simp [IxCC.Src.NatMap.get?_insert_self]) n bs

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.skip_bytes_n`
(exact `k = Nat.min n bs.length + 1 ≤ 8*(d'+1) + 1` ticks; requires `7 ≤ slope, 1 ≤ slack`).** -/
def concreteEntry_skipBytesN {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {nNm sNm : String}
    {slope slack maxDepth : Nat} {bIn : Nat} {rIn rOk rRest : Rep} {dOut idx : Nat}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hSlope : 7 ≤ slope) (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeSkipBytesN cNil cCons cFalse cTrue cOut asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn) (sRest : StreamOutBridge P cert s.world rRest)
    (hsIn : FirStreamInMatches sIn cNil cCons) (hsRest : FirStreamOutMatches sRest cNil cCons)
    (L : SkipResLayout P cert dOut cOut idx entry rOk rRest)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (Lower.ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecSkipBytesN :=
  CertifiedBindingEntry.ofSkipBytesN fc hchk hslots sIn sRest L hns hwf hParam hRet
    fun d' n vS bs _ hfb hMin =>
      ⟨Nat.min n bs.length + 1,
       by have hmul : 8 * (d' + 1) ≤ (slope + 1) * (d' + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega,
       by rw [hsIn vS bs hfb]
          have h := firRun_skipBytesN hp hne hOutAr hfun hparams hbody n bs
          rw [h]
          cases CodecPrimSpec.skipBytesN n bs with
          | none => simp [hOkM false, hsRest]
          | some restBs => simp [hOkM true, hsRest]⟩

/-! ### 4.7 `ixvm.codec.read_bytes_slice` (2 recursive `.jp`s, `k ≤ 2 * Nat.min n bs.length + 1` ticks) -/

/-- Helper lemma: jumping to the 2nd entry (`j = 0`, uncharged) when the head entry has `id = 1`. -/
private theorem firEval_jmp_second_rec_uncharged {P : Program} {k : Nat} {ρ ρ0 : Env}
    {eHead : IxCC.Fir.JEntry} {rest : List IxCC.Fir.JEntry}
    {j : IxCC.Fir.JoinId} {ps : List IxCC.Fir.Var} {b : Code} {as : List Arg} {vs : List Val}
    (hNe : eHead.id ≠ j)
    (hargs : IxCC.Fir.evalArgs ρ as = some vs) (hlen : vs.length = ps.length) :
    IxCC.Fir.eval P k ρ
        (eHead :: { id := j, charged := false, env := ρ0, params := ps, body := b, isRec := true } :: rest)
        (.jmp j as) =
      IxCC.Fir.eval P k (IxCC.Fir.bindAll ρ0 ps vs)
        ({ id := j, charged := true, env := ρ0, params := ps, body := b, isRec := true } :: rest) b := by
  have hlk : IxCC.Fir.lookupJ j
      (eHead :: { id := j, charged := false, env := ρ0, params := ps, body := b, isRec := true } :: rest) =
      some ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := true }, rest) := by
    simp [IxCC.Fir.lookupJ, hNe]
  rw [IxCC.Fir.eval]
  split
  · next e' rest' vs' h1 h2 =>
    rw [hlk] at h1; rw [hargs] at h2
    cases h1; cases h2
    simp only [hlen, Bool.false_eq_true, IxCC.Fir.JEntry.after, ↓reduceIte, ↓reduceDIte]
  · next h =>
    exfalso; exact h _ _ _ hlk hargs

/-- Canonical 2-join-point Fir body for `ixvm.codec.read_bytes_slice` (params `[0 = n, 1 = s]`):
- `j = 0` (`revLoop`): reverses `acc` (`var 5`) onto `out` (`var 6`) and returns `{ ok := true, bytes := out, rest := var 7 }`.
- `j = 1` (`takeLoop`): peels `rem` (`var 2`) bytes from `cur` (`var 3`) onto `acc` (`var 4`);
  on `rem == 0`, jumps to `j = 0`; on `cNil`, returns `{ ok := false, bytes := cNil, rest := var 1 }`. -/
def firCodeReadBytesSlice (cNil cCons cFalse cTrue cOut : CtorInfo) (asFieldNat : Bool) : Code :=
  let revBody : Code :=
    .case 5
      [ .mk cNil.key
          (bindBoolConstCode cFalse cTrue asFieldNat true 8 <|
           .bind 9 (.ctor cOut [.var 8, .var 6, .var 7]) (.ret (.var 9)))
      , .mk cCons.key
          (.bind 8 (.proj 5 cCons.key 0) <|
           .bind 9 (.proj 5 cCons.key 1) <|
           .bind 10 (.ctor cCons [.var 8, .var 6]) <|
           .jmp 0 [.var 9, .var 10, .var 7]) ]
      none
  let takeBody : Code :=
    .bind 8 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
    .case 8
      [ .mk cTrue.key
          (.bind 9 (.ctor cNil []) <| .jmp 0 [.var 4, .var 9, .var 3])
      , .mk cFalse.key
          (.case 3
            [ .mk cNil.key
                (bindBoolConstCode cFalse cTrue asFieldNat false 9 <|
                 .bind 10 (.ctor cNil []) <|
                 .bind 11 (.ctor cOut [.var 9, .var 10, .var 1]) (.ret (.var 11)))
            , .mk cCons.key
                (.bind 9 (.prim .natSub [.var 2, .lit (.nat 1)]) <|
                 .bind 10 (.proj 3 cCons.key 0) <|
                 .bind 11 (.proj 3 cCons.key 1) <|
                 .bind 12 (.ctor cCons [.var 10, .var 4]) <|
                 .jmp 1 [.var 9, .var 11, .var 12]) ]
            none) ]
      none
  .jp 0 [5, 6, 7] true revBody <|
  .jp 1 [2, 3, 4] true takeBody <|
  .bind 13 (.ctor cNil []) <|
  .jmp 1 [.var 0, .var 1, .var 13]

private theorem firEval_revLoop {P : Program} {ρ0 : Env}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3) :
    let revBody : Code :=
      .case 5
        [ .mk cNil.key
            (bindBoolConstCode cFalse cTrue asFieldNat true 8 <|
             .bind 9 (.ctor cOut [.var 8, .var 6, .var 7]) (.ret (.var 9)))
        , .mk cCons.key
            (.bind 8 (.proj 5 cCons.key 0) <|
             .bind 9 (.proj 5 cCons.key 1) <|
             .bind 10 (.ctor cCons [.var 8, .var 6]) <|
             .jmp 0 [.var 9, .var 10, .var 7]) ]
        none
    ∀ (acc out restBs : List UInt8),
      IxCC.Fir.eval P acc.length
        (IxCC.Fir.bindAll ρ0 [5, 6, 7]
          [firByteList cNil cCons acc, firByteList cNil cCons out, firByteList cNil cCons restBs])
        [{ id := 0, charged := true, env := ρ0, params := [5, 6, 7], body := revBody, isRec := true }]
        revBody =
        .ok (.ctor cOut
          [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
           firByteList cNil cCons (acc.reverse ++ out),
           firByteList cNil cCons restBs]) := by
  intro revBody acc
  induction acc with
  | nil =>
    intro out restBs
    dsimp only [revBody, IxCC.Fir.bindAll, List.length_nil]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bindBoolConstCode hp]
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  firByteList cNil cCons out, firByteList cNil cCons restBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp
  | cons b accRest ih =>
    intro out restBs
    dsimp only [revBody, IxCC.Fir.bindAll, List.length_cons]
    rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
    rw [firEval_bind_proj2_0 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons accRest)
          (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
    rw [firEval_bind_proj2_1 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons accRest)
          (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
    rw [firEval_bind_ctor
          (vs := [.lit (.nat b.toNat), firByteList cNil cCons out])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hConsAr])]
    rw [firEval_jmp_head_rec_charged
          (vs := [firByteList cNil cCons accRest, firByteList cNil cCons (b :: out),
                  firByteList cNil cCons restBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: out) restBs

private theorem firEval_takeLoop {P : Program} {ρ0 : Env}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {origBs : List UInt8}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hOrig : ρ0.get? 1 = some (firByteList cNil cCons origBs)) :
    let revBody : Code :=
      .case 5
        [ .mk cNil.key
            (bindBoolConstCode cFalse cTrue asFieldNat true 8 <|
             .bind 9 (.ctor cOut [.var 8, .var 6, .var 7]) (.ret (.var 9)))
        , .mk cCons.key
            (.bind 8 (.proj 5 cCons.key 0) <|
             .bind 9 (.proj 5 cCons.key 1) <|
             .bind 10 (.ctor cCons [.var 8, .var 6]) <|
             .jmp 0 [.var 9, .var 10, .var 7]) ]
        none
    let takeBody : Code :=
      .bind 8 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
      .case 8
        [ .mk cTrue.key
            (.bind 9 (.ctor cNil []) <| .jmp 0 [.var 4, .var 9, .var 3])
        , .mk cFalse.key
            (.case 3
              [ .mk cNil.key
                  (bindBoolConstCode cFalse cTrue asFieldNat false 9 <|
                   .bind 10 (.ctor cNil []) <|
                   .bind 11 (.ctor cOut [.var 9, .var 10, .var 1]) (.ret (.var 11)))
              , .mk cCons.key
                  (.bind 9 (.prim .natSub [.var 2, .lit (.nat 1)]) <|
                   .bind 10 (.proj 3 cCons.key 0) <|
                   .bind 11 (.proj 3 cCons.key 1) <|
                   .bind 12 (.ctor cCons [.var 10, .var 4]) <|
                   .jmp 1 [.var 9, .var 11, .var 12]) ]
              none) ]
        none
    ∀ (n : Nat) (curBs acc : List UInt8),
      IxCC.Fir.eval P (if n ≤ curBs.length then n + (n + acc.length) else curBs.length)
        (IxCC.Fir.bindAll ρ0 [2, 3, 4]
          [.lit (.nat n), firByteList cNil cCons curBs, firByteList cNil cCons acc])
        [ { id := 1, charged := true, env := ρ0, params := [2, 3, 4], body := takeBody, isRec := true }
        , { id := 0, charged := false, env := ρ0, params := [5, 6, 7], body := revBody, isRec := true } ]
        takeBody =
        .ok (if n ≤ curBs.length then
               .ctor cOut
                 [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  firByteList cNil cCons (acc.reverse ++ curBs.take n),
                  firByteList cNil cCons (curBs.drop n)]
             else
               .ctor cOut
                 [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                  firByteList cNil cCons [],
                  firByteList cNil cCons origBs]) := by
  intro revBody takeBody n
  induction n with
  | zero =>
    intro curBs acc
    dsimp only [takeBody, IxCC.Fir.bindAll]
    simp only [Nat.zero_le, ↓reduceIte, Nat.zero_add, List.take_zero, List.drop_zero, List.append_nil]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    rw [firEval_jmp_second_rec_uncharged (by simp)
          (vs := [firByteList cNil cCons acc, firByteList cNil cCons [], firByteList cNil cCons curBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
    simpa using firEval_revLoop hp hne hConsAr hOutAr acc [] curBs
  | succ m ih =>
    intro curBs acc
    dsimp only [takeBody, IxCC.Fir.bindAll]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq (m + 1) 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases curBs with
    | nil =>
      simp only [List.length_nil]
      rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
      rw [firEval_bindBoolConstCode hp]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
      rw [firEval_bind_ctor
            (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                    firByteList cNil cCons [], firByteList cNil cCons origBs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hOrig, firByteList])
            (by simp [hOutAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    | cons b rest =>
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
      rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons rest)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons rest)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_ctor
            (vs := [.lit (.nat b.toNat), firByteList cNil cCons acc])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hConsAr])]
      have hkEq :
          (if m + 1 ≤ (b :: rest).length then m + 1 + (m + 1 + acc.length) else (b :: rest).length) =
          (if m ≤ rest.length then m + (m + (b :: acc).length) else rest.length) + 1 := by
        simp only [List.length_cons, Nat.succ_le_succ_iff]
        split <;> omega
      rw [hkEq]
      rw [firEval_jmp_head_rec_charged
            (vs := [.lit (.nat m), firByteList cNil cCons rest, firByteList cNil cCons (b :: acc)])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      simpa [List.length_cons, Nat.succ_le_succ_iff, List.reverse_cons, List.append_assoc] using
        ih rest (b :: acc)

/-- Exact fuel formula for `firRun_readBytesSlice`: `2 * n + 1` on success, `bs.length + 1` on short
buffer — always `≤ 2 * Nat.min n bs.length + 1`. -/
def readBytesSliceFuel (n bsLen : Nat) : Nat :=
  (if n ≤ bsLen then n + n else bsLen) + 1

theorem readBytesSliceFuel_le (n bsLen : Nat) :
    readBytesSliceFuel n bsLen ≤ 2 * Nat.min n bsLen + 1 := by
  simp only [readBytesSliceFuel, Nat.min_def]
  split <;> omega

theorem firRun_readBytesSlice {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeReadBytesSlice cNil cCons cFalse cTrue cOut asFieldNat)
    (n : Nat) (bs : List UInt8) :
    IxCC.Fir.run P (readBytesSliceFuel n bs.length) g [.lit (.nat n), firByteList cNil cCons bs] =
      .ok (match takeBytesSlice n bs with
           | some (slBs, restBs) =>
             .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                         firByteList cNil cCons slBs, firByteList cNil cCons restBs]
           | none =>
             .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                         firByteList cNil cCons [], firByteList cNil cCons bs]) := by
  unfold readBytesSliceFuel
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeReadBytesSlice]
  rw [firEval_jp_rec, firEval_jp_rec]
  rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
  rw [firEval_jmp_head_rec_uncharged
        (vs := [.lit (.nat n), firByteList cNil cCons bs, firByteList cNil cCons []])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
  have h := firEval_takeLoop (asFieldNat := asFieldNat)
    (ρ0 := (IxCC.Src.NatMap.leaf.insert 0 (.lit (.nat n))).insert 1 (firByteList cNil cCons bs))
    (origBs := bs) hp hne hNilAr hConsAr hOutAr
    (by simp [IxCC.Src.NatMap.get?_insert_self]) n bs []
  simp only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] at h
  rw [h]
  unfold takeBytesSlice
  split <;> rfl

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.codec.read_bytes_slice`
(`k ≤ 2 * Nat.min n bs.length + 1 ≤ 16*(d'+1) + 1` ticks; requires `15 ≤ slope, 1 ≤ slack`).** -/
def concreteEntry_readBytesSlice {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {nNm sNm : String}
    {slope slack maxDepth : Nat} {bIn : Nat} {rIn rOk rSlice rRest : Rep} {dOut idx : Nat}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hSlope : 15 ≤ slope) (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeReadBytesSlice cNil cCons cFalse cTrue cOut asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkCodecPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (sSlice : StreamOutBridge P cert s.world rSlice)
    (sRest : StreamOutBridge P cert s.world rRest)
    (hsIn : FirStreamInMatches sIn cNil cCons)
    (hsSlice : FirStreamOutMatches sSlice cNil cCons)
    (hsRest : FirStreamOutMatches sRest cNil cCons)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk rSlice rRest)
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat)
    (hns : nNm ≠ sNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, sIn.unwrapExpr sNm]) <|
       .letValue (.bind "_c_ok_b") (L.okL.wrapExpr (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (sSlice.wrapExpr (.var "_c_sl")) <|
       .letValue (.bind "_c_rest_w") (sRest.wrapExpr (.var "_c_rest")) <|
       .construct (dataQName dOut) (some []) (Lower.ctorNameOf idx cOut.key)
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.nat bIn, rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadBytesSlice :=
  CertifiedBindingEntry.ofReadBytesSlice fc hchk hslots sIn sSlice sRest L hns hwf hParam hRet
    fun d' n vS bs _ hfb hMin =>
      ⟨readBytesSliceFuel n bs.length,
       by have hF := readBytesSliceFuel_le n bs.length
          have hmul : 16 * (d' + 1) ≤ (slope + 1) * (d' + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega,
       by rw [hsIn vS bs hfb]
          have h := firRun_readBytesSlice hp hne hNilAr hConsAr hOutAr hfun hparams hbody n bs
          rw [h]
          cases takeBytesSlice n bs with
          | none => simp [hOkM false, hsSlice, hsRest]
          | some p => rcases p with ⟨slBs, restBs⟩; simp [hOkM true, hsSlice, hsRest]⟩

/-! ### 4.8 Closed Concrete `IxCC.Fir.Program` Witness Inhabiting All 9 Stage B Ops -/

private def mkStageBCtor (id tag arity : Nat) : CtorInfo :=
  { key := .src id, tag := tag, nobj := arity, fieldKinds := List.replicate arity .shared }

def stageBCFalse : CtorInfo := mkStageBCtor 0 0 0
def stageBCTrue  : CtorInfo := mkStageBCtor 1 1 0
def stageBCNil   : CtorInfo := mkStageBCtor 2 0 0
def stageBCCons  : CtorInfo := mkStageBCtor 3 1 2
def stageBCWords : CtorInfo := mkStageBCtor 4 0 8
def stageBCTag   : CtorInfo := mkStageBCtor 5 0 5
def stageBCAddr  : CtorInfo := mkStageBCtor 6 0 3
def stageBCBytes : CtorInfo := mkStageBCtor 7 0 3
def stageBCSkip  : CtorInfo := mkStageBCtor 8 0 2

/-- Closed concrete `IxCC.Fir.Program` containing all 9 Stage B concrete Fir functions
(`fid 0..8`: `digest_to_stream`, `prepend_digest`, `read_tag0`, `read_tag2`, `read_tag4`,
`read_addr32`, `read_bytes_slice`, `skip_bytes_n`, `write_u32_le`). -/
def concreteStageBFirProg : Program :=
  { funs := IxCC.Src.NatMap.ofDense
      [ { key := .const 0 [], params := [(0, .obj)],
          body := firCodeDigestToStream stageBCWords stageBCNil stageBCCons }
      , { key := .const 1 [], params := [(0, .obj), (1, .obj)],
          body := firCodePrependDigest stageBCWords stageBCCons }
      , { key := .const 2 [], params := [(0, .obj)],
          body := firCodeReadTag0 stageBCNil stageBCCons stageBCFalse stageBCTrue stageBCTag true true false }
      , { key := .const 3 [], params := [(0, .obj)],
          body := firCodeReadTag2 stageBCNil stageBCCons stageBCFalse stageBCTrue stageBCTag true false }
      , { key := .const 4 [], params := [(0, .obj)],
          body := firCodeReadTag4 stageBCNil stageBCCons stageBCFalse stageBCTrue stageBCTag true false }
      , { key := .const 5 [], params := [(0, .obj)],
          body := firCodeReadAddr32 stageBCNil stageBCCons stageBCFalse stageBCTrue stageBCWords stageBCAddr false }
      , { key := .const 6 [], params := [(0, .word), (1, .obj)],
          body := firCodeReadBytesSlice stageBCNil stageBCCons stageBCFalse stageBCTrue stageBCBytes false }
      , { key := .const 7 [], params := [(0, .word), (1, .obj)],
          body := firCodeSkipBytesN stageBCNil stageBCCons stageBCFalse stageBCTrue stageBCSkip false }
      , { key := .const 8 [], params := [(0, .word), (1, .obj)],
          body := firCodeWriteU32Le stageBCCons } ]
    size := 9
    exports := [0, 1, 2, 3, 4, 5, 6, 7, 8]
    ctors :=
      [ { key := stageBCFalse.key, tag := 0, arity := 0 }
      , { key := stageBCTrue.key,  tag := 1, arity := 0 }
      , { key := stageBCNil.key,   tag := 0, arity := 0 }
      , { key := stageBCCons.key,  tag := 1, arity := 2 }
      , { key := stageBCWords.key, tag := 0, arity := 8 }
      , { key := stageBCTag.key,   tag := 0, arity := 5 }
      , { key := stageBCAddr.key,  tag := 0, arity := 3 }
      , { key := stageBCBytes.key, tag := 0, arity := 3 }
      , { key := stageBCSkip.key,  tag := 0, arity := 2 } ]
    known := { boolFalse := some stageBCFalse.key, boolTrue := some stageBCTrue.key } }

theorem concreteStageBFirProg_boolPins :
    FirBoolPins concreteStageBFirProg stageBCFalse stageBCTrue where
  falseKey := rfl
  trueKey := rfl
  falseInfo := rfl
  trueInfo := rfl
  keyNe := by decide
  falseArity := rfl
  trueArity := rfl

/-- End-to-end concrete `IxCC.Fir.run` smoke verification across all 9 Stage B ops in
`concreteStageBFirProg`. -/
theorem concreteStageBFirProg_all9_sound (ws : Vector UInt32 8) (n w : Nat) (bs : List UInt8) :
    IxCC.Fir.run concreteStageBFirProg 1 0 [firDigestWordsNat stageBCWords (ws.toList.map UInt32.toNat)] =
      .ok (firByteList stageBCNil stageBCCons (Blake3.Pure.cvBytes ws).toList) ∧
    IxCC.Fir.run concreteStageBFirProg 1 1
      [firDigestWordsNat stageBCWords (ws.toList.map UInt32.toNat), firByteList stageBCNil stageBCCons bs] =
      .ok (firByteList stageBCNil stageBCCons ((Blake3.Pure.cvBytes ws).toList ++ bs)) ∧
    IxCC.Fir.run concreteStageBFirProg 1 2 [firByteList stageBCNil stageBCCons bs] = .ok
      (match decodeTagN0 bs with
       | some (val, restBs) =>
         let (lo, hi) := tagLimbs true val
         .ctor stageBCTag [firBoolVal stageBCFalse stageBCTrue true, .lit (.nat 0), .lit (.nat lo),
                           .lit (.nat hi), firByteList stageBCNil stageBCCons restBs]
       | none =>
         .ctor stageBCTag [firBoolVal stageBCFalse stageBCTrue false, .lit (.nat 0), .lit (.nat 0),
                           .lit (.nat 0), firByteList stageBCNil stageBCCons bs]) ∧
    IxCC.Fir.run concreteStageBFirProg 1 3 [firByteList stageBCNil stageBCCons bs] = .ok
      (match decodeTagN2 bs with
       | some (fl, val, restBs) =>
         let (lo, hi) := tagLimbs true val
         .ctor stageBCTag [firBoolVal stageBCFalse stageBCTrue true, .lit (.nat fl), .lit (.nat lo),
                           .lit (.nat hi), firByteList stageBCNil stageBCCons restBs]
       | none =>
         .ctor stageBCTag [firBoolVal stageBCFalse stageBCTrue false, .lit (.nat 0), .lit (.nat 0),
                           .lit (.nat 0), firByteList stageBCNil stageBCCons bs]) ∧
    IxCC.Fir.run concreteStageBFirProg 1 4 [firByteList stageBCNil stageBCCons bs] = .ok
      (match decodeTagN4 bs with
       | some (fl, val, restBs) =>
         let (lo, hi) := tagLimbs true val
         .ctor stageBCTag [firBoolVal stageBCFalse stageBCTrue true, .lit (.nat fl), .lit (.nat lo),
                           .lit (.nat hi), firByteList stageBCNil stageBCCons restBs]
       | none =>
         .ctor stageBCTag [firBoolVal stageBCFalse stageBCTrue false, .lit (.nat 0), .lit (.nat 0),
                           .lit (.nat 0), firByteList stageBCNil stageBCCons bs]) ∧
    IxCC.Fir.run concreteStageBFirProg 1 5 [firByteList stageBCNil stageBCCons bs] = .ok
      (match decodeAddr32 bs with
       | some (aws, restBs) =>
         .ctor stageBCAddr [firBoolVal stageBCFalse stageBCTrue true,
                            firDigestWordsNat stageBCWords aws, firByteList stageBCNil stageBCCons restBs]
       | none =>
         .ctor stageBCAddr [firBoolVal stageBCFalse stageBCTrue false,
                            firDigestWordsNat stageBCWords (List.replicate 8 0),
                            firByteList stageBCNil stageBCCons bs]) ∧
    IxCC.Fir.run concreteStageBFirProg (readBytesSliceFuel n bs.length) 6
      [.lit (.nat n), firByteList stageBCNil stageBCCons bs] = .ok
      (match takeBytesSlice n bs with
       | some (slBs, restBs) =>
         .ctor stageBCBytes [firBoolVal stageBCFalse stageBCTrue true,
                             firByteList stageBCNil stageBCCons slBs,
                             firByteList stageBCNil stageBCCons restBs]
       | none =>
         .ctor stageBCBytes [firBoolVal stageBCFalse stageBCTrue false,
                             firByteList stageBCNil stageBCCons [],
                             firByteList stageBCNil stageBCCons bs]) ∧
    IxCC.Fir.run concreteStageBFirProg (Nat.min n bs.length + 1) 7
      [.lit (.nat n), firByteList stageBCNil stageBCCons bs] = .ok
      (match CodecPrimSpec.skipBytesN n bs with
       | some restBs =>
         .ctor stageBCSkip [firBoolVal stageBCFalse stageBCTrue true,
                            firByteList stageBCNil stageBCCons restBs]
       | none =>
         .ctor stageBCSkip [firBoolVal stageBCFalse stageBCTrue false,
                            firByteList stageBCNil stageBCCons bs]) ∧
    IxCC.Fir.run concreteStageBFirProg 1 8 [.lit (.nat w), firByteList stageBCNil stageBCCons bs] =
      .ok (firByteList stageBCNil stageBCCons (encodeU32LE w ++ bs)) := by
  have hp := concreteStageBFirProg_boolPins
  have hne : stageBCNil.key ≠ stageBCCons.key := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact firRun_digestToStream rfl rfl rfl rfl rfl rfl ws
  · exact firRun_prependDigest rfl rfl rfl rfl rfl ws bs
  · simpa using firRun_readTag0 (hasFlag := true) (splitTagToU32 := true) (asFieldNat := false)
      (cOut := stageBCTag) hp hne rfl rfl rfl rfl bs
  · simpa using firRun_readTag2 (splitTagToU32 := true) (asFieldNat := false)
      (cOut := stageBCTag) hp hne rfl rfl rfl rfl bs
  · simpa using firRun_readTag4 (splitTagToU32 := true) (asFieldNat := false)
      (cOut := stageBCTag) hp hne rfl rfl rfl rfl bs
  · simpa using firRun_readAddr32 (asFieldNat := false)
      (cWords := stageBCWords) (cOut := stageBCAddr) hp hne rfl rfl rfl rfl rfl bs
  · simpa using firRun_readBytesSlice (asFieldNat := false)
      (cOut := stageBCBytes) hp hne rfl rfl rfl rfl rfl rfl n bs
  · simpa using firRun_skipBytesN (asFieldNat := false)
      (cOut := stageBCSkip) hp hne rfl rfl rfl rfl n bs
  · exact firRun_writeU32Le rfl rfl rfl rfl w bs

end ConcreteStageB

/-! ## Section 5: `CertifiedBindingsStageBCert` (9) & `CertifiedBindings32Cert` (23 + 9 = 32) Assembly -/

section Assembly32

variable {F : Type} [Field F] [DecidableEq F]

/-- Complete certificate bundling all **9 Stage B certified codec/bytes bindings**
(`ixvm.bytes.{digest_to_stream,prepend_digest}` +
`ixvm.codec.{read_tag0,read_tag2,read_tag4,read_addr32,read_bytes_slice,skip_bytes_n,write_u32_le}`). -/
structure CertifiedBindingsStageBCert (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack maxDepth : Nat) where
  hMaxDepth : maxDepth ≤ natLimit
  hBytesPrimWorld : checkBytesPrimWorld s = true
  hCodecPrimWorld : checkCodecPrimWorld s = true
  -- 2 Stage B BytesPrim stream bindings
  bDigestToStream : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestToStream
  bPrependDigest  : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesPrependDigest
  -- 7 Stage B CodecPrim bindings
  bReadTag0       : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag0
  bReadTag2       : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag2
  bReadTag4       : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadTag4
  bReadAddr32     : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadAddr32
  bReadBytesSlice : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecReadBytesSlice
  bSkipBytesN     : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecSkipBytesN
  bWriteU32Le     : CertifiedBindingEntry P cert plan s slope slack maxDepth .codecWriteU32Le

/-- Exact 9-element `(FunId × String)` binding table for Stage B. -/
def CertifiedBindingsStageBCert.bindingsStageB {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindingsStageBCert P cert plan s slope slack maxDepth) : List (FunId × String) :=
  [ (c.bDigestToStream.fid, c.bDigestToStream.chip)
  , (c.bPrependDigest.fid,  c.bPrependDigest.chip)
  , (c.bReadTag0.fid,       c.bReadTag0.chip)
  , (c.bReadTag2.fid,       c.bReadTag2.chip)
  , (c.bReadTag4.fid,       c.bReadTag4.chip)
  , (c.bReadAddr32.fid,     c.bReadAddr32.chip)
  , (c.bReadBytesSlice.fid, c.bReadBytesSlice.chip)
  , (c.bSkipBytesN.fid,     c.bSkipBytesN.chip)
  , (c.bWriteU32Le.fid,     c.bWriteU32Le.chip) ]

theorem CertifiedBindingsStageBCert.bindingsStageB_length {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindingsStageBCert P cert plan s slope slack maxDepth) :
    c.bindingsStageB.length = 9 := rfl

/-- Every `(g, chip)` in `c.bindingsStageB` satisfies `BigBoundSoundRelativeBelow`. -/
theorem certifiedBindingsStageB_hBoundBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindingsStageBCert P cert plan s slope slack maxDepth) :
    ∀ g chip, (g, chip) ∈ c.bindingsStageB →
      BigBoundSoundRelativeBelow P cert plan s.world g chip slope slack maxDepth := by
  intro g chip hmem
  simp only [CertifiedBindingsStageBCert.bindingsStageB, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact c.bDigestToStream.soundBelow
  · exact c.bPrependDigest.soundBelow
  · exact c.bReadTag0.soundBelow
  · exact c.bReadTag2.soundBelow
  · exact c.bReadTag4.soundBelow
  · exact c.bReadAddr32.soundBelow
  · exact c.bReadBytesSlice.soundBelow
  · exact c.bSkipBytesN.soundBelow
  · exact c.bWriteU32Le.soundBelow

/-- **9-Binding Stage B `BigBoundHookBelow` Assembly.** -/
theorem certifiedBindingsStageB_bigBoundHookBelow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindingsStageBCert P cert plan s slope slack maxDepth) :
    BigBoundHookBelow P cert plan s.world (c.bindingsStageB.map Prod.fst)
      (some (slope, slack)) maxDepth :=
  bigBoundHookBelow_of_list (certifiedBindingsStageB_hBoundBelow c)

/-- **Combined 32-Binding Certificate (`CertifiedBindings32Cert`)**:
composes `CertifiedBindings23Cert` (23 core bindings) with `CertifiedBindingsStageBCert`
(9 Stage B codec/bytes bindings). -/
structure CertifiedBindings32Cert (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack maxDepth : Nat) where
  core23 : CertifiedBindings23Cert P cert plan s slope slack maxDepth
  stageB : CertifiedBindingsStageBCert P cert plan s slope slack maxDepth

/-- The core bindings followed by nine Stage B bindings. The shipped table has 31 entries,
and adding the optional `blake3.hash` binding brings it to 32. -/
def CertifiedBindings32Cert.bindings32 {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth) : List (FunId × String) :=
  c.core23.bindings23 ++ c.stageB.bindingsStageB

theorem CertifiedBindings32Cert.bindings32_length {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth) :
    c.bindings32.length = if c.core23.bBlake3Hash?.isSome then 32 else 31 := by
  simp only [CertifiedBindings32Cert.bindings32, List.length_append,
    c.core23.bindings23_length, CertifiedBindingsStageBCert.bindingsStageB, List.length_cons,
    List.length_nil]
  cases c.core23.bBlake3Hash?.isSome <;> rfl

theorem CertifiedBindings32Cert.bindings32_length_of_some {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth)
    (h : c.core23.bBlake3Hash?.isSome = true) :
    c.bindings32.length = 32 := by
  rw [c.bindings32_length, h]; rfl

theorem CertifiedBindings32Cert.bindings32_length_of_none {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth)
    (h : c.core23.bBlake3Hash? = none) :
    c.bindings32.length = 31 := by
  rw [c.bindings32_length, h]; rfl

/-- **Master 32-Binding `hBound` Theorem (`certifiedBindings32_hBoundBelow`):**
every `(g, chip)` in the 32-binding certified table satisfies `BigBoundSoundRelativeBelow`
at `(slope, slack, maxDepth)`. -/
theorem certifiedBindings32_hBoundBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth) :
    ∀ g chip, (g, chip) ∈ c.bindings32 →
      BigBoundSoundRelativeBelow P cert plan s.world g chip slope slack maxDepth := by
  intro g chip hmem
  rcases List.mem_append.mp hmem with h23 | hB
  · exact certifiedBindings23_hBoundBelow c.core23 g chip h23
  · exact certifiedBindingsStageB_hBoundBelow c.stageB g chip hB

/-- **Master 32-Binding `BigBoundHookBelow` Assembly (`certifiedBindings32_bigBoundHookBelow`):**
delivers the depth-capped BigNat bound-function hook across ALL 32 certified-linked bindings
(23 core + 9 Stage B codec/bytes) for any `maxDepth ≤ natLimit`. -/
theorem certifiedBindings32_bigBoundHookBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth) :
    BigBoundHookBelow P cert plan s.world (c.bindings32.map Prod.fst)
      (some (slope, slack)) maxDepth :=
  bigBoundHookBelow_of_list (certifiedBindings32_hBoundBelow c)

/-- Subset-generalized `BigBoundHookBelow` across `CertifiedBindings32Cert` (supports both
the shipped 31-binding Stage B closure without `blake3.hash` and full 32-binding closures
in any `FunId` order). -/
theorem certifiedBindings32_bigBoundHookBelow_of_subset {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ c.bindings32.map Prod.fst) :
    BigBoundHookBelow P cert plan s.world boundFids (some (slope, slack)) maxDepth :=
  fun f hf => certifiedBindings32_bigBoundHookBelow c f (hSub f hf)

/-- **General Certified `InlineFuse` World Transport for All 32 Bindings (`unfusedWorldExcept`):**
lifts `CertifiedBindings32Cert` from `s.world` to
`InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun` under
`checkLibNoProgCallsExcept skip s = true`, supporting both direct certified-library chips
(`"Blake3::"`, `"BytesPrim::"`, `"KernelPrim::"`, `"IxCodec::"`) and wrapper entries transferred
back to `s.world` (mirroring `CertifiedBindings23.certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept`). -/
theorem certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {skip : List String} {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth)
    (hEntryTr : ∀ g chip, (g, chip) ∈ c.bindings32 →
      (isCertifiedLibQName chip = true ∧
        ∀ d' < maxDepth, ∀ ws h r h',
          Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            d' (qualified (funName g)) ws h r h' →
          Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            d' chip ws h r h') ∨
      (∀ d' < maxDepth, ∀ ws h r h',
        Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
          d' (qualified (funName g)) ws h r h' →
        Backward.EvalFnN s.world d' chip ws h r h')) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (c.bindings32.map Prod.fst) (some (slope, slack)) maxDepth := by
  intro f hf fd hfun _ d' hdLt vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨_, hchip, hbody, _⟩ := certifiedBindings32_hBoundBelow c g chip hmem
  have evChipS : Backward.EvalFnN s.world d' chip ws h r h' := by
    rcases hEntryTr g chip hmem with ⟨hlibChip, hredW2⟩ | hdirect
    · exact evalFnN_unfusedWorldExcept_to_source_certifiedLib hlib hlibChip
        (hredW2 d' hdLt ws h r h' evN)
    · exact hdirect d' hdLt ws h r h' evN
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk evChipS
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-- **Certified `InlineFuse` World Transport for All 32 Bindings (`unfusedWorldExcept`):**
automatically transports `CertifiedBindings32Cert` from `s.world` to
`InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun` whenever
`checkCertifiedBindings23EntryStubs` passes across all 32 `(g, chip)` pairs (covering
`"Blake3::"`, `"BytesPrim::"`, `"KernelPrim::"`, and `"IxCodec::"`). -/
theorem certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept_of_check
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {skip : List String} {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth)
    (hStubs : checkCertifiedBindings23EntryStubs fnsRun c.bindings32 = true) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (c.bindings32.map Prod.fst) (some (slope, slack)) maxDepth :=
  bigBoundHookBelow_unfusedWorldExcept_of_check hlib (certifiedBindings32_hBoundBelow c) hStubs

/-- Subset-generalized decidable forwarding-stub soundness for certified `InlineFuse`
across `CertifiedBindings32Cert` (31 shipped or 32 full bindings). -/
theorem certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept_of_check_subset
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {skip : List String} {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (c : CertifiedBindings32Cert P cert plan s slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ c.bindings32.map Prod.fst)
    (hStubs : checkCertifiedBindings23EntryStubs fnsRun c.bindings32 = true) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      boundFids (some (slope, slack)) maxDepth :=
  fun f hf =>
    certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept_of_check hlib c hStubs f (hSub f hf)

end Assembly32

/-! ## Section 6: Axiom Fences (Strictly `[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.StreamInBridge.ofWitnessIO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StreamInBridge.ofWitnessIO

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.digestWordsToByteList_eq_cvBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestWordsToByteList_eq_cvBytes

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.prependDigestWords_eq_cvBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prependDigestWords_eq_cvBytes

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.prependWordLE_eq_encodeU32LE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms prependWordLE_eq_encodeU32LE

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.parseAddrWords_eq_decodeAddr32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseAddrWords_eq_decodeAddr32

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.parseBytesN_eq_takeBytesSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseBytesN_eq_takeBytesSlice

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.skipBytesN_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skipBytesN_eq_spec

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.parseTagN0_eq_decodeTagN0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseTagN0_eq_decodeTagN0

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.parseTagN2_eq_decodeTagN2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseTagN2_eq_decodeTagN2

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.parseTagN4_eq_decodeTagN4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseTagN4_eq_decodeTagN4

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_digestToStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_digestToStream

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_prependDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_prependDigest

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_readTag0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_readTag0

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_readTag2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_readTag2

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_readTag4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_readTag4

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_readAddr32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_readAddr32

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_readBytesSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_readBytesSlice

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_skipBytesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_skipBytesN

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteEntry_writeU32Le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_writeU32Le

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.concreteStageBFirProg_all9_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteStageBFirProg_all9_sound

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.certifiedBindingsStageB_bigBoundHookBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindingsStageB_bigBoundHookBelow

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.certifiedBindings32_bigBoundHookBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings32_bigBoundHookBelow

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept

/-- info: 'IxCC.AiurBackend.CertifiedBindingsCodecBytes.certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings32_bigBoundHookBelow_unfusedWorldExcept_of_check

end AxiomFences

end IxCC.AiurBackend.CertifiedBindingsCodecBytes
