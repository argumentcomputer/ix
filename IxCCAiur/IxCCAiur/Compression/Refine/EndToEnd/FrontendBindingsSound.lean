import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsCheck
import IxCCAiur.BoundAdapters
import IxCCAiur.StreamElimBridge

/-! # Soundness of the Polymorphic Frontend Binding Certificate

Proves that passing the executable certificate checks in
`IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsCheck` yields
`CodecBytesBoundSound.BigBoundSoundRelativeBelow` for each supported binding
(`blake3.hash_words` and `ixvm.bytes.digest_words_eq`) directly in `s.world`
(`l.prepared.environment.source.world`), and assembles them into
`CodecBytesBoundSound.BigBoundHookBelow` for `Driver.TypedLinked`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.FrontendBindings

open IxCC.Fir (Program FunId CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open BigNatLower (BigNatPlan)
open CodecBytesBoundSound
  (BigBoundSoundRelativeBelow BigBoundHookBelow BigSlotBridge
   DigestWordsInLayout BoolOutLayout FirByteListVal)

/-! ## Section 1: Local Structural Helpers -/

private theorem qualified_noDollar (nm : String) :
    (Lower.qualified nm).toList.head? ≠ some '$' := by
  simp [Lower.qualified, Lower.moduleName, String.toList_append]

private theorem worldHasFn_of_checkSourceFn {F : Type} [DecidableEq F]
    {s : Aiur.Generic.Source F} {name : String} {params : List String}
    {body : Aiur.Generic.Expr F}
    (hname : name.toList.head? ≠ some '$')
    (h : checkSourceFn s name params body = true) :
    Gadgets.WorldHasFn s.world name params body :=
  World.worldHasFn_of_check s hname (by unfold checkSourceFn at h; exact h)

private theorem ctorIdxInj_of_allDistinct {P : Program}
    (h : Lower.allDistinct (P.ctors.map (·.key)) = true)
    (i j : Nat) (e f : IxCC.Lam.CtorInfo)
    (he : P.ctors[i]? = some e) (hf : P.ctors[j]? = some f)
    (heq : e.key = f.key) : i = j := by
  have hd := (Lower.allDistinct_iff_nodup _).mp h
  have hi : i < (P.ctors.map (·.key)).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp he).choose
  apply (List.Nodup.getElem?_inj hi hd).mp
  simp [he, hf, heq]

private theorem byteListLen_ofUInt8List_eq (bs : List UInt8) :
    IxCCAiur.IxVM.Wire.byteListLen (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs) = bs.length := by
  induction bs with
  | nil => rfl
  | cons _ tl ih =>
    simp only [IxCCAiur.IxVM.Wire.byteListOfUInt8List, IxCCAiur.IxVM.Wire.byteListLen,
      List.length_cons, ih]

private theorem pairParams {fd : IxCC.Fir.Fun} (h : fd.params.map Prod.fst = [0, 1]) :
    ∃ r0 r1, fd.params = [(0, r0), (1, r1)] := by
  cases e : fd.params with
  | nil => simp [e] at h
  | cons a as =>
    cases as with
    | nil => simp [e] at h
    | cons b bs =>
      rcases a with ⟨v, r⟩
      rcases b with ⟨w, s⟩
      simp [e] at h
      exact ⟨r, s, by rw [h.1, h.2.1, h.2.2]⟩

/-! ## Section 2: Layout Checker Soundness -/

/-- Soundness of the polymorphic `DigestWordsInLayout` checker. -/
theorem checkDigestIn_sound {P : Program} {cert : ShapeCert}
    {dIn idx bound : Nat} {cIn : CtorInfo}
    (h : checkDigestIn P cert dIn cIn idx bound = true) :
    ∃ e, Nonempty (DigestWordsInLayout P cert dIn cIn idx e bound) := by
  unfold checkDigestIn at h
  split at h
  · rename_i D e hd he
    split at h
    · rename_i key fl hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hk, har, hlen, hb⟩, hreps⟩ := h
      exact ⟨e, ⟨⟨⟨D, fl, hd, by rw [hc]; exact List.mem_singleton.mpr rfl,
        he, hk, har, hlen, hreps, hb⟩,
        fun k' fl' hm => by rw [hc, List.mem_singleton, Prod.mk.injEq] at hm; exact hm⟩⟩⟩
    · contradiction
  · contradiction

/-- Soundness of the polymorphic `BoolOutLayout` checker (covering both unboxed
`.field` Booleans and 2-constructor 0-field `.ofEnum` Booleans). -/
theorem checkBoolOut_sound {F : Type} [Field F] {P : Program} {cert : ShapeCert}
    {cFalse cTrue : CtorInfo} {bc : BoolOutCand}
    (h : checkBoolOut P cert cFalse cTrue bc = true) :
    ∃ L : BoolOutLayout P cert bc.rep,
      (∀ e : Aiur.Generic.Expr F, bc.wrapExpr cFalse cTrue e = L.wrapExpr e) ∧
      (∀ b : Bool, L.firBool b =
        if bc.asFieldNat then .lit (.nat (if b then 1 else 0))
        else CertifiedBindings23Concrete.firBoolVal cFalse cTrue b) := by
  cases bc with
  | field b =>
    simp only [checkBoolOut, decide_eq_true_eq] at h
    refine ⟨.field h, fun _ => rfl, fun b' => by cases b' <;> rfl⟩
  | ofEnum ind idxFalse idxTrue =>
    dsimp only [checkBoolOut] at h
    split at h
    · rename_i ks ef et henum atF atT
      simp only [decide_eq_true_eq] at h
      obtain ⟨hFM, hTM, hKF, hKT, hAF, hAT⟩ := h
      refine ⟨.ofEnum cFalse cTrue idxFalse idxTrue ef et henum hFM hTM atF atT hKF hKT hAF hAT,
        fun _ => rfl, fun b' => by cases b' <;> rfl⟩
    · contradiction

/-! ## Section 3: Per-Binding Soundness -/

private theorem hashWords_sound_of_bound {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {c : HashWordsCand}
    {slope slack maxDepth : Nat}
    (fc : TypedGadgets.FieldCompatible64 F)
    (h : checkHashWordsBinding P cert plan s c = true)
    (hBound : (63 ≤ slope ∧ 73 ≤ slack) ∨ 136 ≤ slack)
    (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundSoundRelativeBelow P cert plan s.world c.fid
      (Lower.qualified (Lower.funName c.fid)) slope slack maxDepth := by
  simp only [checkHashWordsBinding, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at h
  obtain ⟨hDist, hUnbox, hNoCol, hB3, hIx, hIn, hOut, hSlots, hImpl, hToStream, hMain⟩ := h
  have lib := Blake3Spec.blake3LibraryWorld_of_check hB3
  have hb3 := Blake3Spec.Blake3Contracts.ofLibraryWorld fc.toU32Compatible lib
  have hix := WitnessIO.ixvmIOWorld_of_blake3 lib hIx
  obtain ⟨en, ec, ⟨lIn⟩⟩ := StreamHashWords.checkInput_sound hIn
  obtain ⟨eOut, ⟨lOut⟩⟩ := StreamHashWords.checkOutput_sound hOut
  obtain ⟨hSlotBridge, hParams, hRet⟩ := StreamHashWords.checkSlots_sound (F := F) hSlots
  have impl := StreamHashWords.checkImplementation_sound hImpl
  have hfnTo : Gadgets.WorldHasFn s.world
      (Lower.qualified (WitnessIO.dataByteListToStreamName lIn.toWitnessDesc)) ["xs"]
      (Lower.qualifyExprF F (WitnessIO.dataByteListToStreamBody lIn.toWitnessDesc)) :=
    worldHasFn_of_checkSourceFn (qualified_noDollar _) hToStream
  have hwf : Gadgets.WorldHasFn s.world (Lower.qualified (Lower.funName c.fid)) [c.argNm]
      (hashWordsBody F c) :=
    worldHasFn_of_checkSourceFn (qualified_noDollar _) hMain
  let sIn := BoundAdapters.wireByteList_streamInBridge fc.toFieldCompatible hix lIn
    (ctorIdxInj_of_allDistinct hDist) hNoCol hfnTo
  refine StreamElimBridge.blake3_hash_words_certified_bigBoundSoundRelativeBelow_world
    (argNm := c.argNm)
    (show maxDepth ≤ 2 ^ 57 by unfold Lower.natLimit at hmax; omega)
    lib hb3 hSlotBridge sIn lOut hUnbox hwf hParams hRet ?_
  intro depth v bytes hfb hd hlen hnat _
  have hfb' : FirByteListVal c.cand.layout.cn.key c.cand.layout.cc.key bytes v :=
    BoundAdapters.wireByteListVal_ofUInt8List_iff.mp hfb
  have hk : IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth
      (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes) ≤ (slope + 1) * (depth + 1) + slack := by
    rcases hBound with ⟨hs, ht⟩ | ht
    · exact StreamHashWords.firDepth_native hnat (by omega) hs ht
    · have hlen' : IxCCAiur.IxVM.Wire.byteListLen (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes) ≤
          64 * (depth + 1) := by
        rw [byteListLen_ofUInt8List_eq]
        omega
      have htight := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit
        depth (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes) hlen'
        (by unfold Lower.natLimit at hmax; omega)
      have hmul : depth + 1 ≤ (slope + 1) * (depth + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
      omega
  refine ⟨_, hk, ?_⟩
  have hr := impl.run v bytes hfb' hnat
    (by unfold IxCCAiur.IxVM.Blake3Linear.linearBlockFuel; unfold Lower.natLimit at hmax; omega)
  rw [CertifiedBindings23.blake3LinearByteListWords_eq_hashModel bytes hnat] at hr
  change IxCC.Fir.run P _ c.fid _ = .ok (BoundLink.firDigestWords c.cand.layout.cd
    (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV
      (Aiur.Library.Blake3.hashModel bytes)))) at hr
  rw [IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords_digestWordsOfCV] at hr
  exact hr

/-- Soundness of the executable `blake3.hash_words` binding checker at
`(63 ≤ slope, 73 ≤ slack, maxDepth ≤ Lower.natLimit)` directly in `s.world`. -/
theorem hashWords_sound {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {c : HashWordsCand}
    {slope slack maxDepth : Nat}
    (fc : TypedGadgets.FieldCompatible64 F)
    (h : checkHashWordsBinding P cert plan s c = true)
    (hs : 63 ≤ slope) (ht : 73 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundSoundRelativeBelow P cert plan s.world c.fid
      (Lower.qualified (Lower.funName c.fid)) slope slack maxDepth :=
  hashWords_sound_of_bound fc h (Or.inl ⟨hs, ht⟩) hmax

/-- Tight-slope soundness of the executable `blake3.hash_words` binding checker at
any `slope` (including `slope = 0`) with `136 ≤ slack` and `maxDepth ≤ Lower.natLimit`. -/
theorem hashWords_sound_tight {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {c : HashWordsCand}
    {slope slack maxDepth : Nat}
    (fc : TypedGadgets.FieldCompatible64 F)
    (h : checkHashWordsBinding P cert plan s c = true)
    (ht : 136 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundSoundRelativeBelow P cert plan s.world c.fid
      (Lower.qualified (Lower.funName c.fid)) slope slack maxDepth :=
  hashWords_sound_of_bound fc h (Or.inr ht) hmax

/-- Soundness of the executable `ixvm.bytes.digest_words_eq` binding checker at
`1 ≤ slack` (any `slope` and `maxDepth`) directly in `s.world`. -/
theorem digestWordsEq_sound {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {c : DigestWordsEqCand}
    {slope slack maxDepth : Nat}
    (fc : Gadgets.FieldCompatible F)
    (h : checkDigestWordsEqBinding P cert plan s c = true)
    (ht : 1 ≤ slack) :
    BigBoundSoundRelativeBelow P cert plan s.world c.fid
      (Lower.qualified (Lower.funName c.fid)) slope slack maxDepth := by
  unfold checkDigestWordsEqBinding at h
  split at h
  · contradiction
  · rename_i fd hfun
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
    obtain ⟨hBP, hPins, hDig, hBool, hab, hbFresh, hSlots, hParam, hRet, hPids, hBody, hWf⟩ := h
    have hp := StreamHashWords.checkBoolPins_sound hPins
    obtain ⟨eIn, ⟨hlay⟩⟩ := checkDigestIn_sound hDig
    obtain ⟨LBool, hWrap, hFirBool⟩ := checkBoolOut_sound (F := F) hBool
    have hSlotBridge : BigSlotBridge (F := F) P cert plan c.fid :=
      StreamBindings.bigSlotBridge_of_check hSlots
    have hwf0 : Gadgets.WorldHasFn s.world (Lower.qualified (Lower.funName c.fid)) [c.aNm, c.bNm]
        (digestWordsEqBody F P cert c) :=
      worldHasFn_of_checkSourceFn (qualified_noDollar _) hWf
    have hwf : Gadgets.WorldHasFn s.world (Lower.qualified (Lower.funName c.fid)) [c.aNm, c.bNm]
        (CodecBytesBoundSound.bytesDigestWordsEqBody (F := F) LBool c.dIn
          (Lower.ctorNameOf c.idxIn c.cIn.key)
          (TypedRep.dataIsPtr P cert (TypedRep.scanFeatures P) c.dIn) c.aNm c.bNm) := by
      unfold digestWordsEqBody at hwf0
      rw [hWrap] at hwf0
      exact hwf0
    obtain ⟨r0, r1, hparams⟩ := pairParams hPids
    have hParamAll : ∀ fd', P.fun? c.fid = some fd' →
        BoundLink.funParamReps P cert c.fid fd' = [.data c.dIn, .data c.dIn] := by
      intro fd' hfd'
      cases Option.some.inj (hfun.symm.trans hfd')
      exact hParam
    refine CodecBytesBoundSound.BigBoundSoundRelative.toBelow maxDepth
      (CodecBytesBoundSound.bytesPrim_digest_words_eq_bigBoundSoundRelative
        (slope := slope) (slack := slack)
        fc (BytesPrimSpec.BytesPrimContracts.ofCheck fc hBP)
        hSlotBridge hlay LBool hab hbFresh hwf hParamAll hRet ?_
        (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl d', ev⟩))
    intro cA cB nsA nsB hA hB hlA hlB _ _
    refine ⟨1, ht, ?_⟩
    unfold checkDigestWordsEqBody at hBody
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hBody
    rcases hBody with hCan | ⟨hNotField, hCmp⟩
    · exact CertifiedBindings23Concrete.firRun_digestWordsEq hp hFirBool hfun hparams
        (Driver.firCodeEq_eq hCan) hA hB hlA hlB
    · have hr := StreamBytes.compareWords hp hfun hparams (Driver.firCodeEq_eq hCmp) hA hB hlA hlB
      rw [hFirBool, hNotField]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hr

/-! ## Section 4: `BigBoundHookBelow` Assembly & `Driver.TypedLinked` Specialization -/

private theorem checkFrontendBindings_sound_of_bound {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {boundFids : List FunId}
    {cands : List FrontendBindingCand} {slope slack maxDepth : Nat}
    (fc : TypedGadgets.FieldCompatible64 F)
    (h : checkFrontendBindings P cert plan s boundFids cands = true)
    (hBound : (63 ≤ slope ∧ 73 ≤ slack) ∨ 136 ≤ slack)
    (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundHookBelow P cert plan s.world boundFids (some (slope, slack)) maxDepth := by
  simp only [checkFrontendBindings, Bool.and_eq_true] at h
  obtain ⟨hCov, hAll⟩ := h
  have hEach : ∀ c ∈ cands,
      BigBoundSoundRelativeBelow P cert plan s.world c.fid
        (Lower.qualified (Lower.funName c.fid)) slope slack maxDepth := by
    intro c hc
    have hchk := List.all_eq_true.mp hAll c hc
    cases c with
    | hashWords hw =>
      exact hashWords_sound_of_bound fc hchk hBound hmax
    | digestWordsEq dw =>
      have ht : 1 ≤ slack := by rcases hBound with ⟨_, h73⟩ | h136 <;> omega
      exact digestWordsEq_sound fc.toFieldCompatible hchk ht
  intro f hf fd hfun _ d' hdLt vs ws h1 r1 h2 hbtvrs hvsOk evN
  have hex := List.all_eq_true.mp hCov f hf
  obtain ⟨c, hcMem, hcf⟩ := List.any_eq_true.mp hex
  obtain rfl : c.fid = f := beq_iff_eq.mp hcf
  obtain ⟨_, hchip, hbody, hred⟩ := hEach c hcMem
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h1 r1 h2 hbtvrs hvsOk
    (hred d' hdLt ws h1 r1 h2 evN)
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-- Assemble `BigBoundHookBelow` for arbitrary `boundFids` from `checkFrontendBindings = true`
at `(63 ≤ slope, 73 ≤ slack, maxDepth ≤ Lower.natLimit)`. -/
theorem checkFrontendBindings_sound {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {boundFids : List FunId}
    {cands : List FrontendBindingCand} {slope slack maxDepth : Nat}
    (fc : TypedGadgets.FieldCompatible64 F)
    (h : checkFrontendBindings P cert plan s boundFids cands = true)
    (hs : 63 ≤ slope) (ht : 73 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundHookBelow P cert plan s.world boundFids (some (slope, slack)) maxDepth :=
  checkFrontendBindings_sound_of_bound fc h (Or.inl ⟨hs, ht⟩) hmax

/-- Tight-slope `BigBoundHookBelow` assembly from `checkFrontendBindings = true`
at any `slope` (including `slope = 0`) with `136 ≤ slack` and `maxDepth ≤ Lower.natLimit`. -/
theorem checkFrontendBindings_sound_tight {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Aiur.Generic.Source F} {boundFids : List FunId}
    {cands : List FrontendBindingCand} {slope slack maxDepth : Nat}
    (fc : TypedGadgets.FieldCompatible64 F)
    (h : checkFrontendBindings P cert plan s boundFids cands = true)
    (ht : 136 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundHookBelow P cert plan s.world boundFids (some (slope, slack)) maxDepth :=
  checkFrontendBindings_sound_of_bound fc h (Or.inr ht) hmax

/-- Driver specialization (`Fp = ZMod Goldilocks`, `FieldCompatible64`): passing
`checkFrontendLinked l = true` discharges `hBound` (`BigBoundHookBelow`) directly on
`(StructuredEntry.functionsOnly l.firWork, l.lowered.cert, l.bigNatPlan,
l.prepared.environment.source.world, l.boundFunIds)`. -/
theorem checkFrontendLinked_sound {l : Driver.TypedLinked}
    {slope slack maxDepth : Nat}
    (h : checkFrontendLinked l = true)
    (hs : 63 ≤ slope) (ht : 73 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundHookBelow (StructuredEntry.functionsOnly l.firWork)
      l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
      (some (slope, slack)) maxDepth :=
  checkFrontendBindings_sound TypedGadgets.fieldCompatible64_goldilocks h hs ht hmax

/-- Tight-slope driver specialization (`slope = 0, slack = 136` works) discharging `hBound`
(`BigBoundHookBelow`) directly from `checkFrontendLinked l = true`. -/
theorem checkFrontendLinked_sound_tight {l : Driver.TypedLinked}
    {slope slack maxDepth : Nat}
    (h : checkFrontendLinked l = true)
    (ht : 136 ≤ slack) (hmax : maxDepth ≤ Lower.natLimit) :
    BigBoundHookBelow (StructuredEntry.functionsOnly l.firWork)
      l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
      (some (slope, slack)) maxDepth :=
  checkFrontendBindings_sound_tight TypedGadgets.fieldCompatible64_goldilocks h ht hmax

/-! ## Section 5: Axiom Fences -/

/-- info: 'IxCC.AiurBackend.FrontendBindings.hashWords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hashWords_sound

/-- info: 'IxCC.AiurBackend.FrontendBindings.hashWords_sound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hashWords_sound_tight

/-- info: 'IxCC.AiurBackend.FrontendBindings.digestWordsEq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestWordsEq_sound

/-- info: 'IxCC.AiurBackend.FrontendBindings.checkFrontendBindings_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFrontendBindings_sound

/-- info: 'IxCC.AiurBackend.FrontendBindings.checkFrontendBindings_sound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFrontendBindings_sound_tight

/-- info: 'IxCC.AiurBackend.FrontendBindings.checkFrontendLinked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFrontendLinked_sound

/-- info: 'IxCC.AiurBackend.FrontendBindings.checkFrontendLinked_sound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFrontendLinked_sound_tight

end IxCC.AiurBackend.FrontendBindings
