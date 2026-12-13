import IxCCAiur.CertifiedBlake3Chip
import IxCCAiur.CertifiedEntryFused
import IxCCAiur.StreamElimBridge

/-! # `blake3.compress` chip bindings for the field-lowering entry gate

A compiled function `g` bound to `blake3.compress` keeps its FIR body (the compiled
`StarkWire.blake3Compress`) while its Aiur body is replaced by `blake3CompressStructBody`. This
module discharges the gate obligation `BigBoundSoundRelative … g (qualified (funName g)) …` for
such a binding by a decidable check over a witness `B3CompressWit`:

* the `Digest32` / `Block16` data layouts (`checkU32StructLayout`) and the parameter and return
  representations of `g`, unchanged by BigNat lowering (`checkSlotClean`);
* the bound Aiur function in the reference functions is exactly `blake3CompressStructBody` on
  the witness's structure specifications and parameter names;
* the compiled FIR body passes `checkB3CompressFir`.

`boundSound_of_checkB3CompressWit` turns a passing check into the obligation, through the chip
specification `CertifiedBlake3Chip.blake3Compress_chipSpec` and the FIR simulation
`FirSym.checkB3CompressFir_sound`. `FieldLowerGateObligations.blake3` and
`fieldLowerB3Checks_implies_linked` attach the check to the field-lowering entry gate. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.CertifiedBlake3Binding

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (Fn qualified qualifyName qualifyExprF ctorNameOf funName)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep repOf dataIsPtr dataFieldNeedsPtr dataQName scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (bigFast paramBigReps retBigRep bigDataFieldRep)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.CodecBytesBoundSound (BigSlotBridge DataIdsSlotClean CleanBaseRep)
open IxCC.AiurBackend.CompressionIntrinsics (U32StructSpec blake3CompressStructBody)
open IxCC.AiurBackend.InlineFuseProof (WorldHasFns)
open IxCC.AiurBackend.CertifiedBlake3Chip
open IxCC.AiurBackend.FirSym (checkB3CompressFir checkB3CompressFir_sound)

/-! ## Indexed `all` -/

/-- `p i a` for every entry `a` at index `i` of `l`. -/
def allIdx {α : Type} (l : List α) (p : Nat → α → Bool) : Bool :=
  (List.range l.length).all fun i =>
    match l[i]? with
    | some a => p i a
    | none => true

theorem allIdx_spec {α : Type} {l : List α} {p : Nat → α → Bool} (h : allIdx l p = true)
    {i : Nat} {a : α} (hi : l[i]? = some a) : p i a = true := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  simp only [hi] at this
  exact this

/-! ## `UInt32` structure layouts -/

/-- Decidable form of `U32StructLayout`. -/
def checkU32StructLayout (P : Program) (cert : ShapeCert) (d : Nat) (k : CtorKey) (idx n : Nat) :
    Bool :=
  (match cert.data? d with
   | some D =>
     match D.ctors with
     | [(k', fl)] =>
       decide (k' = k) && decide (fl.length = n) &&
         fl.all fun sh => decide (repOf P cert (scanFeatures P) sh = .w32)
     | _ => false
   | none => false) &&
  (match P.ctors[idx]? with
   | some e => decide (e.key = k) && decide (e.arity = n)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = k) || decide (i = idx)) &&
  !dataIsPtr P cert (scanFeatures P) d

theorem u32StructLayout_of_check {P : Program} {cert : ShapeCert} {d : Nat} {k : CtorKey}
    {idx n : Nat} (h : checkU32StructLayout P cert d k idx n = true) :
    U32StructLayout P cert d k idx n := by
  unfold checkU32StructLayout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hD, hrow⟩, huniq⟩, hptr⟩ := h
  refine ⟨?_, ?_, ?_, hptr⟩
  · split at hD
    · next D hd =>
      split at hD
      · next k' fl hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
        obtain ⟨⟨rfl, hl⟩, hall⟩ := hD
        exact ⟨D, hd, fl, hc, hl, hall⟩
      · cases hD
    · cases hD
  · split at hrow
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
      exact ⟨e, he, hrow.1, hrow.2⟩
    · cases hrow
  · intro i e hi hk
    have := allIdx_spec huniq hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-! ## Slots unchanged by BigNat lowering -/

/-- Decidable form of `CleanBaseRep`. -/
def cleanBaseRepB (dids : List Nat) : Rep → Bool
  | .data d => decide (d ∈ dids)
  | .obj => false
  | _ => true

theorem cleanBaseRep_of {dids : List Nat} {r : Rep} (h : cleanBaseRepB dids r = true) :
    CleanBaseRep dids r := by
  cases r <;> simp_all [cleanBaseRepB, CleanBaseRep]

/-- Decidable form of `DataIdsSlotClean`. -/
def checkSlotClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (dids : List Nat) :
    Bool :=
  dids.all fun d =>
    match cert.data? d with
    | none => true
    | some D =>
      decide ((bigFast P cert).isPtrData d = dataIsPtr P cert (scanFeatures P) d) &&
      allIdx D.ctors fun ci kf =>
        allIdx kf.2 fun fi sh =>
          cleanBaseRepB dids (repOf P cert (scanFeatures P) sh) &&
          decide (bigDataFieldRep plan (bigFast P cert) d ci fi sh =
            .base (repOf P cert (scanFeatures P) sh)) &&
          decide ((bigFast P cert).dataFieldNeedsPtr d (repOf P cert (scanFeatures P) sh) =
            dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh))

theorem slotClean_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} (h : checkSlotClean P cert plan dids = true) :
    DataIdsSlotClean P cert plan dids := by
  intro d hd D hD
  have h1 := List.all_eq_true.mp h d hd
  simp only [hD, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hptr, hctors⟩ := h1
  refine ⟨hptr, fun ci k fl hci fi sh hfi => ?_⟩
  have h2 := allIdx_spec hctors hci
  have h3 := allIdx_spec h2 hfi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨cleanBaseRep_of h3.1.1, h3.1.2, h3.2⟩

/-! ## The binding witness and its check -/

/-- Everything a `blake3.compress` binding check needs, found by the driver. -/
structure B3CompressWit where
  g : FunId
  dCv : Nat
  dM : Nat
  dOut : Nat
  iD : Nat
  iB : Nat
  kD : CtorKey
  kB : CtorKey
  sCv : U32StructSpec
  sM : U32StructSpec
  sOut : U32StructSpec
  cvN : String
  mN : String
  loN : String
  hiN : String
  lenN : String
  flN : String
  depth : Nat
  steps : Nat

/-- The parameter names of a witness. -/
def B3CompressWit.names (w : B3CompressWit) : List String :=
  [w.cvN, w.mN, w.loN, w.hiN, w.lenN, w.flN]

/-- The Aiur body of a witness. -/
def B3CompressWit.body (w : B3CompressWit) : Lower.Expr :=
  blake3CompressStructBody w.sCv w.sM w.sOut w.cvN w.mN w.loN w.hiN w.lenN w.flN

/-- The FIR parameter representations of a bound `blake3.compress`. -/
def B3CompressWit.paramReps (w : B3CompressWit) : List Rep :=
  [.data w.dCv, .data w.dM, .w32, .w32, .w32, .w32]

/-- **Check** of one `blake3.compress` binding of `P` against the reference functions `fns`. -/
def checkB3CompressWit (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn)
    (w : B3CompressWit) : Bool :=
  checkU32StructLayout P cert w.dCv w.kD w.iD 8 &&
  checkU32StructLayout P cert w.dM w.kB w.iB 16 &&
  checkU32StructLayout P cert w.dOut w.kD w.iD 8 &&
  decide (qualifyName w.sCv.enumName = dataQName w.dCv ∧ w.sCv.mkCtor = ctorNameOf w.iD w.kD) &&
  decide (qualifyName w.sM.enumName = dataQName w.dM ∧ w.sM.mkCtor = ctorNameOf w.iB w.kB) &&
  decide (qualifyName w.sOut.enumName = dataQName w.dOut ∧
    w.sOut.mkCtor = ctorNameOf w.iD w.kD) &&
  (match P.fun? w.g with
   | some fd =>
     decide (funParamReps P cert w.g fd = w.paramReps) &&
     decide (paramBigReps cert plan (bigFast P cert) w.g fd =
       (funParamReps P cert w.g fd).map BigRep.base)
   | none => false) &&
  decide (funRetRep P cert w.g = .data w.dOut) &&
  decide (retBigRep cert plan (bigFast P cert) w.g = .base (funRetRep P cert w.g)) &&
  checkSlotClean P cert plan [w.dCv, w.dM, w.dOut] &&
  decide w.names.Nodup &&
  fns.any (fun f => f.name == funName w.g && f.params.map Prod.fst == w.names &&
    f.body == w.body) &&
  (checkB3CompressFir P w.g w.kD w.kB w.depth w.steps).isSome

theorem checkB3CompressFir_key {P : Program} {g : FunId} {kD kB : CtorKey} {n S : Nat}
    {cOut : CtorInfo} (h : checkB3CompressFir P g kD kB n S = some cOut) : cOut.key = kD := by
  unfold checkB3CompressFir at h
  generalize FirSym.refCompress FirSym.b3CvIds FirSym.b3MIds 26 27 28 29 (FirSym.b3InitTab kD kB) = R at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    split at h
    · split at h
      · next hc =>
        cases h
        exact hc.2
      · cases h
    · cases h
  · cases h

variable {F : Type} [Field F] [DecidableEq F]

/-- **Soundness of the binding check**: a passing `checkB3CompressWit` gives the gate obligation
for `(w.g, qualified (funName w.g))` in any world that holds the BLAKE3 library and the
reference functions. -/
theorem boundSound_of_checkB3CompressWit {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {fns : List Fn} {w : B3CompressWit}
    (hc : U32.Compatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    (hfns : WorldHasFns world fns)
    (h : checkB3CompressWit P cert plan fns w = true) (slope : Nat) :
    BigBoundSoundRelative P cert plan world w.g (qualified (funName w.g)) slope (w.depth + 1) := by
  unfold checkB3CompressWit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lCv, lM⟩, lOut⟩, nCv⟩, nM⟩, nOut⟩, hfun⟩, hret⟩, hretBig⟩, hclean⟩,
    hnd⟩, hany⟩, hfir⟩ := h
  obtain ⟨cOut, hcOut⟩ := Option.isSome_iff_exists.mp hfir
  have hk := checkB3CompressFir_key hcOut
  have hfd : ∀ fd, P.fun? w.g = some fd →
      funParamReps P cert w.g fd = w.paramReps ∧
      paramBigReps cert plan (bigFast P cert) w.g fd =
        (funParamReps P cert w.g fd).map BigRep.base := by
    intro fd hfd
    rw [hfd] at hfun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfun
    exact hfun
  let S : Blake3CompressChipShape P cert w.g w.sCv w.sM w.sOut w.kD w.kB :=
    { dCv := w.dCv, dM := w.dM, dOut := w.dOut, iD := w.iD, iB := w.iB
      lCv := u32StructLayout_of_check lCv
      lM := u32StructLayout_of_check lM
      lOut := u32StructLayout_of_check lOut
      nCv := nCv, nM := nM, nOut := nOut
      params := fun fd hf => (hfd fd hf).1
      ret := hret }
  obtain ⟨f, hf, hd⟩ := List.any_eq_true.mp hany
  obtain ⟨hname, hps, hbody⟩ : f.name = funName w.g ∧ f.params.map Prod.fst = w.names ∧
      f.body = w.body := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have hwf : WorldHasFn world (qualified (funName w.g)) w.names
      (qualifyExprF F (blake3CompressStructBody w.sCv w.sM w.sOut
        w.cvN w.mN w.loN w.hiN w.lenN w.flN)) := by
    have := hfns f hf
    rw [hname, hps, hbody] at this
    exact this
  have hchip := blake3Compress_chipSpec (F := F) hk hc lib S hnd hwf
  have hslots : BigSlotBridge (F := F) P cert plan w.g :=
    CodecBytesBoundSound.BigSlotBridge.ofBaseClean (slotClean_of_check hclean)
      (fun fd hf => by
        obtain ⟨hp, hb⟩ := hfd fd hf
        refine ⟨hb, ?_⟩
        rw [hp]
        intro r hr
        simp only [B3CompressWit.paramReps, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CleanBaseRep])
      ⟨hretBig, by rw [hret]; simp [CleanBaseRep]⟩
  exact CodecBytesBoundSound.BigBoundSoundRelative.ofChipSpecConst hchip hslots
    (fun vs v ⟨c1, c2, cv, m, lo, hi, len, fl, hk1, hk2, hvs, hv⟩ => by
      subst hvs; subst hv
      exact ⟨w.depth + 1, Nat.le_refl _,
        (checkB3CompressFir_sound hcOut hk1 hk2 cv m lo hi len fl (Nat.le_refl _)).2⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩)

/-! ## The field-lowering gate with `blake3.compress` bindings -/

open Driver (F)
open CertifiedEntryGate (entryBigLowering)
open CertifiedEntryFused (FieldLowerChain FieldLowerGateObligations evaluateEntryFieldLowerChecks
  fieldLowerChecks_implies_linked)
open CertifiedPassChain (EntryAbi CertifiedEntryLinked CertifiedBuildOptions)

/-- The chip bindings of a list of witnesses: each bound to its own qualified name. -/
def b3Bindings (wits : List B3CompressWit) : List (FunId × String) :=
  wits.map fun w => (w.g, qualified (funName w.g))

/-- The clock slack covering every witness. -/
def b3Slack (wits : List B3CompressWit) : Nat :=
  wits.foldr (fun w m => max (w.depth + 1) m) 0

theorem le_b3Slack {wits : List B3CompressWit} {w : B3CompressWit} (hw : w ∈ wits) :
    w.depth + 1 ≤ b3Slack wits := by
  induction wits with
  | nil => cases hw
  | cons x xs ih =>
    simp only [b3Slack, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **Binding check** of the field-lowering gate: no witness, or the BLAKE3 library of the final
source, the reference functions' names, and every witness against the gate's BigNat plan. -/
def checkB3Bindings (l : Driver.TypedLinked) (c : FieldLowerChain) (wits : List B3CompressWit) :
    Bool :=
  wits.isEmpty ||
  match entryBigLowering l with
  | .error _ => false
  | .ok (_, plan) =>
    Blake3Spec.checkBlake3World l.prepared.environment.source &&
    InlineFuseDriverBridge.checkLibNoProgCallsExcept c.skip l.prepared.environment.source &&
    decide (c.fnsRun.map (·.name)).Nodup &&
    wits.all (checkB3CompressWit (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
      c.fnsRun)

/-- A passing `checkB3Bindings` discharges the field-lowering gate's binding obligations. -/
def _root_.IxCC.AiurBackend.CertifiedEntryFused.FieldLowerGateObligations.blake3
    (l : Driver.TypedLinked) (c : FieldLowerChain) (wits : List B3CompressWit)
    (h : checkB3Bindings l c wits = true) :
    FieldLowerGateObligations l c (b3Bindings wits) where
  bindSlope := 0
  bindSlack := b3Slack wits
  boundSound lp plan hlow g chip hmem := by
    obtain ⟨w, hw, hgw⟩ := List.mem_map.mp hmem
    unfold checkB3Bindings at h
    rw [hlow] at h
    have hne : wits.isEmpty = false := by
      cases wits with
      | nil => cases hw
      | cons _ _ => rfl
    simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb3, hlib⟩, hnd⟩, hall⟩ := h
    simp only [Prod.mk.injEq] at hgw
    obtain ⟨rfl, rfl⟩ := hgw
    have lib := StreamElimBridge.blake3LibraryWorld_unfusedWorldExcept (fnsRun := c.fnsRun) hlib
      (Blake3Spec.blake3LibraryWorld_of_check hb3)
    have hfns : WorldHasFns (InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun) c.fnsRun :=
      InlineFuseProof.overlayWorld_hasFns _ hnd
    exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3Slack hw)
      (boundSound_of_checkB3CompressWit Aiur.Library.U32.Goldilocks.compatible lib hfns
        (List.all_eq_true.mp hall w hw) 0)

/-- Candidate witnesses for every reference function whose body is a lowered
`blake3.compress` (untrusted search; `checkB3Bindings` decides them). -/
def findB3CompressWits (l : Driver.TypedLinked) (fnsRun : List Fn) (depth steps : Nat) :
    List B3CompressWit :=
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let enums := l.lowered.program.enums
  let keyOf (d : Nat) : Option CtorKey :=
    match cert.data? d with
    | some D => match D.ctors with
      | [(k, _)] => some k
      | _ => none
    | none => none
  fnsRun.filterMap fun f =>
    match (f.name.drop 1).toNat?, f.params with
    | some g, [(cvN, cvTy), (mN, mTy), (loN, _), (hiN, _), (lenN, _), (flN, _)] =>
      if funName g != f.name then none else
      match P.fun? g, CompressionIntrinsics.findU32StructSpec enums 8 cvTy,
          CompressionIntrinsics.findU32StructSpec enums 16 mTy,
          CompressionIntrinsics.findU32StructSpec enums 8 f.result with
      | some fd, some sCv, some sM, some sOut =>
        if f.body != blake3CompressStructBody sCv sM sOut cvN mN loN hiN lenN flN then none else
        match funParamReps P cert g fd, funRetRep P cert g with
        | [.data dCv, .data dM, _, _, _, _], .data dOut =>
          match keyOf dCv, keyOf dM with
          | some kD, some kB =>
            match P.ctors.findIdx? (fun e => decide (e.key = kD)),
                P.ctors.findIdx? (fun e => decide (e.key = kB)) with
            | some iD, some iB =>
              some { g, dCv, dM, dOut, iD, iB, kD, kB, sCv, sM, sOut, cvN, mN, loN, hiN, lenN,
                     flN, depth, steps }
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _, _, _ => none
    | _, _ => none

/-- The field-lowering entry gate together with the `blake3.compress` binding check. -/
def evaluateEntryFieldLowerB3Checks (abi : EntryAbi) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit)
    (fuelEraseMin : Nat) (c : FieldLowerChain) (wits : List B3CompressWit) :
    Except String Unit := do
  evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c (b3Bindings wits)
  unless checkB3Bindings l c wits do
    throw "field-lower entry gate: blake3.compress bindings failed their checks"

/-- **Soundness of the field-lowering gate with `blake3.compress` bindings**: the front recheck
and a passing `evaluateEntryFieldLowerB3Checks` construct `CertifiedEntryLinked abi front i`. -/
theorem fieldLowerB3Checks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FieldLowerChain} {wits : List B3CompressWit}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryFieldLowerB3Checks abi l front i opts srcWit fuelEraseMin c wits = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFieldLowerB3Checks at h
  cases hg : evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c
      (b3Bindings wits) with
  | error e => rw [hg] at h; cases h
  | ok u =>
    cases u
    rw [hg] at h
    cases hl : checkB3Bindings l c wits with
    | false => simp [hl] at h
    | true =>
      exact fieldLowerChecks_implies_linked hFront
        (FieldLowerGateObligations.blake3 l c wits hl) hg

end IxCC.AiurBackend.CertifiedBlake3Binding
