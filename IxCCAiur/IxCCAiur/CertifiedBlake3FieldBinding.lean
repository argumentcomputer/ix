import IxCCAiur.CertifiedBlake3FieldChip

/-! # Field-word `blake3.compress` chip bindings for the field-lowering entry gate

Under `--field-lower` the `UInt32` words of `StarkWire.blake3Compress` are raw-`Field` naturals
(`.nat b`; the counter halves get the unbounded `b = 2^56`), so a function bound to `blake3.compress` gets the Aiur body
`blake3CompressFieldStructBody` instead of `blake3CompressStructBody`. This module checks such a
binding the same way `CertifiedBlake3Binding` checks the `UInt32::U32` one:

* the `Digest32` / `Block16` data layouts are single-constructor structures of unboxed
  raw-`Field` naturals (`checkNatStructLayout`; the result's bounds must cover `UInt32`), the
  length and flags bounds are at most `2^32`, and the parameter and return representations of
  `g` are unchanged by BigNat lowering;
* the `< 2^32` bound of each input word is not taken from its representation: it follows from
  the body's `UInt32::from_field` calls, whose library definition is checked;
* the bound Aiur function is exactly `blake3CompressFieldStructBody` with no boxed words;
* the compiled FIR body passes `checkB3CompressFir` (FIR values do not depend on the
  representation, so the symbolic check is shared).

`B3Wit` joins both kinds of witness, and `evaluateEntryFieldLowerB3AllChecks` /
`fieldLowerB3AllChecks_implies_linked` attach them to the field-lowering entry gate. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.CertifiedBlake3FieldBinding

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
open IxCC.AiurBackend.CompressionIntrinsics (FieldWordsStructSpec blake3CompressFieldStructBody)
open IxCC.AiurBackend.InlineFuseProof (WorldHasFns)
open IxCC.AiurBackend.CertifiedBlake3Binding (allIdx allIdx_spec checkSlotClean slotClean_of_check
  B3CompressWit checkB3CompressWit boundSound_of_checkB3CompressWit checkB3CompressFir_key
  findB3CompressWits)
open IxCC.AiurBackend.CertifiedBlake3FieldChip
open IxCC.AiurBackend.FirSym (checkB3CompressFir checkB3CompressFir_sound)

/-! ## Field-word structure layouts -/

/-- Decidable form of `NatStructLayout`. -/
def checkNatStructLayout (P : Program) (cert : ShapeCert) (d : Nat) (k : CtorKey)
    (idx n lb : Nat) : Bool :=
  (match cert.data? d with
   | some D =>
     match D.ctors with
     | [(k', fl)] =>
       decide (k' = k) && decide (fl.length = n) &&
         fl.all fun sh => natRepAtLeast lb (repOf P cert (scanFeatures P) sh)
     | _ => false
   | none => false) &&
  (match P.ctors[idx]? with
   | some e => decide (e.key = k) && decide (e.arity = n)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = k) || decide (i = idx)) &&
  !dataIsPtr P cert (scanFeatures P) d

theorem natStructLayout_of_check {P : Program} {cert : ShapeCert} {d : Nat} {k : CtorKey}
    {idx n lb : Nat} (h : checkNatStructLayout P cert d k idx n lb = true) :
    NatStructLayout P cert d k idx n lb := by
  unfold checkNatStructLayout at h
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

/-! ## The field-word binding witness and its check -/

/-- Everything a field-word `blake3.compress` binding check needs, found by the driver. -/
structure B3CompressFieldWit where
  g : FunId
  dCv : Nat
  dM : Nat
  dOut : Nat
  iD : Nat
  iB : Nat
  kD : CtorKey
  kB : CtorKey
  sCv : FieldWordsStructSpec
  sM : FieldWordsStructSpec
  dOutDesc : WitnessIO.DigestWordsDesc
  cvN : String
  mN : String
  loN : String
  hiN : String
  lenN : String
  flN : String
  bLo : Nat
  bHi : Nat
  bLen : Nat
  bFl : Nat
  depth : Nat
  steps : Nat

/-- The parameter names of a witness. -/
def B3CompressFieldWit.names (w : B3CompressFieldWit) : List String :=
  [w.cvN, w.mN, w.loN, w.hiN, w.lenN, w.flN]

/-- The Aiur body of a witness: every word an unboxed `Field`. -/
def B3CompressFieldWit.body (w : B3CompressFieldWit) : Lower.Expr :=
  blake3CompressFieldStructBody w.sCv w.sM w.dOutDesc (List.replicate 8 false)
    w.cvN w.mN w.loN w.hiN w.lenN w.flN false false false false

/-- The FIR parameter representations of a field-word bound `blake3.compress`. -/
def B3CompressFieldWit.paramReps (w : B3CompressFieldWit) : List Rep :=
  [.data w.dCv, .data w.dM, .nat w.bLo, .nat w.bHi, .nat w.bLen, .nat w.bFl]

/-- **Check** of one field-word `blake3.compress` binding of `P` against the reference
functions `fns`. -/
def checkB3CompressFieldWit (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn)
    (w : B3CompressFieldWit) : Bool :=
  checkNatStructLayout P cert w.dCv w.kD w.iD 8 0 &&
  checkNatStructLayout P cert w.dM w.kB w.iB 16 0 &&
  checkNatStructLayout P cert w.dOut w.kD w.iD 8 U32.base &&
  decide (w.bLen ≤ U32.base ∧ w.bFl ≤ U32.base) &&
  decide (qualifyName w.sCv.enumName = dataQName w.dCv ∧ w.sCv.mkCtor = ctorNameOf w.iD w.kD ∧
    w.sCv.isObjs = List.replicate 8 false) &&
  decide (qualifyName w.sM.enumName = dataQName w.dM ∧ w.sM.mkCtor = ctorNameOf w.iB w.kB ∧
    w.sM.isObjs = List.replicate 16 false) &&
  decide (qualifyName w.dOutDesc.enumName = dataQName w.dOut ∧
    w.dOutDesc.mkCtor = ctorNameOf w.iD w.kD) &&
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

variable {F : Type} [Field F] [DecidableEq F]

/-- **Soundness of the field-word binding check**: a passing `checkB3CompressFieldWit` gives the
gate obligation for `(w.g, qualified (funName w.g))` in any world that holds the BLAKE3 library,
the `UInt32::from_field` contract and the reference functions. -/
theorem boundSound_of_checkB3CompressFieldWit {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {fns : List Fn} {w : B3CompressFieldWit}
    (fc : Gadgets.FieldCompatible F) (lib : Blake3Spec.Blake3LibraryWorld world)
    (hu32ff : U32FromFieldSpec world)
    (hfns : WorldHasFns world fns)
    (h : checkB3CompressFieldWit P cert plan fns w = true) (slope : Nat) :
    BigBoundSoundRelative P cert plan world w.g (qualified (funName w.g)) slope (w.depth + 1) := by
  unfold checkB3CompressFieldWit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lCv, lM⟩, lOut⟩, ⟨hbLen, hbFl⟩⟩, nCv⟩, nM⟩, nOut⟩, hfun⟩, hret⟩, hretBig⟩,
    hclean⟩,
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
  let S : Blake3CompressFieldChipShape P cert w.g w.sCv w.sM w.dOutDesc w.kD w.kB :=
    { dCv := w.dCv, dM := w.dM, dOut := w.dOut, iD := w.iD, iB := w.iB
      bLo := w.bLo, bHi := w.bHi, bLen := w.bLen, bFl := w.bFl
      lCv := natStructLayout_of_check lCv
      lM := natStructLayout_of_check lM
      lOut := natStructLayout_of_check lOut
      nCv := nCv, nM := nM, nOut := nOut, hLen := hbLen, hFl := hbFl
      params := fun fd hf => (hfd fd hf).1
      ret := hret }
  obtain ⟨f, hf, hd⟩ := List.any_eq_true.mp hany
  obtain ⟨hname, hps, hbody⟩ : f.name = funName w.g ∧ f.params.map Prod.fst = w.names ∧
      f.body = w.body := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have hwf : WorldHasFn world (qualified (funName w.g)) w.names
      (qualifyExprF F (blake3CompressFieldStructBody w.sCv w.sM w.dOutDesc
        (List.replicate 8 false) w.cvN w.mN w.loN w.hiN w.lenN w.flN false false false false)) := by
    have := hfns f hf
    rw [hname, hps, hbody] at this
    exact this
  have hchip := blake3CompressField_chipSpec (F := F) hk fc
    (CertifiedBlake3FieldBody.FieldCompressContracts.ofLibraryWorld
      (Blake3Spec.u32Compat_of_fieldCompatible fc) lib) hu32ff S hnd hwf
  have hslots : BigSlotBridge (F := F) P cert plan w.g :=
    CodecBytesBoundSound.BigSlotBridge.ofBaseClean (slotClean_of_check hclean)
      (fun fd hf => by
        obtain ⟨hp, hb⟩ := hfd fd hf
        refine ⟨hb, ?_⟩
        rw [hp]
        intro r hr
        simp only [B3CompressFieldWit.paramReps, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CleanBaseRep])
      ⟨hretBig, by rw [hret]; simp [CleanBaseRep]⟩
  exact CodecBytesBoundSound.BigBoundSoundRelative.ofChipSpecConst hchip hslots
    (fun vs v ⟨c1, c2, cv, m, lo, hi, len, fl, hk1, hk2, hvs, hv⟩ => by
      subst hvs; subst hv
      exact ⟨w.depth + 1, Nat.le_refl _,
        (checkB3CompressFir_sound hcOut hk1 hk2 cv m lo hi len fl (Nat.le_refl _)).2⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩)

/-! ## Both kinds of binding at the field-lowering gate -/

/-- A `blake3.compress` binding witness: `UInt32::U32` words or unboxed `Field` words. -/
inductive B3Wit where
  | u32 (w : B3CompressWit)
  | field (w : B3CompressFieldWit)

/-- The bound function of a witness. -/
def B3Wit.g : B3Wit → FunId
  | .u32 w => w.g
  | .field w => w.g

/-- The FIR call depth of a witness. -/
def B3Wit.depth : B3Wit → Nat
  | .u32 w => w.depth
  | .field w => w.depth

/-- Whether a witness binds the `UInt32::U32` lowering. -/
def B3Wit.isU32 : B3Wit → Bool
  | .u32 _ => true
  | .field _ => false

/-- The check of one witness. -/
def checkB3Wit (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) :
    B3Wit → Bool
  | .u32 w => checkB3CompressWit P cert plan fns w
  | .field w => checkB3CompressFieldWit P cert plan fns w

open Driver (F)
open CertifiedEntryGate (entryBigLowering)
open CertifiedEntryFused (FieldLowerChain FieldLowerGateObligations evaluateEntryFieldLowerChecks
  fieldLowerChecks_implies_linked)
open CertifiedPassChain (EntryAbi CertifiedEntryLinked CertifiedBuildOptions)

/-- The chip bindings of a list of witnesses: each bound to its own qualified name. -/
def b3AllBindings (wits : List B3Wit) : List (FunId × String) :=
  wits.map fun w => (w.g, qualified (funName w.g))

/-- The clock slack covering every witness. -/
def b3AllSlack (wits : List B3Wit) : Nat :=
  wits.foldr (fun w m => max (w.depth + 1) m) 0

theorem le_b3AllSlack {wits : List B3Wit} {w : B3Wit} (hw : w ∈ wits) :
    w.depth + 1 ≤ b3AllSlack wits := by
  induction wits with
  | nil => cases hw
  | cons x xs ih =>
    simp only [b3AllSlack, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **Binding check** of the field-lowering gate over both kinds of witness: no witness, or the
BLAKE3 library of the final source (with `UInt32::from_field` when a field-word witness is
present), the reference functions' names, and every witness against the gate's BigNat plan. -/
def checkB3AllBindings (l : Driver.TypedLinked) (c : FieldLowerChain) (wits : List B3Wit) :
    Bool :=
  wits.isEmpty ||
  match entryBigLowering l with
  | .error _ => false
  | .ok (_, plan) =>
    Blake3Spec.checkBlake3World l.prepared.environment.source &&
    (wits.all B3Wit.isU32 || checkU32FromField l.prepared.environment.source) &&
    InlineFuseDriverBridge.checkLibNoProgCallsExcept c.skip l.prepared.environment.source &&
    decide (c.fnsRun.map (·.name)).Nodup &&
    wits.all (checkB3Wit (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan c.fnsRun)

/-- A passing `checkB3AllBindings` discharges the field-lowering gate's binding obligations. -/
def _root_.IxCC.AiurBackend.CertifiedEntryFused.FieldLowerGateObligations.blake3All
    (l : Driver.TypedLinked) (c : FieldLowerChain) (wits : List B3Wit)
    (h : checkB3AllBindings l c wits = true) :
    FieldLowerGateObligations l c (b3AllBindings wits) where
  bindSlope := 0
  bindSlack := b3AllSlack wits
  boundSound lp plan hlow g chip hmem := by
    obtain ⟨w, hw, hgw⟩ := List.mem_map.mp hmem
    unfold checkB3AllBindings at h
    rw [hlow] at h
    have hne : wits.isEmpty = false := by
      cases wits with
      | nil => cases hw
      | cons _ _ => rfl
    simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨hb3, hff⟩, hlib⟩, hnd⟩, hall⟩ := h
    simp only [Prod.mk.injEq] at hgw
    obtain ⟨rfl, rfl⟩ := hgw
    have libS := Blake3Spec.blake3LibraryWorld_of_check hb3
    have lib := StreamElimBridge.blake3LibraryWorld_unfusedWorldExcept (fnsRun := c.fnsRun) hlib
      libS
    have hfns : WorldHasFns (InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun) c.fnsRun :=
      InlineFuseProof.overlayWorld_hasFns _ hnd
    have hw' := List.all_eq_true.mp hall w hw
    cases w with
    | u32 w =>
      exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3AllSlack hw)
        (boundSound_of_checkB3CompressWit Aiur.Library.U32.Goldilocks.compatible lib hfns hw' 0)
    | field w =>
      have hffc : checkU32FromField l.prepared.environment.source = true := by
        rcases hff with hu | hf
        · have := List.all_eq_true.mp hu _ hw
          simp [B3Wit.isU32] at this
        · exact hf
      have hu32ff := u32FromFieldSpec_unfusedWorldExcept (fnsRun := c.fnsRun) hlib
        (u32FromFieldSpec_of_check libS hffc)
      exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3AllSlack hw)
        (boundSound_of_checkB3CompressFieldWit Gadgets.goldilocks_fieldCompatible lib hu32ff
          hfns hw' 0)

/-- Candidate field-word witnesses for every reference function whose body is a lowered
`blake3.compress` with unboxed words (untrusted search; `checkB3AllBindings` decides them). -/
def findB3CompressFieldWits (l : Driver.TypedLinked) (fnsRun : List Fn) (depth steps : Nat) :
    List B3CompressFieldWit :=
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
      match P.fun? g, CompressionIntrinsics.findFieldWordsStructSpec enums 8 cvTy,
          CompressionIntrinsics.findFieldWordsStructSpec enums 16 mTy,
          CompressionIntrinsics.findDigestWordsSpec enums f.result with
      | some fd, some sCv, some sM, some (dOutDesc, _) =>
        let w0 : B3CompressFieldWit :=
          { g, dCv := 0, dM := 0, dOut := 0, iD := 0, iB := 0, kD := default, kB := default,
            sCv, sM, dOutDesc, cvN, mN, loN, hiN, lenN, flN, bLo := 0, bHi := 0, bLen := 0,
            bFl := 0, depth, steps }
        if f.body != w0.body then none else
        match funParamReps P cert g fd, funRetRep P cert g with
        | [.data dCv, .data dM, .nat bLo, .nat bHi, .nat bLen, .nat bFl], .data dOut =>
          match keyOf dCv, keyOf dM with
          | some kD, some kB =>
            match P.ctors.findIdx? (fun e => decide (e.key = kD)),
                P.ctors.findIdx? (fun e => decide (e.key = kB)) with
            | some iD, some iB =>
              some { w0 with dCv, dM, dOut, iD, iB, kD, kB, bLo, bHi, bLen, bFl }
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _, _, _ => none
    | _, _ => none

/-- Candidate witnesses of both kinds. -/
def findB3AllWits (l : Driver.TypedLinked) (fnsRun : List Fn) (depth steps : Nat) :
    List B3Wit :=
  (findB3CompressWits l fnsRun depth steps).map .u32 ++
    (findB3CompressFieldWits l fnsRun depth steps).map .field

/-- The field-lowering entry gate together with the `blake3.compress` binding check. -/
def evaluateEntryFieldLowerB3AllChecks (abi : EntryAbi) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit)
    (fuelEraseMin : Nat) (c : FieldLowerChain) (wits : List B3Wit) :
    Except String Unit := do
  evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c (b3AllBindings wits)
  unless checkB3AllBindings l c wits do
    throw "field-lower entry gate: blake3.compress bindings failed their checks"

/-- **Soundness of the field-lowering gate with `blake3.compress` bindings of both kinds**: the
front recheck and a passing `evaluateEntryFieldLowerB3AllChecks` construct
`CertifiedEntryLinked abi front i`. -/
theorem fieldLowerB3AllChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FieldLowerChain} {wits : List B3Wit}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryFieldLowerB3AllChecks abi l front i opts srcWit fuelEraseMin c wits = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFieldLowerB3AllChecks at h
  cases hg : evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c
      (b3AllBindings wits) with
  | error e => rw [hg] at h; cases h
  | ok u =>
    cases u
    rw [hg] at h
    cases hl : checkB3AllBindings l c wits with
    | false => simp [hl] at h
    | true =>
      exact fieldLowerChecks_implies_linked hFront
        (FieldLowerGateObligations.blake3All l c wits hl) hg

end IxCC.AiurBackend.CertifiedBlake3FieldBinding
