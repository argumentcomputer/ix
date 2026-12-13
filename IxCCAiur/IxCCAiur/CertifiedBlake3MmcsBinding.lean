import IxCCAiur.CertifiedBlake3MmcsChip
import IxCCAiur.CertifiedBlake3FirMmcs
import IxCCAiur.CertifiedEntryFusedAug

/-! # `blake3.mmcs_compress` chip bindings for the field-lowering entry gate

A function bound to `blake3.mmcs_compress` (`StarkWire.v6MerkleCompress`) is lowered to
`blake3MmcsCompressBody`. This module checks such a binding the way `CertifiedBlake3FieldBinding`
checks a `blake3.compress` one:

* `DigestBytes` is a single-constructor structure of four inline `U64Bytes`, each eight unboxed
  naturals (`checkDigestBytesLayout`), and the Aiur names of the three `DigestBytesStructSpec`s
  are those of that layout with unboxed bytes (`checkDigestBytesNames`);
* both parameters and the result of `g` have representation `.data dD`, unchanged by BigNat
  lowering, and the `DigestBytes` / `U64Bytes` data are slot-clean;
* the bound Aiur function is exactly `blake3MmcsCompressBody` over two distinct parameter names;
* the compiled FIR body passes `checkB3MmcsFir`.

The `< 256` bound of each input byte is not taken from the representation: the body validates
every byte, so the chip specification only holds of byte-valid inputs
(`CertifiedBlake3MmcsChip.blake3Mmcs_chipSpec`).

`B3WitM` joins these witnesses to the `blake3.compress` ones, and
`evaluateEntryFieldLowerB3MAllChecks` / `fieldLowerB3MAllChecks_implies_linked` attach both to the
field-lowering entry gate. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.CertifiedBlake3MmcsBinding

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (Fn qualified qualifyName qualifyExprF ctorNameOf funName)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep repOf scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep ChipSpec)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (bigFast paramBigReps retBigRep)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.CodecBytesBoundSound (BigSlotBridge CleanBaseRep)
open IxCC.AiurBackend.CompressionIntrinsics (DigestBytesStructSpec blake3MmcsCompressBody)
open IxCC.AiurBackend.InlineFuseProof (WorldHasFns)
open IxCC.AiurBackend.CertifiedBlake3Binding (checkSlotClean slotClean_of_check)
open IxCC.AiurBackend.CertifiedBlake3MmcsChip
open IxCC.AiurBackend.CertifiedBlake3FieldBinding (B3Wit checkB3Wit b3AllSlack le_b3AllSlack
  findB3AllWits)
open IxCC.AiurBackend.FirSym (checkB3MmcsFir checkB3MmcsFir_soundC)

/-! ## The witness and its check -/

/-- Everything a `blake3.mmcs_compress` binding check needs, found by the driver. -/
structure B3MmcsWit where
  g : FunId
  dD : Nat
  dU : Nat
  iD : Nat
  iU : Nat
  kD : CtorKey
  kU : CtorKey
  sA : DigestBytesStructSpec
  sB : DigestBytesStructSpec
  sOut : DigestBytesStructSpec
  aN : String
  bN : String
  depth : Nat
  steps : Nat

/-- The Aiur body of a witness. -/
def B3MmcsWit.body (w : B3MmcsWit) : Lower.Expr :=
  blake3MmcsCompressBody w.sA w.sB w.sOut w.aN w.bN

/-- **Check** of one `blake3.mmcs_compress` binding of `P` against the reference functions
`fns`. -/
def checkB3MmcsWit (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn)
    (w : B3MmcsWit) : Bool :=
  checkDigestBytesLayout P cert w.dD w.dU w.kD w.kU w.iD w.iU &&
  checkDigestBytesNames w.sA w.dD w.dU w.iD w.iU w.kD w.kU &&
  checkDigestBytesNames w.sB w.dD w.dU w.iD w.iU w.kD w.kU &&
  checkDigestBytesNames w.sOut w.dD w.dU w.iD w.iU w.kD w.kU &&
  (match P.fun? w.g with
   | some fd =>
     decide (funParamReps P cert w.g fd = [.data w.dD, .data w.dD]) &&
     decide (paramBigReps cert plan (bigFast P cert) w.g fd =
       (funParamReps P cert w.g fd).map BigRep.base)
   | none => false) &&
  decide (funRetRep P cert w.g = .data w.dD) &&
  decide (retBigRep cert plan (bigFast P cert) w.g = .base (funRetRep P cert w.g)) &&
  checkSlotClean P cert plan [w.dD, w.dU] &&
  decide (w.aN ≠ w.bN) &&
  fns.any (fun f => f.name == funName w.g && f.params.map Prod.fst == [w.aN, w.bN] &&
    f.body == w.body) &&
  (checkB3MmcsFir P w.g w.kD w.kU w.depth w.steps).isSome

variable {F : Type} [Field F] [DecidableEq F]

/-- **Soundness of the `blake3.mmcs_compress` binding check**: a passing `checkB3MmcsWit` gives
the gate obligation for `(w.g, qualified (funName w.g))` in any world that holds the BLAKE3
compression sub-world and the reference functions. -/
theorem boundSound_of_checkB3MmcsWit {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {world : World F} {fns : List Fn} {w : B3MmcsWit}
    (fc : Gadgets.FieldCompatible F) (lib : Blake3Spec.CW.Blake3CompressWorld world)
    (hfns : WorldHasFns world fns)
    (h : checkB3MmcsWit P cert plan fns w = true) (slope : Nat) :
    BigBoundSoundRelative P cert plan world w.g (qualified (funName w.g)) slope (w.depth + 1) := by
  unfold checkB3MmcsWit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hnA⟩, hnB⟩, hnOut⟩, hfun⟩, hret⟩, hretBig⟩, hclean⟩, hne⟩, hany⟩,
    hfir⟩ := h
  obtain ⟨⟨cOut, uOut⟩, hcOut⟩ := Option.isSome_iff_exists.mp hfir
  have hfd : ∀ fd, P.fun? w.g = some fd →
      funParamReps P cert w.g fd = [.data w.dD, .data w.dD] ∧
      paramBigReps cert plan (bigFast P cert) w.g fd =
        (funParamReps P cert w.g fd).map BigRep.base := by
    intro fd hfd
    rw [hfd] at hfun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfun
    exact hfun
  let S : Blake3MmcsChipShape P cert w.g w.sA w.sB w.sOut w.kD w.kU :=
    { dD := w.dD, dU := w.dU, iD := w.iD, iU := w.iU
      layout := digestBytesLayout_of_check hL
      nA := digestBytesNames_of_check hnA
      nB := digestBytesNames_of_check hnB
      nOut := digestBytesNames_of_check hnOut
      params := fun fd hf => (hfd fd hf).1
      ret := hret }
  obtain ⟨f, hf, hd⟩ := List.any_eq_true.mp hany
  obtain ⟨hname, hps, hbody⟩ : f.name = funName w.g ∧ f.params.map Prod.fst = [w.aN, w.bN] ∧
      f.body = w.body := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have hwf : WorldHasFn world (qualified (funName w.g)) [w.aN, w.bN]
      (qualifyExprF F (blake3MmcsCompressBody w.sA w.sB w.sOut w.aN w.bN)) := by
    have := hfns f hf
    rw [hname, hps, hbody] at this
    exact this
  have hkOut : cOut.key = w.kD ∧ uOut.key = w.kU := by
    let z : StarkWire.U64Bytes := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let cA : CtorInfo := { (default : CtorInfo) with key := w.kD }
    let cU : CtorInfo := { (default : CtorInfo) with key := w.kU }
    have := checkB3MmcsFir_soundC hcOut (cA := cA) (cB := cA) (a0 := cU) (a1 := cU) (a2 := cU)
      (a3 := cU) (b0 := cU) (b1 := cU) (b2 := cU) (b3 := cU) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl ⟨z, z, z, z⟩ ⟨z, z, z, z⟩ (by decide) (by decide) (Nat.le_refl _)
    exact ⟨this.1, this.2.1⟩
  have hchip := blake3Mmcs_chipSpec (F := F) hkOut.1 hkOut.2 fc lib S hne hwf
  have hslots : BigSlotBridge (F := F) P cert plan w.g :=
    CodecBytesBoundSound.BigSlotBridge.ofBaseClean (slotClean_of_check hclean)
      (fun fd hf => by
        obtain ⟨hp, hb⟩ := hfd fd hf
        refine ⟨hb, ?_⟩
        rw [hp]
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp [CleanBaseRep])
      ⟨hretBig, by rw [hret]; simp [CleanBaseRep]⟩
  exact CodecBytesBoundSound.BigBoundSoundRelative.ofChipSpecConst hchip hslots
    (fun vs v ⟨cA, a0, a1, a2, a3, cB, b0, b1, b2, b3, a, b, hkA, hkB, hka0, hka1, hka2, hka3,
        hkb0, hkb1, hkb2, hkb3, ha, hb, hvs, hv⟩ => by
      subst hvs; subst hv
      exact ⟨w.depth + 1, Nat.le_refl _,
        (checkB3MmcsFir_soundC hcOut hkA hkB hka0 hka1 hka2 hka3 hkb0 hkb1 hkb2 hkb3 a b
          ((validDigestBytes_iff a).mp ha) ((validDigestBytes_iff b).mp hb)
          (Nat.le_refl _)).2.2⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩)

/-! ## What the check refuses -/

/-- A binding whose reference functions carry no function of the right name and parameters with
exactly the witness body is refused. -/
theorem checkB3MmcsWit_eq_false_of_body {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fns : List Fn} {w : B3MmcsWit}
    (h : ∀ f ∈ fns, f.name = funName w.g → f.params.map Prod.fst = [w.aN, w.bN] →
      f.body ≠ w.body) :
    checkB3MmcsWit P cert plan fns w = false := by
  cases hc : checkB3MmcsWit P cert plan fns w with
  | false => rfl
  | true =>
    exfalso
    unfold checkB3MmcsWit at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨f, hf, hd⟩ := List.any_eq_true.mp hc.1.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact h f hf hd.1.1 hd.1.2 hd.2

/-- A binding whose parameter representations the BigNat plan changed is refused. -/
theorem checkB3MmcsWit_eq_false_of_paramBig {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fns : List Fn} {w : B3MmcsWit} {fd : Fun} (hfd : P.fun? w.g = some fd)
    (h : paramBigReps cert plan (bigFast P cert) w.g fd ≠
      (funParamReps P cert w.g fd).map BigRep.base) :
    checkB3MmcsWit P cert plan fns w = false := by
  cases hc : checkB3MmcsWit P cert plan fns w with
  | false => rfl
  | true =>
    exfalso
    unfold checkB3MmcsWit at hc
    simp only [Bool.and_eq_true, hfd, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, ⟨-, hb⟩⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    exact h hb

/-- A binding whose result representation the BigNat plan changed is refused. -/
theorem checkB3MmcsWit_eq_false_of_retBig {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fns : List Fn} {w : B3MmcsWit}
    (h : retBigRep cert plan (bigFast P cert) w.g ≠ .base (funRetRep P cert w.g)) :
    checkB3MmcsWit P cert plan fns w = false := by
  cases hc : checkB3MmcsWit P cert plan fns w with
  | false => rfl
  | true =>
    exfalso
    unfold checkB3MmcsWit at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hb⟩, -⟩, -⟩, -⟩, -⟩ := hc
    exact h hb

/-- A `DigestBytesStructSpec` for the concrete check below. -/
private def negSpec (u64Ctor : String) : DigestBytesStructSpec :=
  { enumName := "D", mkCtor := "C", u64Desc := { enumName := "U", mkCtor := u64Ctor }
    u64IsObjs := List.replicate 8 false }

-- The bound body differs from one whose output `U64Bytes` constructor name differs in one word,
-- so such a reference function fails the body conjunct of `checkB3MmcsWit`.
#guard (blake3MmcsCompressBody (negSpec "CU") (negSpec "CU") (negSpec "CU") "a" "b" ==
  blake3MmcsCompressBody (negSpec "CU") (negSpec "CU") (negSpec "CX") "a" "b") = false

/-! ## Witnesses of all kinds at the field-lowering gate -/

/-- A BLAKE3 binding witness: a `blake3.compress` one (either word representation) or a
`blake3.mmcs_compress` one. -/
inductive B3WitM where
  | compress (w : B3Wit)
  | mmcs (w : B3MmcsWit)

/-- The bound function of a witness. -/
def B3WitM.g : B3WitM → FunId
  | .compress w => w.g
  | .mmcs w => w.g

/-- The FIR call depth of a witness. -/
def B3WitM.depth : B3WitM → Nat
  | .compress w => w.depth
  | .mmcs w => w.depth

/-- Whether a witness needs the checked `UInt32::from_field` library function: only the
field-word `blake3.compress` binding calls it. -/
def B3WitM.needsU32FromField : B3WitM → Bool
  | .compress w => !w.isU32
  | .mmcs _ => false

/-- The check of one witness. -/
def checkB3WitM (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (fns : List Fn) :
    B3WitM → Bool
  | .compress w => checkB3Wit P cert plan fns w
  | .mmcs w => checkB3MmcsWit P cert plan fns w

open Driver (F)
open CertifiedEntryGate (entryBigLowering)
open CertifiedEntryFused (FieldLowerChain FieldLowerGateObligations evaluateEntryFieldLowerChecks
  fieldLowerChecks_implies_linked)
open CertifiedPassChain (EntryAbi CertifiedEntryLinked CertifiedBuildOptions)

/-- The chip bindings of a list of witnesses: each bound to its own qualified name. -/
def b3MAllBindings (wits : List B3WitM) : List (FunId × String) :=
  wits.map fun w => (w.g, qualified (funName w.g))

/-- The clock slack covering every witness. -/
def b3MAllSlack (wits : List B3WitM) : Nat :=
  wits.foldr (fun w m => max (w.depth + 1) m) 0

theorem le_b3MAllSlack {wits : List B3WitM} {w : B3WitM} (hw : w ∈ wits) :
    w.depth + 1 ≤ b3MAllSlack wits := by
  induction wits with
  | nil => cases hw
  | cons x xs ih =>
    simp only [b3MAllSlack, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **Binding check** over every kind of BLAKE3 witness, against the reference functions
`fnsRun` with the wrappers `skip` masked: no witness, or the BLAKE3 library of the final source
(with `UInt32::from_field` when a field-word `blake3.compress` witness is present), the reference
functions' names, and every witness against the gate's BigNat plan. -/
def checkB3MAllBindingsOn (l : Driver.TypedLinked) (skip : List String) (fnsRun : List Fn)
    (wits : List B3WitM) : Bool :=
  wits.isEmpty ||
  match entryBigLowering l with
  | .error _ => false
  | .ok (_, plan) =>
    Blake3Spec.checkBlake3World l.prepared.environment.source &&
    (!wits.any B3WitM.needsU32FromField ||
      CertifiedBlake3FieldChip.checkU32FromField l.prepared.environment.source) &&
    InlineFuseDriverBridge.checkLibNoProgCallsExcept skip l.prepared.environment.source &&
    decide (fnsRun.map (·.name)).Nodup &&
    wits.all (checkB3WitM (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan fnsRun)

private def failingChecks (checks : List (String × Bool)) : List String :=
  checks.filterMap fun (name, ok) => if ok then none else some name

private def bindingDiagnostics (l : Driver.TypedLinked) (skip : List String) (fns : List Fn)
    (wits : List B3WitM) : String := Id.run do
  let .ok (_, plan) := entryBigLowering l | return "cannot replay the BigNat plan"
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let s := l.prepared.environment.source
  let world := failingChecks [
    ("Blake3 library", Blake3Spec.checkBlake3World s),
    ("UInt32::from_field", !wits.any B3WitM.needsU32FromField || CertifiedBlake3FieldChip.checkU32FromField s),
    ("library calls", InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s),
    ("unique function names", decide (fns.map (·.name)).Nodup)]
  let failed := wits.filterMap fun w =>
    if checkB3WitM P cert plan fns w then none else Id.run do
      let shapeChecks : List (String × Bool) := match w with
        | .compress (.field x) =>
          let layout := CertifiedBlake3FieldBinding.checkNatStructLayout P cert
          [("cv layout", layout x.dCv x.kD x.iD 8 0), ("block layout", layout x.dM x.kB x.iB 16 0),
           ("result layout", layout x.dOut x.kD x.iD 8 U32.base),
           ("length and flags", decide (x.bLen ≤ U32.base ∧ x.bFl ≤ U32.base)),
           ("clean data slots", checkSlotClean P cert plan [x.dCv, x.dM, x.dOut]),
           ("FIR compression", (FirSym.checkB3CompressFir P x.g x.kD x.kB x.depth x.steps).isSome)]
        | .compress (.u32 x) =>
          let layout := CertifiedBlake3Binding.checkU32StructLayout P cert
          [("cv layout", layout x.dCv x.kD x.iD 8), ("block layout", layout x.dM x.kB x.iB 16),
           ("result layout", layout x.dOut x.kD x.iD 8),
           ("clean data slots", checkSlotClean P cert plan [x.dCv, x.dM, x.dOut]),
           ("FIR compression", (FirSym.checkB3CompressFir P x.g x.kD x.kB x.depth x.steps).isSome)]
        | .mmcs x =>
          [("digest layout", checkDigestBytesLayout P cert x.dD x.dU x.kD x.kU x.iD x.iU),
           ("clean data slots", checkSlotClean P cert plan [x.dD, x.dU]),
           ("FIR MMCS", (checkB3MmcsFir P x.g x.kD x.kU x.depth x.steps).isSome)]
      let reprChecks := [
        ("parameter BigNat representations", (P.fun? w.g).any fun fd =>
          decide (paramBigReps cert plan (bigFast P cert) w.g fd =
            (funParamReps P cert w.g fd).map BigRep.base)),
        ("result BigNat representation", decide (retBigRep cert plan (bigFast P cert) w.g =
          .base (funRetRep P cert w.g)))]
      let names := failingChecks (shapeChecks ++ reprChecks)
      let detail := if names.isEmpty then "witness metadata or body" else String.intercalate ", " names
      return some s!"{funName w.g} ({detail})"
  return String.intercalate ", " (world ++ failed)

/-- A passing `checkB3MAllBindingsOn` makes every binding of the witnesses bound-sound in the
reference world over `fnsRun`. -/
theorem boundSound_of_checkB3MAllBindingsOn {l : Driver.TypedLinked} {skip : List String}
    {fnsRun : List Fn} {wits : List B3WitM} (h : checkB3MAllBindingsOn l skip fnsRun wits = true) :
    ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
      ∀ g chip, (g, chip) ∈ b3MAllBindings wits →
        BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
          (InlineFuseDriverBridge.unfusedWorldExcept skip l.prepared.environment.source.world
            fnsRun) g chip 0 (b3MAllSlack wits) := by
  intro lp plan hlow g chip hmem
  obtain ⟨w, hw, hgw⟩ := List.mem_map.mp hmem
  unfold checkB3MAllBindingsOn at h
  rw [hlow] at h
  have hne : wits.isEmpty = false := by
    cases wits with
    | nil => cases hw
    | cons _ _ => rfl
  simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hb3, hff⟩, hlib⟩, hnd⟩, hall⟩ := h
  simp only [Prod.mk.injEq] at hgw
  obtain ⟨rfl, rfl⟩ := hgw
  have libS := Blake3Spec.blake3LibraryWorld_of_check hb3
  have lib := StreamElimBridge.blake3LibraryWorld_unfusedWorldExcept (fnsRun := fnsRun) hlib
    libS
  have hfns : WorldHasFns (InlineFuseDriverBridge.unfusedWorldExcept skip
      l.prepared.environment.source.world fnsRun) fnsRun :=
    InlineFuseProof.overlayWorld_hasFns _ hnd
  have hw' := List.all_eq_true.mp hall w hw
  cases w with
  | mmcs w =>
    exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3MAllSlack hw)
      (boundSound_of_checkB3MmcsWit Gadgets.goldilocks_fieldCompatible lib.toCompress hfns hw' 0)
  | compress w =>
    cases w with
    | u32 w =>
      exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3MAllSlack hw)
        (CertifiedBlake3Binding.boundSound_of_checkB3CompressWit
          Aiur.Library.U32.Goldilocks.compatible lib hfns hw' 0)
    | field w =>
      have hffc : CertifiedBlake3FieldChip.checkU32FromField
          l.prepared.environment.source = true := by
        rcases hff with hu | hf
        · have hany : wits.any B3WitM.needsU32FromField = true :=
            List.any_eq_true.mpr ⟨_, hw, by simp [B3WitM.needsU32FromField, B3Wit.isU32]⟩
          rw [hu] at hany
          cases hany
        · exact hf
      have hu32ff := CertifiedBlake3FieldChip.u32FromFieldSpec_unfusedWorldExcept
        (fnsRun := fnsRun) hlib (CertifiedBlake3FieldChip.u32FromFieldSpec_of_check libS hffc)
      exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3MAllSlack hw)
        (CertifiedBlake3FieldBinding.boundSound_of_checkB3CompressFieldWit
          Gadgets.goldilocks_fieldCompatible lib hu32ff hfns hw' 0)

/-- The binding check of the unfused field-lowering gate. -/
def checkB3MAllBindings (l : Driver.TypedLinked) (c : FieldLowerChain) (wits : List B3WitM) :
    Bool :=
  checkB3MAllBindingsOn l c.skip c.fnsRun wits

/-- A passing `checkB3MAllBindings` discharges the field-lowering gate's binding obligations. -/
def _root_.IxCC.AiurBackend.CertifiedEntryFused.FieldLowerGateObligations.blake3MAll
    (l : Driver.TypedLinked) (c : FieldLowerChain) (wits : List B3WitM)
    (h : checkB3MAllBindings l c wits = true) :
    FieldLowerGateObligations l c (b3MAllBindings wits) where
  bindSlope := 0
  bindSlack := b3MAllSlack wits
  boundSound := boundSound_of_checkB3MAllBindingsOn h

/-- A passing `checkB3MAllBindingsOn` over the fused chain's reference functions and a passing
`checkFusedU32Aug` discharge the fused gate's obligations. -/
def _root_.IxCC.AiurBackend.CertifiedEntryFused.FusedGateObligationsAug.blake3MAll
    (l : Driver.TypedLinked) (c : CertifiedEntryFused.FusedChainExcept) (wits : List B3WitM)
    (h : checkB3MAllBindingsOn l c.skip c.fnsRun wits = true)
    (hu : CertifiedEntryFused.checkFusedU32Aug l.prepared.environment.source c = true) :
    CertifiedEntryFused.FusedGateObligationsAug l c (b3MAllBindings wits) where
  bindSlope := 0
  bindSlack := b3MAllSlack wits
  boundSound := boundSound_of_checkB3MAllBindingsOn h
  chain := CertifiedEntryFused.fusedObligationsAug_of_checkFusedU32Aug hu

/-- Candidate `blake3.mmcs_compress` witnesses for every reference function whose body is a
lowered `blake3.mmcs_compress` (untrusted search; `checkB3MAllBindings` decides them). -/
def findB3MmcsWits (l : Driver.TypedLinked) (fnsRun : List Fn) (depth steps : Nat) :
    List B3MmcsWit :=
  let P := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let enums := l.lowered.program.enums
  let keyOf (d : Nat) : Option CtorKey :=
    match cert.data? d with
    | some D => match D.ctors with
      | [(k, _)] => some k
      | _ => none
    | none => none
  let wordOf (d : Nat) : Option Nat :=
    match cert.data? d with
    | some D => match D.ctors with
      | [(_, sh :: _)] =>
        match repOf P cert (scanFeatures P) sh with
        | .data dU => some dU
        | _ => none
      | _ => none
    | none => none
  fnsRun.filterMap fun f =>
    match (f.name.drop 1).toNat?, f.params with
    | some g, [(aN, aTy), (bN, bTy)] =>
      if funName g != f.name then none else
      match P.fun? g, CompressionIntrinsics.findDigestBytesStructSpec enums aTy,
          CompressionIntrinsics.findDigestBytesStructSpec enums bTy,
          CompressionIntrinsics.findDigestBytesStructSpec enums f.result with
      | some fd, some sA, some sB, some sOut =>
        if f.body != blake3MmcsCompressBody sA sB sOut aN bN then none else
        match funParamReps P cert g fd with
        | [.data dD, _] =>
          match wordOf dD with
          | some dU =>
            match keyOf dD, keyOf dU with
            | some kD, some kU =>
              match P.ctors.findIdx? (fun e => decide (e.key = kD)),
                  P.ctors.findIdx? (fun e => decide (e.key = kU)) with
              | some iD, some iU =>
                some { g, dD, dU, iD, iU, kD, kU, sA, sB, sOut, aN, bN, depth, steps }
              | _, _ => none
            | _, _ => none
          | none => none
        | _ => none
      | _, _, _, _ => none
    | _, _ => none

/-- Candidate witnesses of every kind. -/
def findB3MAllWits (l : Driver.TypedLinked) (fnsRun : List Fn) (depth steps : Nat) :
    List B3WitM :=
  (findB3AllWits l fnsRun depth steps).map .compress ++
    (findB3MmcsWits l fnsRun depth steps).map .mmcs

/-- The field-lowering entry gate together with every BLAKE3 binding check. -/
def evaluateEntryFieldLowerB3MAllChecks (abi : EntryAbi) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit)
    (fuelEraseMin : Nat) (c : FieldLowerChain) (wits : List B3WitM) :
    Except String Unit := do
  evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c (b3MAllBindings wits)
  unless checkB3MAllBindings l c wits do
    throw s!"field-lower entry gate: blake3 bindings failed their checks: {bindingDiagnostics l c.skip c.fnsRun wits}"

/-- **Soundness of the field-lowering gate with BLAKE3 bindings of every kind**: the front
recheck and a passing `evaluateEntryFieldLowerB3MAllChecks` construct
`CertifiedEntryLinked abi front i`. -/
theorem fieldLowerB3MAllChecks_implies_linked_source {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FieldLowerChain} {wits : List B3WitM}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryFieldLowerB3MAllChecks abi l front i opts srcWit fuelEraseMin c wits =
      .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.P1 = l.fuelErase.program ∧ cl.srcWit = srcWit ∧
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFieldLowerB3MAllChecks at h
  cases hg : evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c
      (b3MAllBindings wits) with
  | error e => rw [hg] at h; cases h
  | ok u =>
    cases u
    rw [hg] at h
    cases hl : checkB3MAllBindings l c wits with
    | false => simp [hl] at h
    | true =>
      exact CertifiedEntryFused.fieldLowerChecks_implies_linked_source hFront
        (FieldLowerGateObligations.blake3MAll l c wits hl) hg

/-- The program and world projections of the certified entry witness. -/
theorem fieldLowerB3MAllChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FieldLowerChain} {wits : List B3WitM}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryFieldLowerB3MAllChecks abi l front i opts srcWit fuelEraseMin c wits =
      .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  obtain ⟨w, _, _, hw⟩ := fieldLowerB3MAllChecks_implies_linked_source hFront h
  exact ⟨w, hw⟩

/-- The fused field-lowering entry gate together with every BLAKE3 binding check. -/
def evaluateEntryFusedB3MAllChecks (abi : EntryAbi) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit)
    (fuelEraseMin : Nat) (c : CertifiedEntryFused.FusedChainExcept) (wits : List B3WitM) :
    Except String Unit := do
  unless CertifiedEntryFused.checkFusedU32Aug l.prepared.environment.source c do
    throw "fused chain witness fails the UInt32 world checks (checkFusedU32Aug)"
  CertifiedEntryFused.evaluateEntryFusedChecksAug abi l front i opts srcWit fuelEraseMin c
    (b3MAllBindings wits)
  unless checkB3MAllBindingsOn l c.skip c.fnsRun wits do
    throw s!"fused entry gate: blake3 bindings failed their checks: {bindingDiagnostics l c.skip c.fnsRun wits}"

/-- **Soundness of the fused gate with BLAKE3 bindings of every kind**: the front recheck and a
passing `evaluateEntryFusedB3MAllChecks` construct `CertifiedEntryLinked abi front i`. -/
theorem fusedB3MAllChecks_implies_linked_source {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : CertifiedEntryFused.FusedChainExcept} {wits : List B3WitM}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryFusedB3MAllChecks abi l front i opts srcWit fuelEraseMin c wits = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.P1 = l.fuelErase.program ∧ cl.srcWit = srcWit ∧
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFusedB3MAllChecks at h
  cases hu : CertifiedEntryFused.checkFusedU32Aug l.prepared.environment.source c with
  | false => simp [hu] at h
  | true =>
    simp only [hu, Bool.not_true] at h
    cases hg : CertifiedEntryFused.evaluateEntryFusedChecksAug abi l front i opts srcWit
        fuelEraseMin c (b3MAllBindings wits) with
    | error e => rw [hg] at h; cases h
    | ok u =>
      cases u
      rw [hg] at h
      cases hl : checkB3MAllBindingsOn l c.skip c.fnsRun wits with
      | false => simp [hl] at h
      | true =>
        exact CertifiedEntryFused.fusedChecksAug_implies_linked_source hFront
          (CertifiedEntryFused.FusedGateObligationsAug.blake3MAll l c wits hl hu) hg

/-- The program and world projections of the certified entry witness. -/
theorem fusedB3MAllChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : CertifiedEntryFused.FusedChainExcept} {wits : List B3WitM}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryFusedB3MAllChecks abi l front i opts srcWit fuelEraseMin c wits = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  obtain ⟨w, _, _, hw⟩ := fusedB3MAllChecks_implies_linked_source hFront h
  exact ⟨w, hw⟩

end IxCC.AiurBackend.CertifiedBlake3MmcsBinding

/--
info: 'IxCC.AiurBackend.CertifiedBlake3MmcsBinding.boundSound_of_checkB3MmcsWit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsBinding.boundSound_of_checkB3MmcsWit

/--
info: 'IxCC.AiurBackend.CertifiedBlake3MmcsBinding.fieldLowerB3MAllChecks_implies_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsBinding.fieldLowerB3MAllChecks_implies_linked

/--
info: 'IxCC.AiurBackend.CertifiedBlake3MmcsBinding.fusedB3MAllChecks_implies_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.AiurBackend.CertifiedBlake3MmcsBinding.fusedB3MAllChecks_implies_linked
