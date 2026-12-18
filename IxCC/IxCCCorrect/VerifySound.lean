import IxCC.VerifySound
import IxCC.Shape.Src.Hook
import IxCCGrounding.RootCheckExt
import IxCCCorrect.ComposeExit
import IxCCCorrect.Compile

/-! # Pure soundness verifier over `EnvReading` and `verifySound_sound` (`IxCCCorrect.VerifySound`)

Composes the production verifier core (`IxCC.VerifySound.verifySoundCore`) with
an `EnvReading`-parametric, `String`-free, `HashSet`-free grounding and shape
decision (`groundShapePred`), proving the headline soundness theorem
`verifySound_sound` across both zero-RC/immortal (`Recheck.run`) and algebraic
plain-RC (`Recheck.RcReplay.runRawFull`) certificates:

```lean
verifySound_sound :
  verifySound claim r core cfg P cert sc κ Sl Inst = some m →
  ReadsClaim claim envBytes r →
  HasModel r.kenv →
  Admits claim envBytes r ∧
  Tier1 claim envBytes core ∧
  LayoutIs claim core ∧
  ∃ rep, replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m
```

Key design properties:
1. **Parametric in `r : EnvReading`**: neither `verifySound` nor `GroundOkR` nor
   `verifySound_tier1Core` requires `acc : Src.KernelFront.Accepted`, allowing
   direct composition with any verified environment reader as well as IxCK
   acceptance.
2. **Exact `LayoutIs` binding**: `layoutIs_of_build` proves from `Exe.build`
   (`X86.Exe.writeCheckedK`) that `claim.layout.check = true` and the ELF64
   zero-filled `PT_LOAD` segments equal `claim.layout.segments`.
3. **Full `Tier1` on `core`**: via `execImage_checked`, `FileTrace core` equals
   `Trace core`, delivering both clauses of `Tier1` (stdout prefix and full
   rendering on `exit 0`) for both `Nat` and enumeration results on both
   zero-RC/immortal and plain-RC paths.
4. **Composable with trailered-ELF transfer**: `verifySound_tier1Core` and
   `tier1Clauses_of_outcomeR` export the reading-parametric, image-independent
   guarantees directly. -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang Result)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Grounding
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain

universe u

/-! ## `LayoutIs` from a checked standalone executable -/

private theorem readParse_size_pos {bytes : ByteArray} {view : Read.View}
    (h : Read.parse bytes = some view) : 0 < bytes.size := by
  unfold Read.parse at h
  cases hh : X86.ELFRead.header bytes with
  | none => simp [hh] at h
  | some hdr =>
    unfold X86.ELFRead.header X86.ELFRead.slice at hh
    split at hh
    · omega
    · simp at hh

private theorem plan_layout_check {inp : X86.Exe.Input} {parts : ObjectParts} {pl : Plan}
    (h : X86.Exe.plan inp parts = .ok pl) : inp.layout.check = true := by
  unfold X86.Exe.plan at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  by_cases ha : inp.arity ≤ 5
  · simp only [ha, ↓reduceIte] at h
    cases hr : inp.result with
    | nat =>
      simp only [hr] at h
      by_cases hl : inp.layout.check = true
      · exact hl
      · simp only [hl] at h; cases h
    | enum n =>
      simp only [hr] at h
      split at h
      · cases h
      · by_cases hl : inp.layout.check = true
        · exact hl
        · simp only [hl] at h; cases h
  · simp only [ha, ↓reduceIte] at h; cases h

/-- **Any certified plain executable satisfies `LayoutIs`** for any claim whose
layout equals `inp.layout`. -/
theorem layoutIs_of_certified {claim : Claim} {inp : X86.Exe.Input}
    (ce : X86.Exe.Certified inp) (hlay : inp.layout = claim.layout) :
    LayoutIs claim ce.bytes := by
  obtain ⟨parts, -, hplan, hf⟩ := ce.valid
  have hchk := plan_layout_check hplan
  obtain ⟨view, hparse, -, hprogs⟩ := hf.header
  have hpos : 0 < ce.plan.placement.fileSize := by
    rw [← hf.size]
    exact readParse_size_pos hparse
  refine ⟨hlay ▸ hchk, view, hparse, ?_⟩
  rw [hprogs, hlay]
  exact X86.Exe.programHeadersFor_zeroFilled_filter hpos

/-- **`Exe.build a claim.layout` establishes `LayoutIs claim ce.bytes`.** -/
theorem layoutIs_of_build {claim : Claim} {a : Recheck.Artifact}
    {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a claim.layout = .ok ⟨inp, ce⟩) :
    LayoutIs claim ce.bytes := by
  obtain ⟨r, -, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  exact layoutIs_of_certified ce (by rw [hinp])

/-! ## `EnvReading`-parametric grounding decision (structural `KTab`, zero `String`, zero `HashSet`) -/

/-- Resolve `CId → KKey` from a structural `Src.NatMap KKey`. -/
def keyFnOfMap (κ : Src.NatMap KKey) : CId → KKey :=
  fun c => (κ.get? c).getD Ix.Kernel.natName

/-- Structural `KTab`-indexed level-parameter lookup (O(log N) via `NatMap`). -/
def lpsMapK (tab : KTab) (κ : CId → KKey) : CId → List Nat := fun c =>
  match tab.get? (κ c) with
  | some ci => ci.toConstantVal.levelParams
  | none => []

private theorem ktab_get_of (env : KEnv) (k : KKey) :
    (KTab.of env).get? k = env.find? k :=
  KTab.get_of env k

theorem lpsMapK_eq (env : KEnv) (κ : CId → KKey) :
    lpsMapK (KTab.of env) κ = lpsMap env κ := by
  funext c
  simp only [lpsMapK, lpsMap, ktab_get_of]
  rfl

/-- Structural `KTab`-indexed stored-term list for budget checking. -/
def storedTermsK (p : Program) (tab : KTab) (κ : CId → KKey) (c : CId) : List KExpr :=
  let own := match tab.get? (κ c) with
    | some (.defnInfo cv v _) => [cv.type, v]
    | some (.thmInfo cv v) => [cv.type, v]
    | some (.recInfo cv _ _ rules) => cv.type :: rules.map (·.rhs)
    | some ci => [ci.toConstantVal.type]
    | none => []
  let thm := match p.table.resolveOf c with
    | some (.eqn thm _) | some (.csimp _ _ thm) | some (.word _ _ thm) =>
      match tab.get? (κ thm) with
      | some ci => [ci.toConstantVal.type]
      | none => []
    | _ => []
  own ++ thm

theorem storedTermsK_eq (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) :
    storedTermsK p (KTab.of env) κ c = storedTerms p env κ c := by
  unfold storedTermsK storedTerms
  simp only [ktab_get_of]
  rfl

/-- Structural `KTab`-indexed closure term budget check. -/
def budgetBK (p : Program) (tab : KTab) (κ : CId → KKey) (Sl : List CId) : Bool :=
  kWithin kBudget (Sl.flatMap (storedTermsK p tab κ))

theorem budgetBK_eq (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) :
    budgetBK p (KTab.of env) κ Sl = budgetB p env κ Sl := by
  unfold budgetBK budgetB
  have hs : storedTermsK p (KTab.of env) κ = storedTerms p env κ :=
    funext (storedTermsK_eq p env κ)
  rw [hs]

/-- Build a `Src.NatMap KKey` from an association list (convenience helper for
witnesses encoded as `List (CId × KKey)`). -/
def keyMapOfList (entries : List (CId × KKey)) : Src.NatMap KKey :=
  entries.foldl (fun m (c, k) => m.insert c k) .leaf

/-- **Pure `Bool` grounding + root-shape + ABI check** parameterized by an
arbitrary `r : EnvReading` (NOT requiring `acc : Accepted`), using structural
`KTab` over `NatMap` with zero `String` and zero `HashSet`. -/
def groundShapePred (claim : Claim) (r : EnvReading) (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (src : Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view : View) : Bool :=
  match src.roots.head? with
  | none => false
  | some (addr, root) =>
    match resTy src root with
    | none => false
    | some res =>
      let κFn := keyFnOfMap κ
      let tab := KTab.of r.kenv
      let lpsOf := lpsMapK tab κFn
      let env' := selEnv src r.kenv κFn Sl
      let I := Lam.Erase.Input.ofProgram src checked
      budgetBK src tab κFn Sl &&
      groundOkB src ann I view r.keyAt claim.target addr root res κFn lpsOf Sl env' Inst &&
      shapeRootB src sc root (arityOf src root) res &&
      decide (abiOf src I view root res = claim.abi)

/-- **Pure, kernel-reducible soundness verifier (`verifySound`)**:
performs replay, executable rebuild (`writeCheckedK`) binding `claim.layout`,
core byte match, shape check, `EnvReading`-parametric grounding + ABI check
each ONCE, and returns deterministic `Option QualityMetrics`. -/
def verifySound
    (claim : Claim)
    (r : EnvReading)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySoundCore claim.layout core cfg P cert sc
    (groundShapePred claim r sc κ Sl Inst)

/-- Variant of `verifySound` taking the constant-key map as `List (CId × KKey)`. -/
def verifySoundList
    (claim : Claim)
    (r : EnvReading)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : List (CId × KKey)) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySound claim r core cfg P cert sc (keyMapOfList κ) Sl Inst

/-! ## `EnvReading`-parametric grounding soundness (`GroundOkR`) -/

/-- **`GroundOk` generalized from `acc : Accepted` to any `r : EnvReading`.**
Requires only `r.kenv` and `r.keyAt`, making it directly usable with both
IxCK acceptance (`EnvReading.ofAccepted acc`) and IxVM `checkEnv` readings. -/
def GroundOkR (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (target : Ixon.Address) (abi : Abi) : Prop :=
  ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
      (Inst : List (CId × Levels)) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    abi.params = List.replicate (arityOf src root) ArgTy.nat ∧
    Grounded src r.kenv κ lpsOf ann Sl Inst root
      (List.replicate (arityOf src root) FoTy.nat) res ∧
    ResultOk src I view r.keyAt κ res abi.result

/-- Compatibility: existing `GroundOk acc` is literally `GroundOkR acc`. -/
theorem GroundOkR.of_groundOk {acc : Src.KernelFront.Accepted} {src : Program}
    {I : Lam.Erase.Input} {view : View} {target : Ixon.Address} {abi : Abi}
    (h : GroundOk acc src I view target abi) :
    GroundOkR acc src I view target abi := h

theorem GroundOkR.target_key {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {target : Ixon.Address} {abi : Abi}
    (h : GroundOkR r src I view target abi) :
    r.keyAt target ≠ none := by
  obtain ⟨κ, -, -, -, -, root, -, -, -, hk, -⟩ := h
  rw [hk]
  exact Option.some_ne_none _

theorem GroundOkR.result_not_word {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View} {target : Ixon.Address} {abi : Abi}
    (h : GroundOkR r src I view target abi) (bits : Nat) (a : Ixon.Address) :
    abi.result ≠ ResTy.word bits a := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem GroundOkR.result_not_data {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View} {target : Ixon.Address} {abi : Abi}
    (h : GroundOkR r src I view target abi) (ty : DataTy) :
    abi.result ≠ ResTy.data ty := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw; cases hw

/-- **Soundness of `groundShapePred`**: acceptance over any `r : EnvReading`
establishes `GroundOkR` and the root shape condition `shapeRootB`. -/
theorem groundShapePred_sound {claim : Claim} {r : EnvReading} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {src : Program} {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    (h : groundShapePred claim r sc κ Sl Inst src checked ann view = true) :
    GroundOkR r src (Lam.Erase.Input.ofProgram src checked) view claim.target claim.abi ∧
    ∃ (root : CId) (res : FoTy),
      src.roots.head? = some (claim.target, root) ∧
      resTy src root = some res ∧
      shapeRootB src sc root (arityOf src root) res = true := by
  unfold groundShapePred at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, hok⟩, hshape⟩, habi⟩ := h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := groundOkB_sound hok
      subst h7
      refine ⟨?_, root, res, rfl, hres, hshape⟩
      rw [← habi]
      exact ⟨keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), ann, Sl, Inst, root, res,
        hr, hres, h8, rfl, ⟨h2, h3, h4, h5, h6, rootFacts_of_check h1⟩, resultOk_sound h9⟩

/-! ## `EnvReading`-parametric Tier-1 outcome lemmas (zero-RC and plain-RC) -/

/-- `agrees_of_srcPlainEval` generalized to any `r : EnvReading`. -/
theorem agrees_of_srcPlainEvalR {claim : Claim} {r : EnvReading} {src : Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkR r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target claim.abi)
    (hnat : ViewNat (view 0)) {ns : List Nat} (hlen : ns.length = claim.abi.arity)
    (hcanon : ReturnsCanon src ns) {o : Obs}
    (h : IxCC.Exe.Plain.srcPlainEval src checked view ns (some o)) :
    ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim r ns answer := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, hres, hkey, hparams, hG, hRes⟩ := hok
  obtain ⟨k, val, hrun, hview⟩ := h
  obtain ⟨v, hsrc, rfl⟩ := srcRun_ok hroot hrun
  have hview' : view 0 (obsOf (Lam.Erase.Input.ofProgram src checked) v) = some (some o) := hview
  obtain ⟨res', hres', hcan⟩ := hcanon _ root k v hroot hsrc
  rw [hres] at hres'
  cases hres'
  have harity : arityOf src root = ns.length := by
    rw [hlen]
    simp [Abi.arity, hparams]
  rw [harity] at hG
  have hargT : argTerms claim.abi.params ns = ns.map fun n => (litE n : KExpr) := by
    rw [hparams, harity, argTerms_replicate]
  have hcan0 := hcan
  cases res with
  | nat =>
    obtain ⟨n, rfl⟩ := hcan
    have ho : o = .nat n := hnat n o (by rw [obsOf_lit] at hview'; exact hview')
    have hr : claim.abi.result = ResTy.nat := hRes
    refine ⟨.nat n, by rw [ho]; rfl, ?_⟩
    unfold Agrees
    refine ⟨κ root, litE n, hkey, by simp only [answerTerm, hr], ?_⟩
    rw [hargT]
    intro V _ M φ ρ
    exact hG.same M hsrc hcan0 φ ρ
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, ty, rfl, hdc⟩ := hcan
    obtain ⟨addrs, hr, -, hall⟩ := hRes
    obtain ⟨hl, t, hvt, haddr, hk⟩ := hall c s lv i ty hdc
    have ho : o = .ctor t [] := by
      rw [obsOf_con hl, hvt] at hview'
      cases hview'
      rfl
    refine ⟨.node t [], by rw [ho]; rfl, ?_⟩
    unfold Agrees
    refine ⟨κ root, .const (κ c) [], hkey,
      by simp only [answerTerm, hr, haddr, Option.bind_some, hk, Option.map_some], ?_⟩
    rw [hargT]
    intro V _ M φ ρ
    exact hG.same M hsrc hcan0 φ ρ

private theorem answer_lt_of_agreesR {claim : Claim} {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r src I view claim.target claim.abi) {xs : List Nat} {t : Nat}
    {fs : List Answer} (hag : Agrees.{u} claim r xs (.node t fs)) {cs : List Ixon.Address}
    (hr : claim.abi.result = ResTy.enum cs) : t < 2 ^ 63 := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, -, -, -, -, -, hRes⟩ := hok
  cases res with
  | nat =>
    have h1 : claim.abi.result = ResTy.nat := hRes
    rw [hr] at h1; cases h1
  | enum D =>
    obtain ⟨addrs, hr', hlt, -⟩ := hRes
    rw [hr] at hr'
    have hcs : addrs = cs := by cases hr'; rfl
    rw [hcs] at hlt
    obtain ⟨target, out, -, hterm, -⟩ := hag
    cases fs with
    | cons f fs => simp [answerTerm, hr] at hterm
    | nil =>
      simp only [answerTerm, hr] at hterm
      cases hget : cs[t]? with
      | none => rw [hget] at hterm; cases hterm
      | some a =>
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hget
        omega

private theorem render_eq_of_obsR {claim : Claim} {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r src I view claim.target claim.abi) {xs : List Nat} {answer : Answer}
    (hag : Agrees.{u} claim r xs answer) {result : ResultKind} {v : Nat}
    (hmatch : PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v))
    (hobs : IxCC.Exe.Plain.resultObs result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v ∧ (renderPlain result v).length < 2 ^ 63 := by
  have hag0 := hag
  obtain ⟨target, out, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        have hv : v < 2 ^ 63 := (show _ ∧ v < 2 ^ 63 from hmatch).2
        have hl := (natDecimal_length_le v hv).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr], by simp [renderPlain]; omega⟩
      | enum k => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      have hlt := answer_lt_of_agreesR hok hag0 hr
      cases result with
      | nat => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
      | enum k =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        have hl := (natDecimal_length_le v hlt).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr, renderPlain], by simp [renderPlain]; omega⟩

/-- The body of `Tier1` over any `r : EnvReading` and file `exe` (using `FileTrace exe`). -/
def Tier1OnFile.{w} (claim : Claim) (r : EnvReading) (exe : ByteArray) : Prop :=
  ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ → ∀ σ, FileTrace exe s₀ σ →
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{w} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{w} claim r xs answer)

/-- Image-independent lift from escape-free `PlainExeOutcome` to both clauses of
`Tier1` over any `r : EnvReading` (directly composable with trailered-ELF transfer). -/
theorem tier1Clauses_of_outcomeR {claim : Claim} {r : EnvReading} {src : Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkR r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target claim.abi)
    (hnat : ViewNat (view 0)) {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Plain.PlainExeOutcome (IxCC.Exe.Plain.srcPlainEval src checked view)
      (fun _ => False) arity result D args σ) :
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{u} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{u} claim r xs answer) := by
  constructor
  · rcases stdout_of_outcome h with h0 | ⟨ns, v, ρ, hlen, hparse, hmatch, hsrc, rfl, hprint⟩
    · exact Or.inl h0
    · have hns : ns.length = arity := (parseArgsList_ok_length hparse).trans hlen
      obtain ⟨answer, hobs, hag⟩ :=
        agrees_of_srcPlainEvalR.{u} hok hnat (hns.trans harity.symm) (hcanon ns hns) hsrc
      refine Or.inr ⟨ns, answer, abi_parse_of_parseArgsList (hlen.trans harity.symm) hparse, ?_, hag⟩
      have hout : stdout (started D ++ ρ) = stdout ρ := (written_append 1 (started D) ρ).trans rfl
      rw [hout]
      obtain ⟨hre, hl⟩ := render_eq_of_obsR hok hag hmatch hobs
      rw [hre]
      exact stdout_printsResult hprint hl
  · intro hexit
    obtain ⟨ns, v, full, hlen, hparse, hmatch, hsrc, rfl, hw⟩ := exit_of_outcome h hexit
    have hns : ns.length = arity := (parseArgsList_ok_length hparse).trans hlen
    obtain ⟨answer, hobs, hag⟩ :=
      agrees_of_srcPlainEvalR.{u} hok hnat (hns.trans harity.symm) (hcanon ns hns) hsrc
    refine ⟨ns, answer, abi_parse_of_parseArgsList (hlen.trans harity.symm) hparse, ?_, hag⟩
    have hout : stdout (started D ++ full) = stdout full := (written_append 1 (started D) full).trans rfl
    rw [hout]
    obtain ⟨hre, hl⟩ := render_eq_of_obsR hok hag hmatch hobs
    rw [hre]
    exact writeSeq_written_full hw hl

/-! ## Arity and `NeverWrong` on both zero-RC and plain-RC paths -/

private theorem recheck_arityR {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r a.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  obtain ⟨f, -, hsrc, -, -, -, -, -, -, -, hroots⟩ := Recheck.run_runLir h
  rw [hroots, List.head?_eq_getElem?] at hahead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hahead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [hsrc, List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

private theorem rc_toRecheck_fields {rc : Recheck.RcReplay.Artifact} {c : Recheck.RcReplay.Cert}
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a') :
    a'.src = rc.front.src ∧ a'.roots = rc.roots := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.selectFor rc.isa rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      exact ⟨rfl, rfl⟩

theorem rc_recheck_arityR {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r rc.front.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨hsrc', hroots'⟩ := rc_toRecheck_fields hto
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  rw [hroots'] at hahead
  rw [hsrc'] at hnat
  have hhead : rc.roots.head? = some rt := hahead
  rw [Recheck.RcReplay.runUnified_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : rc.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

/-- The executable's arity on the immortal / zero-RC `--opt` path (IxMP lane R, E6). -/
private theorem opt_recheck_arityR {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r a.front.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat0, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  have hnat : CompileClaim.rootParamsAllNat a.front.src rt = true := hnat0
  have hhead : a.roots.head? = some rt := hahead
  rw [Recheck.OptReplay.runOpt_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

/-- The executable's arity on the plain-RC `--opt` path (IxMP lane R, E6). -/
private theorem rcOpt_recheck_arityR {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r a.front.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat0, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  have hnat : CompileClaim.rootParamsAllNat a.front.src rt = true := hnat0
  have hhead : a.roots.head? = some rt := hahead
  rw [Recheck.OptReplay.runOptRc_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

private theorem neverWrong_of_groundShapeR {r : EnvReading} {a : Recheck.Artifact}
    {target : Ixon.Address} {abi : Abi}
    (hok : GroundOkR r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0) target abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOk a.src sc = true) {root : CId} {res : FoTy}
    (hroot : a.src.roots.head? = some (target, root)) (hres : resTy a.src root = some res)
    {ns : List Nat} (hs : shapeRootB a.src sc root ns.length res = true) :
    NeverWrong a.front.source (0, ns) := by
  have hroot0 : a.front.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]
    exact hroot
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    have h2 : Recheck.resultTy a.front.src root = some .nat := hs.2
    have hty : a.front.tys 0 = some ({}, .nat) := by
      simp [Recheck.Front.tys, hroot0, Recheck.rootTy, h2]
    exact Shape2.neverWrong_of_cert_nat (f := a.front) hc hroot0 ns hs.1 (.inr hty)
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hinst, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    have hsig := Shape2.sigOk_of_cert hc
    obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', hres', -, -, -, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs, -, -, hall⟩ := hRes
    refine Shape2.neverWrong_of_cert_enum (f := a.front) hc hroot0 ns hinst hcs ?_
    intro c' hc'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc'
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs hcs i c' hi
    obtain ⟨hl, t, hv, -, -⟩ := hall c' s lv i ty hd
    refine ⟨hl, ?_⟩
    show a.front.view 0 (obsOf (Lam.Erase.Input.ofProgram a.src a.checked) (.con c' [] [] [])) ≠ none
    rw [hv]
    exact Option.some_ne_none _

theorem rc_neverWrong_of_groundShapeR {r : EnvReading} {rc : Recheck.RcReplay.Artifact}
    {target : Ixon.Address} {abi : Abi}
    (hok : GroundOkR r rc.front.src (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (rc.front.view 0) target abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOk rc.front.src sc = true) {root : CId} {res : FoTy}
    (hroot : rc.front.src.roots.head? = some (target, root))
    (hres : resTy rc.front.src root = some res)
    {ns : List Nat} (hs : shapeRootB rc.front.src sc root ns.length res = true) :
    NeverWrong rc.front.source (0, ns) := by
  have hroot0 : rc.front.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]
    exact hroot
  have hsig := SrcShape.sigOk_of_cert hc
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hty := SrcShape.rc_tys_nat_of_resultTy (f := rc.front) hroot0 hs.2
    exact SrcShape.neverWrong_of_shape_view (sig := sc.sig) (view := rc.front.view)
      hsig hroot0 ns hs.1 (SrcShape.rc_view_nat_ok hty)
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hinst, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', hres', -, -, -, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs, -, -, hall⟩ := hRes
    refine SrcShape.neverWrong_of_shape_view (sig := sc.sig) (view := rc.front.view)
      hsig hroot0 ns hinst ?_
    intro v hv
    obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
    have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
    subst hcsEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
    obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i ty hd
    show rc.front.view 0 (obsOf (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (.con c' ls [] [])) ≠ none
    rw [obsOf_con hl, hvt]
    exact Option.some_ne_none _

/-! ## Headline soundness theorems (`verifySound_tier1Core` & `verifySound_sound`) -/

/-- **Environment-reading predicate matching `Admits`**: `envBytes` decodes to
an environment with `claim.env` and `claim.roleTable`, and `readEnv` at
`claim.kernelLimits` produces `r`. -/
def ReadsClaim (claim : Claim) (envBytes : ByteArray) (r : EnvReading) : Prop :=
  ∃ env, Recheck.decodeEnvAt envBytes claim.kernelLimits = .ok env ∧
    env.root = claim.env ∧
    env.bindingAddress = some claim.roleTable ∧
    readEnv env claim.kernelLimits = .ok r

/-- **Reading-parametric soundness of `verifySound`** (zero `readEnv` or `Accepted`
assumption, directly composable with independent environment reading and
trailered-ELF transfer):
any accepted `verifySound` call pins `r.keyAt claim.target ≠ none`,
`LayoutIs claim core`, both clauses of `Tier1` on `core` (`Tier1OnFile`), and
exact static quality metrics `MetricsMatch`. -/
theorem verifySound_tier1Core {claim : Claim} {r : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySound claim r core cfg P cert sc κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    LayoutIs claim core ∧
    Tier1OnFile.{u} claim r core ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  obtain ⟨rep, inp', ce, hrep, hb, hbytes, hcertOk, hground, -, hmetrics⟩ := verifySoundCore_ok h
  obtain ⟨hok, root, res, hroot, hres, hshapeRoot⟩ := groundShapePred_sound hground
  have hlay : LayoutIs claim core := by
    rw [← hbytes]
    exact layoutIs_of_build hb
  have hexec : execImage ce.bytes = ce.bytes :=
    execImage_checked (IxCC.X86.Exe.Plain.Certified.checked ce)
  have htier : Tier1OnFile.{u} claim r core := by
    rw [← hbytes]
    cases cert with
    | zero c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_zero hrep
      have harity := recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := plain_exe_sound_of_neverWrong hrun hb hp hargs
        (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
        hcanon hout
    | plainRc c =>
      obtain ⟨full, hrunRaw, rfl⟩ := replayOne_plainRc hrep
      obtain ⟨hrun, hto⟩ := Recheck.RcReplay.runRawFull_to_run hrunRaw
      have harity := rc_recheck_arityR hrun hto hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB full.artifact.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf full.artifact.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity →
          NeverWrong full.artifact.front.source (0, ns) :=
        fun ns hns => rc_neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity →
          ReturnsCanon full.artifact.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := rc_plain_exe_sound_of_neverWrong hrun hto hb hp hargs
        (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ
      exact tier1Clauses_of_outcomeR (view := full.artifact.front.view) hok
        (viewNat_treeViewOf _ _ 0) harity hcanon hout
    | opt c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_opt hrep
      have harity := opt_recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => neverWrong_of_groundShapeR (a := a.toRecheckArtifact) hok hcertOk hroot hres
          (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw)
        (IxCC.Exe.Plain.Opt.plain_exe_sound hrun hb hargs
          (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ)
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
        hcanon hout
    | rcOpt c =>
      obtain ⟨a, -, hrun, rfl⟩ := replayOne_rcOpt hrep
      have harity := rcOpt_recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => rc_neverWrong_of_groundShapeR
          (rc := { front := a.front, backend := a.backend, roots := a.roots }) hok hcertOk hroot hres
          (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := plainExeOutcome_mono
        (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw)
        (IxCC.Exe.Plain.RcOpt.plain_exe_sound hrun hb hargs
          (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ)
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_treeViewOf _ _ 0) harity
        hcanon hout
  exact ⟨hok.target_key, hlay, htier, rep, hrep, hmetrics⟩

/-- **Headline soundness theorem (`verifySound_sound`)**:
if pure `verifySound` accepts `(claim, r, core, cfg, P, cert, sc, κ, Sl, Inst)`
with quality metrics `m`, and `r` is the reading of `envBytes` for `claim`
whose kernel environment has a model (`HasModel r.kenv`), then:
1. `Admits claim envBytes r` (discharging `r.keyAt claim.target ≠ none`);
2. `Tier1 claim envBytes core` (both stdout-prefix and exit-0 full-output clauses);
3. `LayoutIs claim core`;
4. `MetricsMatch rep.artifact core m` for the single replayed artifact `rep`. -/
theorem verifySound_sound {claim : Claim} {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySound claim r core cfg P cert sc κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes core ∧
    LayoutIs claim core ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  obtain ⟨hkey, hlay, htier, rep, hrep, hmetrics⟩ := verifySound_tier1Core.{u} h
  obtain ⟨env, hdec, hroot, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hroot, hrole, hre, hmodel, hkey⟩
  exact ⟨hadmits, ⟨r, hadmits, htier⟩, hlay, rep, hrep, hmetrics⟩

/-- Convenience corollary for `verifySoundList`. -/
theorem verifySoundList_sound {claim : Claim} {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : List (CId × KKey)} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundList claim r core cfg P cert sc κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes core ∧
    LayoutIs claim core ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m :=
  verifySound_sound h hread hmodel

/-! ## Exact axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.layoutIs_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.layoutIs_of_certified

/-- info: 'IxCC.Correct.layoutIs_of_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.layoutIs_of_build

/-- info: 'IxCC.Correct.lpsMapK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.lpsMapK_eq

/-- info: 'IxCC.Correct.storedTermsK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.storedTermsK_eq

/-- info: 'IxCC.Correct.budgetBK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.budgetBK_eq

/-- info: 'IxCC.Correct.groundShapePred_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapePred_sound

/-- info: 'IxCC.Correct.agrees_of_srcPlainEvalR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_of_srcPlainEvalR

/-- info: 'IxCC.Correct.tier1Clauses_of_outcomeR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Clauses_of_outcomeR

/-- info: 'IxCC.Correct.verifySound_tier1Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySound_tier1Core

/-- info: 'IxCC.Correct.verifySound_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySound_sound

/-- info: 'IxCC.Correct.verifySoundList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundList_sound

/-! ## Extended First-Order Root ABI (`RootCheckExt.FoTyExt`: `nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`)

Upgrades `verifySound` and `GroundOkR` from `RootCheck.FoTy` (`Nat`/`Enum`) to
`RootCheckExt.FoTyExt` across all 7 extended first-order ABI shapes:
- `verifySoundExt` / `verifySoundExt_sound`: checks `RootCheckExt.rootCheckExt`
  (strictly stronger than `RootCheck.rootCheck`, discharging `NatTypeStored` /
  `EnumTypeStored` / `ExtTypeStored`) and proves `Admits`, `Tier1`, `LayoutIs`,
  `GroundOkExtR`, and `MetricsMatch`.
- `verifySoundObjExt` / `verifySoundObjExt_sound`: object-level soundness
  verifier via `IxCC.verifySoundObjExtCore` + `fragmentRawExt` + `rootCheckExt`
  covering all 7 `FoTyExt` shapes (`nat`, `enum`, `word`, `option`, `pair`,
  `list`, `byteArray`) with proved `foTyExt_denotes` / `foValExt_denotes` /
  `foArgsExt_denotes` model semantics. -/

/-- Project production-layer `IxCC.ExtRootTy` into `IxCC.Grounding.FoTyExt`. -/
def extRootTyToFoTyExt : IxCC.ExtRootTy → FoTyExt
  | .nat => .nat
  | .enum D _ => .enum D
  | .word w => .word w
  | .option t => .option (extRootTyToFoTyExt t)
  | .pair a b => .pair (extRootTyToFoTyExt a) (extRootTyToFoTyExt b)
  | .list t => .list (extRootTyToFoTyExt t)
  | .byteArray => .byteArray

/-- Project `IxCC.Grounding.ExtSchema` to production-layer `IxCC.ExtRootSchema`. -/
def extSchemaToRootSchema (sch : ExtSchema) : IxCC.ExtRootSchema where
  wordInd w := some (sch.word w).ind
  optionInd := some sch.opt.ind
  pairInd := some sch.pair.ind
  listInd := some sch.list.ind
  byteArrayInd := some sch.byteArray.ind

/-- Conservative projection from `RootCheckExt.RootFactsExt` back to
`RootCheck.RootFacts` on `{Nat, Enum}` shapes (`FoTy.toExt`). -/
theorem rootFacts_of_rootFactsExt {p : Program} {env : KEnv} {sch : ExtSchema} {κ : CId → KKey}
    {ann : Src.Relevance.Ann} {S : CId → Prop} {root : CId}
    {args : List FoTy} {res : FoTy}
    (h : RootFactsExt p env sch κ ann S root (args.map FoTy.toExt) res.toExt) :
    RootFacts p env κ ann S root args res := by
  refine ⟨h.mem, h.ok, ?_, ?_⟩
  · obtain ⟨ci, hf, hlp, hty⟩ := h.stored
    refine ⟨ci, hf, hlp, ?_⟩
    rw [hty, foTyExt_kexpr_of_foTy, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp [Function.comp, foTyExt_kexpr_of_foTy]
  · intro D hD
    rcases hD with hin | rfl
    · exact (h.argTypes (.enum D) (List.mem_map.mpr ⟨.enum D, hin, rfl⟩)).1
    · exact h.resType.1

/-- **`EnvReading`-parametric extended grounding predicate (`GroundOkExtR`)**
generalizing `GroundOkR` to arbitrary `RootCheckExt.FoTyExt` argument and
result types (`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`). -/
def GroundOkExtR (r : EnvReading) (src : Program) (sch : ExtSchema)
    (target : Ixon.Address) (args : List FoTyExt) (res : FoTyExt) : Prop :=
  ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
      (Inst : List (CId × Levels)) (root : CId),
    src.roots.head? = some (target, root) ∧
    r.keyAt target = some (κ root) ∧
    groundCheckWPL src (selEnv src r.kenv κ Sl) κ lpsOf ann Sl = true ∧
    noCanonAB src (selEnv src r.kenv κ Sl) κ Sl = true ∧
    litDefsB (selEnv src r.kenv κ Sl) = true ∧
    instCheckB src (selEnv src r.kenv κ Sl) κ lpsOf [root] Inst = true ∧
    headRegimeSBL src (selEnv src r.kenv κ Sl) κ lpsOf ann Sl = true ∧
    RootFactsExt src (selEnv src r.kenv κ Sl) sch κ ann (· ∈ Sl) root args res

theorem GroundOkExtR.target_key {r : EnvReading} {src : Program} {sch : ExtSchema}
    {target : Ixon.Address} {args : List FoTyExt} {res : FoTyExt}
    (h : GroundOkExtR r src sch target args res) :
    r.keyAt target ≠ none := by
  obtain ⟨κ, -, -, -, -, root, -, hkey, -⟩ := h
  rw [hkey]
  exact Option.some_ne_none _

/-- Semantic denotation of all `FoTyExt` argument and result types in any model
of the selected kernel environment (`RootCheckExt.foTyExt_denotes`). -/
theorem GroundOkExtR.types_denote {V : Type u} [Ix.Kernel.SetTheory V]
    {r : EnvReading} {src : Program} {sch : ExtSchema}
    {target : Ixon.Address} {args : List FoTyExt} {res : FoTyExt}
    (h : GroundOkExtR r src sch target args res) :
    ∃ (κ : CId → KKey) (Sl : List CId),
      ∀ (M : Ix.Kernel.Model V (selEnv src r.kenv κ Sl)),
        CvalParams M → ∀ (φ : Ix.Kernel.LevelParam → Nat),
        (∀ t ∈ args, ∃ T : V,
          (∀ ρ, Ix.Kernel.Denotes M.cval (selEnv src r.kenv κ Sl) φ ρ
            (t.kexpr sch κ) T) ∧
          Ix.Kernel.SetTheory.Mem T (Ix.Kernel.SetTheory.univ 1)) ∧
        (∃ T : V,
          (∀ ρ, Ix.Kernel.Denotes M.cval (selEnv src r.kenv κ Sl) φ ρ
            (res.kexpr sch κ) T) ∧
          Ix.Kernel.SetTheory.Mem T (Ix.Kernel.SetTheory.univ 1)) := by
  obtain ⟨κ, _, _, Sl, _, _, _, _, _, _, _, _, _, hRF⟩ := h
  exact ⟨κ, Sl, fun M hcv φ =>
    ⟨fun t ht => foTyExt_denotes M hcv φ (hRF.argTypes t ht),
     foTyExt_denotes M hcv φ hRF.resType⟩⟩

/-- Semantic denotation of any extended first-order result value `FoValExt` at
`res` (`RootCheckExt.foValExt_denotes`). -/
theorem GroundOkExtR.resVal_denotes {V : Type u} [Ix.Kernel.SetTheory V]
    {r : EnvReading} {src : Program} {sch : ExtSchema}
    {target : Ixon.Address} {args : List FoTyExt} {res : FoTyExt}
    (h : GroundOkExtR r src sch target args res) :
    ∃ (κ : CId → KKey) (Sl : List CId),
      ∀ (M : Ix.Kernel.Model V (selEnv src r.kenv κ Sl)),
        CvalParams M → ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V)
        {v : Value} {e : KExpr},
        FoValExt src sch κ res v e →
        ∃ X T : V,
          Ix.Kernel.Denotes M.cval (selEnv src r.kenv κ Sl) φ ρ e X ∧
          Ix.Kernel.Denotes M.cval (selEnv src r.kenv κ Sl) φ ρ (res.kexpr sch κ) T ∧
          Ix.Kernel.SetTheory.Mem X T := by
  obtain ⟨κ, _, _, Sl, _, _, _, _, _, _, _, _, _, hRF⟩ := h
  exact ⟨κ, Sl, fun M hcv φ ρ {_ _} hv => foValExt_denotes M hcv φ ρ hRF.resType hv⟩

/-- Pure `Bool` extended grounding decision over `RootCheckExt.FoTyExt` using
`RootCheckExt.rootCheckExt` (structural, zero `String`, zero `HashSet`). -/
def groundOkExtB (src : Program) (sch : ExtSchema) (ann : Src.Relevance.Ann)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId)
    (args : List FoTyExt) (res : FoTyExt)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) : Bool :=
  rootCheckExt src env' sch κ Sl ann root args res &&
  groundCheckWPL src env' κ lpsOf ann Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  decide (addr = target) &&
  decide (key target = some (κ root))

theorem groundOkExtB_sound {src : Program} {sch : ExtSchema} {ann : Src.Relevance.Ann}
    {key : Ixon.Address → Option KKey} {target addr : Ixon.Address} {root : CId}
    {args : List FoTyExt} {res : FoTyExt}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {env' : KEnv}
    {Inst : List (CId × Levels)}
    (h : groundOkExtB src sch ann key target addr root args res κ lpsOf Sl env' Inst = true) :
    RootFactsExt src env' sch κ ann (· ∈ Sl) root args res ∧
    groundCheckWPL src env' κ lpsOf ann Sl = true ∧
    noCanonAB src env' κ Sl = true ∧
    litDefsB env' = true ∧
    instCheckB src env' κ lpsOf [root] Inst = true ∧
    headRegimeSBL src env' κ lpsOf ann Sl = true ∧
    addr = target ∧
    key target = some (κ root) := by
  simp only [groundOkExtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨rootFactsExt_of_check h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Upgraded pure `Bool` grounding + root-shape + ABI check using
`RootCheckExt.rootCheckExt` over `FoTyExt`** (discharging BOTH `GroundOkExtR`
and `GroundOkR` in a single pass with zero duplicate root checks). -/
def groundShapePredExt (claim : Claim) (r : EnvReading) (sch : ExtSchema) (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (src : Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view : View) : Bool :=
  match src.roots.head? with
  | none => false
  | some (addr, root) =>
    match resTy src root with
    | none => false
    | some res =>
      let κFn := keyFnOfMap κ
      let tab := KTab.of r.kenv
      let lpsOf := lpsMapK tab κFn
      let env' := selEnv src r.kenv κFn Sl
      let I := Lam.Erase.Input.ofProgram src checked
      let argsExt := List.replicate (arityOf src root) FoTyExt.nat
      budgetBK src tab κFn Sl &&
      groundOkExtB src sch ann r.keyAt claim.target addr root argsExt res.toExt κFn lpsOf Sl env' Inst &&
      resultOkB src I view r.keyAt κFn res &&
      shapeRootB src sc root (arityOf src root) res &&
      decide (abiOf src I view root res = claim.abi)

theorem groundShapePredExt_sound {claim : Claim} {r : EnvReading} {sch : ExtSchema}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {src : Program} {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    (h : groundShapePredExt claim r sch sc κ Sl Inst src checked ann view = true) :
    GroundOkR r src (Lam.Erase.Input.ofProgram src checked) view claim.target claim.abi ∧
    (∃ (root : CId) (res : FoTy),
      src.roots.head? = some (claim.target, root) ∧
      resTy src root = some res ∧
      shapeRootB src sc root (arityOf src root) res = true ∧
      GroundOkExtR r src sch claim.target
        (List.replicate (arityOf src root) FoTyExt.nat) res.toExt) := by
  unfold groundShapePredExt at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨-, hokExt⟩, hresOk⟩, hshape⟩, habi⟩ := h
      obtain ⟨hRFExt, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtB_sound hokExt
      subst h7
      have hrepMap : List.replicate (arityOf src root) FoTyExt.nat =
          (List.replicate (arityOf src root) FoTy.nat).map FoTy.toExt := by
        rw [List.map_replicate]; rfl
      have hRFExt' : RootFactsExt src (selEnv src r.kenv (keyFnOfMap κ) Sl) sch (keyFnOfMap κ)
          ann (· ∈ Sl) root ((List.replicate (arityOf src root) FoTy.nat).map FoTy.toExt)
          res.toExt := by
        rwa [← hrepMap]
      have hRF := rootFacts_of_rootFactsExt hRFExt'
      refine ⟨?_, root, res, rfl, hres, hshape,
        ⟨keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), ann, Sl, Inst, root,
         hr, h8, h2, h3, h4, h5, h6, hRFExt⟩⟩
      rw [← habi]
      exact ⟨keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), ann, Sl, Inst, root, res,
        hr, hres, h8, rfl,
        ⟨h2, h3, h4, h5, h6, hRF⟩,
        resultOk_sound hresOk⟩

/-- **Upgraded pure soundness verifier (`verifySoundExt`)** backed by
`RootCheckExt.FoTyExt` (`rootCheckExt`). -/
def verifySoundExt
    (claim : Claim)
    (r : EnvReading)
    (sch : ExtSchema)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySoundCore claim.layout core cfg P cert sc
    (groundShapePredExt claim r sch sc κ Sl Inst)

/-- **Reading-parametric soundness of `verifySoundExt`**: discharges `r.keyAt`,
`LayoutIs`, `Tier1OnFile`, `GroundOkExtR` (with `RootFactsExt` over `FoTyExt`),
and `MetricsMatch`. -/
theorem verifySoundExt_tier1Core {claim : Claim} {r : EnvReading} {sch : ExtSchema}
    {core : ByteArray} {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundExt claim r sch core cfg P cert sc κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    LayoutIs claim core ∧
    Tier1OnFile.{u} claim r core ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      ∃ (root : CId) (res : FoTy),
        rep.src.roots.head? = some (claim.target, root) ∧
        GroundOkExtR r rep.src sch claim.target
          (List.replicate (arityOf rep.src root) FoTyExt.nat) res.toExt := by
  obtain ⟨rep, inp', ce, hrep, hb, hbytes, hcertOk, hground, -, hmetrics⟩ := verifySoundCore_ok h
  obtain ⟨hok, root, res, hroot, hres, hshapeRoot, hExt⟩ := groundShapePredExt_sound hground
  have hlay : LayoutIs claim core := by
    rw [← hbytes]
    exact layoutIs_of_build hb
  have hexec : execImage ce.bytes = ce.bytes :=
    execImage_checked (IxCC.X86.Exe.Plain.Certified.checked ce)
  have htier : Tier1OnFile.{u} claim r core := by
    rw [← hbytes]
    cases cert with
    | zero c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_zero hrep
      have harity := recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := plain_exe_sound_of_neverWrong hrun hb hp hargs
        (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
        hcanon hout
    | plainRc c =>
      obtain ⟨full, hrunRaw, rfl⟩ := replayOne_plainRc hrep
      obtain ⟨hrun, hto⟩ := Recheck.RcReplay.runRawFull_to_run hrunRaw
      have harity := rc_recheck_arityR hrun hto hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB full.artifact.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf full.artifact.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity →
          NeverWrong full.artifact.front.source (0, ns) :=
        fun ns hns => rc_neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity →
          ReturnsCanon full.artifact.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := rc_plain_exe_sound_of_neverWrong hrun hto hb hp hargs
        (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ
      exact tier1Clauses_of_outcomeR (view := full.artifact.front.view) hok
        (viewNat_treeViewOf _ _ 0) harity hcanon hout
    | opt c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_opt hrep
      have harity := opt_recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => neverWrong_of_groundShapeR (a := a.toRecheckArtifact) hok hcertOk hroot hres
          (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw)
        (IxCC.Exe.Plain.Opt.plain_exe_sound hrun hb hargs
          (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ)
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
        hcanon hout
    | rcOpt c =>
      obtain ⟨a, -, hrun, rfl⟩ := replayOne_rcOpt hrep
      have harity := rcOpt_recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]
        exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => rc_neverWrong_of_groundShapeR
          (rc := { front := a.front, backend := a.backend, roots := a.roots }) hok hcertOk hroot hres
          (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      intro args hargs s₀ hload σ hσ
      unfold FileTrace at hσ
      rw [hexec] at hσ
      have hout := plainExeOutcome_mono
        (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw)
        (IxCC.Exe.Plain.RcOpt.plain_exe_sound hrun hb hargs
          (LoadedFile.toLoaded (IxCC.X86.Exe.Plain.Certified.checked ce) hload) hσ)
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_treeViewOf _ _ 0) harity
        hcanon hout
  exact ⟨hok.target_key, hlay, htier, rep, hrep, hmetrics, root, res, hroot, hExt⟩

/-- **Headline `FoTyExt` soundness theorem (`verifySoundExt_sound`)**. -/
theorem verifySoundExt_sound {claim : Claim} {envBytes core : ByteArray} {r : EnvReading}
    {sch : ExtSchema} {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundExt claim r sch core cfg P cert sc κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes core ∧
    LayoutIs claim core ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      ∃ (root : CId) (res : FoTy),
        rep.src.roots.head? = some (claim.target, root) ∧
        GroundOkExtR r rep.src sch claim.target
          (List.replicate (arityOf rep.src root) FoTyExt.nat) res.toExt := by
  obtain ⟨hkey, hlay, htier, rep, hrep, hmetrics, root, res, hroot, hExt⟩ :=
    verifySoundExt_tier1Core.{u} h
  obtain ⟨env, hdec, hrootE, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hrootE, hrole, hre, hmodel, hkey⟩
  exact ⟨hadmits, ⟨r, hadmits, htier⟩, hlay, rep, hrep, hmetrics, root, res, hroot, hExt⟩

/-- **Full 7-shape `FoTyExt` object-level soundness verifier (`verifySoundObjExt`)**:
accepts roots with ANY `FoTyExt` argument and result types (`nat`, `enum`,
`word`, `option`, `pair`, `list`, `byteArray`) via `IxCC.verifySoundObjExtCore`,
`fragmentRawExt`, `budgetBK`, and `RootCheckExt.rootCheckExt`. -/
def verifySoundObjExt
    (target : Ixon.Address)
    (r : EnvReading)
    (sch : ExtSchema)
    (obj : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option (Recheck.Root × List FoTyExt × FoTyExt) :=
  (verifySoundObjExtCore obj (extSchemaToRootSchema sch) cfg P cert
    fun src _ ann _ argsRaw resRaw =>
      match src.roots.head? with
      | none => false
      | some (addr, root) =>
        let κFn := keyFnOfMap κ
        let tab := KTab.of r.kenv
        let lpsOf := lpsMapK tab κFn
        let env' := selEnv src r.kenv κFn Sl
        budgetBK src tab κFn Sl &&
        groundOkExtB src sch ann r.keyAt target addr root
          (argsRaw.map extRootTyToFoTyExt) (extRootTyToFoTyExt resRaw)
          κFn lpsOf Sl env' Inst).map
    fun (rt, argsRaw, resRaw) => (rt, argsRaw.map extRootTyToFoTyExt, extRootTyToFoTyExt resRaw)

/-- **Soundness of `verifySoundObjExt`** across all 7 `FoTyExt` shapes
(`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`): discharges
`Admits`, exact ELF object equality, `fragmentRawExt`, and `GroundOkExtR`
(whose `types_denote` / `resVal_denotes` give `Type 0` set denotation and
value membership in every kernel model). -/
theorem verifySoundObjExt_sound {claim : Claim} {envBytes obj : ByteArray} {r : EnvReading}
    {sch : ExtSchema} {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {rt : Recheck.Root} {args : List FoTyExt} {res : FoTyExt}
    (h : verifySoundObjExt claim.target r sch obj cfg P cert κ Sl Inst = some (rt, args, res))
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      rep.artifact.object = obj ∧
      GroundOkExtR r rep.src sch claim.target args res := by
  unfold verifySoundObjExt at h
  obtain ⟨⟨rt', argsRaw, resRaw⟩, hcore, hmap⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hmap
  obtain ⟨rfl, rfl, rfl⟩ := hmap
  obtain ⟨rep, hrep, _, hobj, hpred⟩ := verifySoundObjExtCore_ok hcore
  cases hhead : rep.src.roots.head? with
  | none => simp [hhead] at hpred
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    simp only [hhead, Bool.and_eq_true] at hpred
    obtain ⟨-, hokExt⟩ := hpred
    obtain ⟨hRFExt, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtB_sound hokExt
    subst h7
    have hExt : GroundOkExtR r rep.src sch claim.target
        (argsRaw.map extRootTyToFoTyExt) (extRootTyToFoTyExt resRaw) :=
      ⟨keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), rep.ann, Sl, Inst, root,
       hhead, h8, h2, h3, h4, h5, h6, hRFExt⟩
    obtain ⟨env, hdec, hrootE, hrole, hre⟩ := hread
    have hadmits : Admits.{u} claim envBytes r :=
      ⟨env, hdec, hrootE, hrole, hre, hmodel, hExt.target_key⟩
    exact ⟨hadmits, rep, hrep, hobj, hExt⟩

/-- info: 'IxCC.Correct.rootFacts_of_rootFactsExt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rootFacts_of_rootFactsExt

/-- info: 'IxCC.Correct.groundOkExtB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundOkExtB_sound

/-- info: 'IxCC.Correct.groundShapePredExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundShapePredExt_sound

/-- info: 'IxCC.Correct.GroundOkExtR.types_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOkExtR.types_denote

/-- info: 'IxCC.Correct.GroundOkExtR.resVal_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOkExtR.resVal_denotes

/-- info: 'IxCC.Correct.verifySoundExt_tier1Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundExt_tier1Core

/-- info: 'IxCC.Correct.verifySoundExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundExt_sound

/-- info: 'IxCC.Correct.verifySoundObjExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundObjExt_sound

/-- Soundness of production `groundShapeCheckRc` (plain-RC): extracts `GroundOk`, `certOk`,
and root-0 `shapeRootB` on `rc.front.src`. -/
theorem groundShapeCheckRc_sound {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckRc inp c rc sc target = .ok abi) :
    GroundOk inp.kernel.acc rc.front.src
      (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) (rc.front.view 0) target abi ∧
    SrcShape.certOk rc.front.src sc = true ∧
    ∃ (root : CId) (res : FoTy),
      rc.front.src.roots.head? = some (target, root) ∧
      resTy rc.front.src root = some res ∧
      shapeRootB rc.front.src sc root (arityOf rc.front.src root) res = true := by
  unfold groundShapeCheckRc at h
  cases hg : groundCheckRc inp c rc target with
  | error e => rw [hg] at h; cases h
  | ok abi' =>
    rw [hg] at h; dsimp only at h
    have hok := groundCheckRc_sound hg
    cases hr : rc.front.src.roots.head? with
    | none => rw [hr] at h; cases h
    | some ar =>
      obtain ⟨addr, root⟩ := ar
      rw [hr] at h; dsimp only at h
      cases hres : resTy rc.front.src root with
      | none => rw [hres] at h; cases h
      | some res =>
        rw [hres] at h; dsimp only at h
        split at h
        · rename_i hc
          split at h
          · rename_i hs
            simp only [Except.ok.injEq] at h
            subst h
            have hok0 := hok
            obtain ⟨-, -, -, -, -, root', -, hroot', -⟩ := hok0
            have haddr : addr = target := (Prod.mk.inj (Option.some.inj (hr.symm.trans hroot'))).1
            subst haddr
            exact ⟨hok, hc, root, res, rfl, hres, hs⟩
          · cases h
        · cases h

/-- Soundness of production `groundShapeCheckRcFront` (plain-RC, on a replayed RC front):
extracts `GroundOk`, `certOk`, and root-0 `shapeRootB` on `f.src`. -/
theorem groundShapeCheckRcFront_sound {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckRcFront inp c f sc target = .ok abi) :
    GroundOk inp.kernel.acc f.src
      (Lam.Erase.Input.ofProgram f.src f.checked) (f.view 0) target abi ∧
    SrcShape.certOk f.src sc = true ∧
    ∃ (root : CId) (res : FoTy),
      f.src.roots.head? = some (target, root) ∧
      resTy f.src root = some res ∧
      shapeRootB f.src sc root (arityOf f.src root) res = true := by
  unfold groundShapeCheckRcFront at h
  cases hg : groundCheck inp.kernel f.src f.checked c.base.relevance (f.view 0) target with
  | error e => rw [hg] at h; cases h
  | ok abi' =>
    rw [hg] at h; dsimp only at h
    have hok := groundCheck_sound hg
    cases hr : f.src.roots.head? with
    | none => rw [hr] at h; cases h
    | some ar =>
      obtain ⟨addr, root⟩ := ar
      rw [hr] at h; dsimp only at h
      cases hres : resTy f.src root with
      | none => rw [hres] at h; cases h
      | some res =>
        rw [hres] at h; dsimp only at h
        split at h
        · rename_i hc
          split at h
          · rename_i hs
            simp only [Except.ok.injEq] at h
            subst h
            have hok0 := hok
            obtain ⟨-, -, -, -, -, root', -, hroot', -⟩ := hok0
            have haddr : addr = target := (Prod.mk.inj (Option.some.inj (hr.symm.trans hroot'))).1
            subst haddr
            exact ⟨hok, hc, root, res, rfl, hres, hs⟩
          · cases h
        · cases h

end IxCC.Correct
