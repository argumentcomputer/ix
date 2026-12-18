module

import IxCK.Kernel.TypeChecker
public import IxCK.Kernel.CoreIO
public import IxCK.Kernel.Verify.BetaGate

public section

/-!
# Knot equations

The definitional bridges between the fueled entry-point spellings
(`whnfCore mode env fuel d e`, …) and the core bodies applied to the knot
one level down.  Inversion and claims lemmas are stated against the
bodies with an abstract record; instantiating the record with
`pureFns mode env fuel` and rewriting with these equations recovers the
fueled statements the higher layers consume.
-/

namespace Ix.Kernel

variable {mode : CheckMode}

/-! ## Loop step budgets

The reduction and lazy-delta loops (task #106) run on their own step
budgets, kept `irreducible` so that the `rfl` knot equations above do
not try to evaluate them.  Proofs that need to peel one iteration use
these positivity witnesses instead. -/

theorem whnfLoopFuel_succ : ∃ n, whnfLoopFuel = n + 1 :=
  ⟨99999, by unfold whnfLoopFuel; rfl⟩


@[simp] theorem pureFns_whnfCore (env : Env md) (f d : Nat) (e : Expr md) (c : Bool) :
    (pureFns mode env (f + 1)).whnfCore c d e =
      whnfCoreBody mode (pureFns mode env f) env c d e := rfl

@[simp] theorem pureFns_whnf (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env (f + 1)).whnf d e = whnfBody (pureFns mode env f) env d e := rfl

@[simp] theorem pureFns_infer (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env (f + 1)).infer d e = inferBody mode (pureFns mode env f) env d e := rfl

@[simp] theorem pureFns_defeq (env : Env md) (f d : Nat) (a b : Expr md) :
    (pureFns mode env (f + 1)).defeq d a b =
      defeqBody mode (pureFns mode env f) env d a b := rfl

@[simp] theorem pureFns_annotate (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env (f + 1)).annotate d e =
      annotateBody (pureFns mode env f) env d e := rfl

theorem whnfCore_succ (env : Env md) (f d : Nat) (e : Expr md) {c : Bool} :
    whnfCore mode env (f + 1) d e c = whnfCoreBody mode (pureFns mode env f) env c d e := rfl

theorem whnf_succ (env : Env md) (f d : Nat) (e : Expr md) :
    whnf mode env (f + 1) d e = whnfBody (pureFns mode env f) env d e := rfl

theorem inferTypeCore_succ (env : Env md) (f d : Nat) (e : Expr md) :
    inferTypeCore mode env (f + 1) d e = inferBody mode (pureFns mode env f) env d e := rfl

theorem isDefEqCore_succ (env : Env md) (f d : Nat) (a b : Expr md) :
    isDefEqCore mode env (f + 1) d a b = defeqBody mode (pureFns mode env f) env d a b := rfl

theorem annotateCore_succ (env : Env md) (f d : Nat) (e : Expr md) :
    annotateCore mode env (f + 1) d e = annotateBody (pureFns mode env f) env d e := rfl

/-! ## The io lane (task #161 stage 2)

The io knot is a *leaf* lane: its reduction and definitional-equality
fields are the full knot's at the same fuel, so the equations below
fold them straight back to the full spellings and the io claims family
consumes the sealed four unchanged. -/

@[simp] theorem pureFnsIO_whnfCore (env : Env md) (f d : Nat) (e : Expr md) (c : Bool) :
    (pureFnsIO mode env f).whnfCore c d e = whnfCore mode env f d e c := by
  cases f <;> rfl

@[simp] theorem pureFnsIO_whnf (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFnsIO mode env f).whnf d e = whnf mode env f d e := by
  cases f <;> rfl

@[simp] theorem pureFnsIO_defeq (env : Env md) (f d : Nat) (a b : Expr md) :
    (pureFnsIO mode env f).defeq d a b = isDefEqCore mode env f d a b := by
  cases f <;> rfl

@[simp] theorem pureFnsIO_annotate (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFnsIO mode env f).annotate d e = annotateCore mode env f d e := by
  cases f <;> rfl

theorem ensureSortIO_def (env : Env md) (f d : Nat) (e : Expr md) :
    ensureSort (pureFnsIO mode env f) env d e = ensureSortCore mode env f d e := by
  cases f <;> rfl

@[simp] theorem pureFnsIO_infer (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFnsIO mode env (f + 1)).infer d e =
      inferBodyIO mode (pureFnsIO mode env f) env d e := rfl

theorem inferTypeCoreIO_succ (env : Env md) (f d : Nat) (e : Expr md) :
    inferTypeCoreIO mode env (f + 1) d e =
      inferBodyIO mode (pureFnsIO mode env f) env d e := rfl

theorem inferIO_def (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFnsIO mode env f).infer d e = inferTypeCoreIO mode env f d e := rfl

theorem inferTypeCoreIO_zero (env : Env md) (d : Nat) (e : Expr md) :
    inferTypeCoreIO mode env 0 d e =
      throw (.internal "fuel exhausted: infer") := rfl

/-! ## The io slot (task #172 B4)

The executable knot's `inferIO` slot, related to the two named lanes:
at a gate-off mode it **is** `inferTypeCore` (`inferTypeIO_off` — the
task-#170 R clause, "infer_only is just equivalent to infer"), and at
the gated mode it **is** the leaf-lane `inferTypeCoreIO` the io claims
are stated at (`inferTypeIO_on`).  Between them every internal-infer
inversion below can expose `inferTypeIO` runs and let each tower
collapse them to its own lane. -/

@[simp] theorem pureFns_inferIO (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env (f + 1)).inferIO d e =
      if mode.betaGate then
        inferBodyIO mode (CoreFns.ioView (pureFns mode env f)) env d e
      else inferBody mode (pureFns mode env f) env d e := rfl

theorem inferTypeIO_succ (env : Env md) (f d : Nat) (e : Expr md) :
    inferTypeIO mode env (f + 1) d e =
      if mode.betaGate then
        inferBodyIO mode (CoreFns.ioView (pureFns mode env f)) env d e
      else inferBody mode (pureFns mode env f) env d e := rfl

theorem inferTypeIO_def (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env f).inferIO d e = inferTypeIO mode env f d e := rfl

theorem inferTypeIO_zero (env : Env md) (d : Nat) (e : Expr md) :
    inferTypeIO mode env 0 d e =
      throw (.internal "fuel exhausted: infer") := rfl

/-- **The gate-off collapse**: at a mode whose β/io gate bit is off the
io slot is full inference, definitionally after one rewrite — the
task-#170 R clause as a theorem.  This is what keeps every R-tower
statement verbatim: an inversion exposing an `inferTypeIO` run hands
the R side an `inferTypeCore` run through this equation. -/
theorem inferTypeIO_off (hg : mode.betaGate = false) (env : Env md)
    (f d : Nat) (e : Expr md) :
    inferTypeIO mode env f d e = inferTypeCore mode env f d e := by
  cases f with
  | zero => rfl
  | succ f => rw [inferTypeIO_succ, hg]; rfl

/-- `inferBodyIO` reads exactly three fields of its record (`whnf`,
`infer`, `defeq`); two records agreeing there run it identically. -/
theorem inferBodyIO_congr {r₁ r₂ : (CoreFns md) (CheckM md)} {env : Env md}
    (hw : r₁.whnf = r₂.whnf) (hi : r₁.infer = r₂.infer)
    (hd : r₁.defeq = r₂.defeq) (d : Nat) (e : Expr md) :
    inferBodyIO mode r₁ env d e = inferBodyIO mode r₂ env d e := by
  cases r₁; cases r₂
  dsimp only at hw hi hd
  subst hw; subst hi; subst hd
  rfl

/-- **The gated-mode identification**: at the gated mode the executable
io slot runs the leaf-lane `inferTypeCoreIO` — the io claims' stated
subject — level for level.  (The two ties differ only in which record
carries the io recursion: `CoreFns.ioView` of the knot versus the leaf
knot; `inferBodyIO_congr` plus this induction identifies them.) -/
theorem inferTypeIO_on (hg : mode.betaGate = true) (env : Env md) :
    ∀ (f d : Nat) (e : Expr md),
      inferTypeIO mode env f d e = inferTypeCoreIO mode env f d e
  | 0, _, _ => rfl
  | f + 1, d, e => by
    rw [inferTypeIO_succ, hg, if_pos rfl, inferTypeCoreIO_succ]
    exact inferBodyIO_congr (mode := mode)
      (r₁ := (pureFns mode env f).ioView) (r₂ := pureFnsIO mode env f)
      (funext fun d' => funext fun e' => (pureFnsIO_whnf env f d' e').symm)
      (funext fun d' => funext fun e' => by
        show inferTypeIO mode env f d' e' = (pureFnsIO mode env f).infer d' e'
        rw [inferTypeIO_on hg env f d' e']
        exact (inferIO_def (mode := mode) env f d' e').symm)
      (funext fun d' => funext fun a => funext fun b =>
        (pureFnsIO_defeq env f d' a b).symm) d e

theorem whnfCore_def (env : Env md) (f d : Nat) (e : Expr md) {c : Bool} :
    (pureFns mode env f).whnfCore c d e = whnfCore mode env f d e c := rfl

theorem whnf_def (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env f).whnf d e = whnf mode env f d e := rfl

theorem infer_def (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env f).infer d e = inferTypeCore mode env f d e := rfl

theorem defeq_def (env : Env md) (f d : Nat) (a b : Expr md) :
    (pureFns mode env f).defeq d a b = isDefEqCore mode env f d a b := rfl

theorem annotate_def (env : Env md) (f d : Nat) (e : Expr md) :
    (pureFns mode env f).annotate d e = annotateCore mode env f d e := rfl

/-- Fuel-zero spellings throw. -/
theorem whnfCore_zero (env : Env md) (d : Nat) (e : Expr md) {c : Bool} :
    whnfCore mode env 0 d e c = throw (.internal "fuel exhausted: whnfCore") := rfl

theorem whnf_zero (env : Env md) (d : Nat) (e : Expr md) :
    whnf mode env 0 d e = throw (.internal "fuel exhausted: whnf") := rfl

theorem inferTypeCore_zero (env : Env md) (d : Nat) (e : Expr md) :
    inferTypeCore mode env 0 d e = throw (.internal "fuel exhausted: infer") := rfl

theorem isDefEqCore_zero (env : Env md) (d : Nat) (a b : Expr md) :
    isDefEqCore mode env 0 d a b = throw (.internal "fuel exhausted: defeq") := rfl

theorem annotateCore_zero (env : Env md) (d : Nat) (e : Expr md) :
    annotateCore mode env 0 d e =
      throw (.internal "fuel exhausted: annotate") := rfl

theorem ensureSort_def (env : Env md) (f d : Nat) (e : Expr md) :
    ensureSort (pureFns mode env f) env d e = ensureSortCore mode env f d e := rfl

/-! Fueled spellings for the record-parameterized helpers: the body one
level up calls them with `pureFns mode env fuel`, so their facts appear in
inversions at the same fuel as the entry-point facts. -/

abbrev iotaRecFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    CheckM md (Option (Expr md)) := iotaRec mode (pureFns mode env fuel) env

abbrev iotaCertsFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Bool → Expr md →
    List (Expr md) → CheckM md Bool := iotaCerts (pureFns mode env fuel) env

abbrev iotaIndexOkFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Nat → Nat → Nat →
    (Expr md) → List (Expr md) → List (Expr md) → CheckM md Bool := iotaIndexOk (pureFns mode env fuel) env

abbrev defEqListFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → List (Expr md) →
    List (Expr md) → CheckM md Bool := defEqList (pureFns mode env fuel) env

abbrev proofIrrelFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := proofIrrel (pureFns mode env fuel) env

abbrev propIrrelFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := propIrrel (pureFns mode env fuel) env

abbrev propIrrelCommitFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    Expr md → CheckM md (Option Bool) := propIrrelCommit (pureFns mode env fuel) env

abbrev stuckIrrelFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := stuckIrrel mode (pureFns mode env fuel) env

abbrev structEtaCertFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := structEtaCert mode (pureFns mode env fuel) env

abbrev structEtaCertWithFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    (Expr md) → CheckM md Bool := structEtaCertWith mode (pureFns mode env fuel) env

abbrev structEtaProjCertsFueled (mode : CheckMode) (env : Env md) (fuel : Nat) (d : Nat) (T : Key md)
    (us' : List Level) (targs : List (Expr md)) (b : Expr md) (lpsT : List LevelParam) :
    List Nat → CheckM md Bool :=
  structEtaProjCerts (pureFns mode env fuel) env d T us' targs b lpsT

abbrev structUnitCertFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := structUnitCert (pureFns mode env fuel) env

abbrev etaCertFueled (mode : CheckMode) (env : Env md) (fuel : Nat) (d : Nat)
    (ty body : Expr md) (mb : BinderMeta) (b : Expr md) : CheckM md Bool :=
  etaCert mode (pureFns mode env fuel) env d ty body mb b

abbrev majorToCtorFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Key md →
    List (RecRule md) → Expr md → CheckM md (Expr md) := majorToCtor mode (pureFns mode env fuel) env

abbrev litMajorToCtorFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    CheckM md (Expr md) := litMajorToCtor (pureFns mode env fuel) env

abbrev prepareMajorFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Key md →
    List (RecRule md) → Expr md → CheckM md (Expr md) := prepareMajor mode (pureFns mode env fuel) env

abbrev projLitToCtorFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    CheckM md (Expr md) := projLitToCtor (pureFns mode env fuel) env

abbrev projCertFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Bool → Key md →
    List Level → List (Expr md) → CheckM md Bool := projCert (pureFns mode env fuel) env
abbrev projCertAtFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Bool → Bool → Key md →
    List Level → List (Expr md) → CheckM md Bool := projCertAt (pureFns mode env fuel) env

abbrev reduceNatFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    CheckM md (Option (Expr md)) := reduceNat (pureFns mode env fuel) env

abbrev boolTrueShortcutFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    CheckM md Bool := boolTrueShortcut (pureFns mode env fuel)

abbrev defeqSpineFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := defeqSpine (pureFns mode env fuel) env

abbrev reduceProjCoreFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Key md →
    Nat → Expr md → CheckM md (Option (Expr md)) := reduceProjCore mode (pureFns mode env fuel) env

abbrev quickDefEqFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md (Option Bool) := quickDefEq mode (pureFns mode env fuel)

abbrev defeqOffsetFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md (Option Bool) := defeqOffset (pureFns mode env fuel)

abbrev tryUnfoldProjAppFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md →
    CheckM md (Option (Expr md)) := tryUnfoldProjApp (pureFns mode env fuel)

abbrev deltaQuickFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md (DeltaStep md) := deltaQuick mode (pureFns mode env fuel)

abbrev lazyDeltaStepFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md (DeltaStep md) := lazyDeltaStep mode (pureFns mode env fuel) env

abbrev lazyDeltaReductionFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Nat →
    Expr md → Expr md → CheckM md (LazyRes md) := lazyDeltaReduction mode (pureFns mode env fuel) env

abbrev lazyDeltaProjReductionFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat →
    Key md → Nat → Nat → Expr md → Expr md → CheckM md Bool :=
  lazyDeltaProjReduction mode (pureFns mode env fuel) env

abbrev defeqProjPairFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := defeqProjPair mode (pureFns mode env fuel) env

abbrev defeqStuckFueled (mode : CheckMode) (env : Env md) (fuel : Nat) : Nat → Expr md → Expr md →
    CheckM md Bool := defeqStuck mode (pureFns mode env fuel) env

/-! Folding rewrites: record-applied helper spellings into their fueled
`P` names (used right after unfolding a body in an inversion proof). -/

theorem iotaRec_fold (env : Env md) (fuel : Nat) :
    iotaRec mode (pureFns mode env fuel) env = iotaRecFueled mode env fuel := rfl
theorem iotaCerts_fold (env : Env md) (fuel : Nat) :
    iotaCerts (pureFns mode env fuel) env = iotaCertsFueled mode env fuel := rfl
theorem iotaIndexOk_fold (env : Env md) (fuel : Nat) :
    iotaIndexOk (pureFns mode env fuel) env = iotaIndexOkFueled mode env fuel := rfl
theorem defEqList_fold (env : Env md) (fuel : Nat) :
    defEqList (pureFns mode env fuel) env = defEqListFueled mode env fuel := rfl
theorem proofIrrel_fold (env : Env md) (fuel : Nat) :
    proofIrrel (pureFns mode env fuel) env = proofIrrelFueled mode env fuel := rfl
theorem propIrrel_fold (env : Env md) (fuel : Nat) :
    propIrrel (pureFns mode env fuel) env = propIrrelFueled mode env fuel := rfl
theorem propIrrelCommit_fold (env : Env md) (fuel : Nat) :
    propIrrelCommit (pureFns mode env fuel) env = propIrrelCommitFueled mode env fuel := rfl
theorem stuckIrrel_fold (env : Env md) (fuel : Nat) :
    stuckIrrel mode (pureFns mode env fuel) env = stuckIrrelFueled mode env fuel := rfl
theorem structEtaCert_fold (env : Env md) (fuel : Nat) :
    structEtaCert mode (pureFns mode env fuel) env = structEtaCertFueled mode env fuel := rfl
theorem structEtaCertWith_fold (env : Env md) (fuel : Nat) :
    structEtaCertWith mode (pureFns mode env fuel) env =
      structEtaCertWithFueled mode env fuel := rfl
theorem structEtaProjCerts_fold (env : Env md) (fuel : Nat) :
    structEtaProjCerts (pureFns mode env fuel) env =
      structEtaProjCertsFueled mode env fuel := rfl
theorem structUnitCert_fold (env : Env md) (fuel : Nat) :
    structUnitCert (pureFns mode env fuel) env = structUnitCertFueled mode env fuel := rfl
theorem etaCert_fold (env : Env md) (fuel : Nat) :
    etaCert mode (pureFns mode env fuel) env = etaCertFueled mode env fuel := rfl
theorem majorToCtor_fold (env : Env md) (fuel : Nat) :
    majorToCtor mode (pureFns mode env fuel) env = majorToCtorFueled mode env fuel := rfl
theorem litMajorToCtor_fold (env : Env md) (fuel : Nat) :
    litMajorToCtor (pureFns mode env fuel) env = litMajorToCtorFueled mode env fuel := rfl
theorem prepareMajor_fold (env : Env md) (fuel : Nat) :
    prepareMajor mode (pureFns mode env fuel) env = prepareMajorFueled mode env fuel := rfl
theorem projLitToCtor_fold (env : Env md) (fuel : Nat) :
    projLitToCtor (pureFns mode env fuel) env = projLitToCtorFueled mode env fuel := rfl
theorem projCertAt_fold (env : Env md) (fuel : Nat) :
    projCertAt (pureFns mode env fuel) env = projCertAtFueled mode env fuel := rfl
theorem reduceNat_fold (env : Env md) (fuel : Nat) :
    reduceNat (pureFns mode env fuel) env = reduceNatFueled mode env fuel := rfl
theorem boolTrueShortcut_fold (env : Env md) (fuel : Nat) :
    boolTrueShortcut (pureFns mode env fuel) = boolTrueShortcutFueled mode env fuel := rfl
theorem defeqSpine_fold (env : Env md) (fuel : Nat) :
    defeqSpine (pureFns mode env fuel) env = defeqSpineFueled mode env fuel := rfl
theorem reduceProjCore_fold (env : Env md) (fuel : Nat) :
    reduceProjCore mode (pureFns mode env fuel) env = reduceProjCoreFueled mode env fuel := rfl
theorem quickDefEq_fold (env : Env md) (fuel : Nat) :
    quickDefEq mode (pureFns mode env fuel) = quickDefEqFueled mode env fuel := rfl
theorem defeqOffset_fold (env : Env md) (fuel : Nat) :
    defeqOffset (pureFns mode env fuel) = defeqOffsetFueled mode env fuel := rfl
theorem tryUnfoldProjApp_fold (env : Env md) (fuel : Nat) :
    tryUnfoldProjApp (pureFns mode env fuel) = tryUnfoldProjAppFueled mode env fuel := rfl
theorem deltaQuick_fold (env : Env md) (fuel : Nat) :
    deltaQuick mode (pureFns mode env fuel) = deltaQuickFueled mode env fuel := rfl
theorem lazyDeltaStep_fold (env : Env md) (fuel : Nat) :
    lazyDeltaStep mode (pureFns mode env fuel) env = lazyDeltaStepFueled mode env fuel := rfl
theorem lazyDeltaReduction_fold (env : Env md) (fuel : Nat) :
    lazyDeltaReduction mode (pureFns mode env fuel) env =
      lazyDeltaReductionFueled mode env fuel := rfl
theorem lazyDeltaProjReduction_fold (env : Env md) (fuel : Nat) :
    lazyDeltaProjReduction mode (pureFns mode env fuel) env =
      lazyDeltaProjReductionFueled mode env fuel := rfl
theorem defeqProjPair_fold (env : Env md) (fuel : Nat) :
    defeqProjPair mode (pureFns mode env fuel) env = defeqProjPairFueled mode env fuel := rfl
theorem defeqStuck_fold (env : Env md) (fuel : Nat) :
    defeqStuck mode (pureFns mode env fuel) env = defeqStuckFueled mode env fuel := rfl

end Ix.Kernel
