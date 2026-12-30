module

public import IxCK.Kernel.Cached.StateC

@[expose] public section

/-!
# The cached checker core

The core over the computed-field representation: `whnfCore`, `whnf`,
`infer`, `defeq` and `annotate`, each memoized in `CState`.  Task #198
removed the last of the deleted arena's shape from these bodies — the
`CStore` no-ops and the `withStore` reads that ran queries against
them; a syntactic read is now the operation itself.

See DESIGN.md, "The cached checker".

**One body, two modes.**  Every body below is a template
over `mode : CheckMode`, and the knot at the end (`coreKnotI mode`)
ties them at a mode.  The verified core is this knot at `.verified`;
the trusted core is this same knot at `.trusted` — there is no second
implementation.  What the trusted mode omits is exactly what
`mode.verifiedChecks` gates here (the annotation validations, the
λ-codomain sort check, the projection certificate) plus what
`mode.certs` gates (the certificate families: every `certAtI` /
`certUnlessI` site and the `betaSkip` / `ioSkip` reads), and nothing
else.  Every read is a `match` on the two-constructor enum
(`IxCK/Kernel/Env.lean`), so at either literal mode it reduces by
`rfl` and the branch is gone, not collapsed.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {m : Type → Type}

/-! ## The core record and its helper twins -/

/-- The record of mutually recursive cached entry points.
Declared as a `class` so Lean's LCNF specializer (`@[specialize r]`) specializes
knot bodies to direct calls to `fastWhnfCore`..`fastInferIO` even when the fields
capture `fe` and `fuel`. -/
class CoreFnsI (md : Mode) where
  whnfCore : Bool → Nat → Expr md → (CheckCM md) (Expr md)
  whnf : Nat → Expr md → (CheckCM md) (Expr md)
  infer : Nat → Expr md → (CheckCM md) (Expr md)
  defeq : Nat → Expr md → Expr md → (CheckCM md) Bool
  annotate : Nat → Expr md → (CheckCM md) (Expr md)
  /-- Type inference at the **infer-only grade** (task #170 / #172 B4)
  — the twin of `CoreFns.inferIO` (`IxCK/Kernel/Core.lean`): what
  every internal inference call site runs.  The knot selects the
  grade's meaning per mode (`mode.ioGate`): the io body (own memo,
  `CState.inferIOC`) at **both modes** since the licence ruling of
  2026-09-06 — the io skip is a licence, not certification-only work
  — and the full `infer` only at `ioGate = false`, which no mode
  spells any more (the retired R core). -/
  inferIO : Nat → Expr md → (CheckCM md) (Expr md)

set_option warn.classDefReducibility false in
/-- The io-grade view (twin of `CoreFns.ioView`): the record whose
full-grade `infer` slot is the io slot, so a body written against
`r.infer` recurses at the io grade when handed `r.ioView`. -/
@[inline] def CoreFnsI.ioView (r : CoreFnsI md) : CoreFnsI md :=
  { r with infer := r.inferIO }

/-- Single-lookup delta head inspection for `lazyDeltaStepI` and
`unfoldDefinitionI`: walks `getAppFn` once and probes `fe.find?` once. -/
@[inline, specialize md] def unfoldInfoC (fe : @& FEnv md) (e : Expr md) :
    Option (Key md × List Level × ConstantVal md × Expr md × ReducibilityHint) :=
  match Expr.getAppFn e with
  | .const n us =>
    match fe.find? n with
    | some (.defnInfo cv v hint) =>
      if sameLen us cv.levelParams then some (n, us, cv, v, hint)
      else none
    | _ => none
  | _ => none

/-- Unfold `e` using its already-looked-up definition info, re-applying the
argument spine without allocating a `List` or `Array`. -/
@[inline, specialize md] def unfoldWithInfoI (n : Key md) (us : List Level)
    (cv : ConstantVal md) (v : Expr md) (e : Expr md) : (CheckCM md) (Expr md) := do
  let v' ← constValAtWithM n cv v us
  pure (Expr.reApplySpine v' e)

/-- Twin of `unfoldDefinition` (monadic: the unfolded value is read
through the `(name, levels)` cache).  Like the spec, a theorem never
unfolds. -/
@[specialize md] def unfoldDefinitionI (fe : @& FEnv md) (e : Expr md) : (CheckCM md) (Option (Expr md)) :=
  match unfoldInfoC fe e with
  | some (n, us, cv, v, _) => do
    let r ← unfoldWithInfoI n us cv v e
    pure (some r)
  | none => pure none

/-- Twin of `litToCtorIfNat`. -/
def litToCtorIfNatI (fe : @& FEnv md) (e : Expr md) : (CheckCM md) (Expr md) := do
  match e with
  | .lit (.natVal n) =>
    if natLitSupportedF fe then pure (natLitToConstructor n)
    else pure e
  | _ => pure e

/-- Twin of `reduceNat` (task #556 P-N: single O(1) `Role` tag dispatch via
`NatBinOp.ofKey?` instead of 14+ equality checks and `natOpWfNames` scan). -/
@[specialize md r] def reduceNatI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (e : Expr md) :
    (CheckCM md) (Option (Expr md)) := do
  match e with
  | .app f₁ b =>
    match f₁ with
    | .const c us =>
      match us with
      | _ :: _ => pure none
      | [] =>
        match c with
        | .role .natSucc =>
          if natLitSupportedF fe then do
            let w ← r.whnf depth b
            match rawNatLitC? w with
            | some n => pure (some (Expr.lit (.natVal (n + 1))))
            | none => pure none
          else pure none
        | _ => pure none
    | .app f₂ a =>
      match f₂ with
      | .const c us =>
        match us with
        | _ :: _ => pure none
        | [] =>
          match NatBinOp.ofKey? c with
          | none => pure none
          | some op =>
            if natOpStoredF fe c then do
              -- first argument first; the second only behind a literal
              -- (official `reduce_bin_nat_op`; the spec's D15 note)
              let w₁ ← r.whnf depth a
              match rawNatLitC? w₁ with
              | some n₁ => do
                let w₂ ← r.whnf depth b
                match rawNatLitC? w₂ with
                | some n₂ => pure (op.resultExec n₁ n₂)
                | none => pure none
              | none => pure none
            else if op.isWf && natLitSupportedF fe then do
              let w₁ ← r.whnf depth a
              match rawNatLitC? w₁ with
              | some _ => do
                let w₂ ← r.whnf depth b
                match rawNatLitC? w₂ with
                | some _ => throw (.notImplemented
                    msg!"native Nat computation on literals ({c})")
                | none => pure none
              | none => pure none
            else pure none
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- Twin of `iotaCerts`, bulk form (task #50): peel the raw telescope
while accumulating the certified arguments, substituting only each
binder's *domain* (small) instead of copying the whole residual
telescope per argument.  A raw `bvar` body (whose substitution could
expose further `∀`-binders — the fold semantics) substitutes the
accumulator and re-enters.

`lic` is the ι-slot licence (the spec's docstring): at a licensed walk
a `.never` binder's slot is skipped outright — no domain instantiation,
no inference, no defeq — and the binder's argument joins the
accumulator as if certified.  The datum read is the level-instantiated
one (the telescope was instantiated at the recursor's levels by
`constTyAtM`), which is where `Nat.rec.{u}`'s `.ifAllZero [u]` major
binder becomes `.never` at `u := succ _`. -/
@[specialize md r] def iotaCertsIAux (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (lic : Bool) :
    (Expr md) → List (Expr md) → List (Expr md) → (CheckCM md) Bool
  | _, _, [] => pure true
  | ty, acc, arg :: rest => do
    match ty with
    | .forallE dom body mb =>
      if lic && mb.pw.isNever then
        iotaCertsIAux r fe depth lic body (arg :: acc) rest
      else do
        let dom' ← instListM dom acc
        let ta ← r.inferIO depth arg
        if ← r.defeq depth ta dom' then
          iotaCertsIAux r fe depth lic body (arg :: acc) rest
        else pure false
    | .bvar _ =>
      match acc with
      | [] => pure false
      | _ :: _ => do
        let ty' ← instListM ty acc
        iotaCertsIAux r fe depth lic ty' [] (arg :: rest)
    | _ => pure false
termination_by _ acc args => (args.length, acc.length)
decreasing_by
  · apply Prod.Lex.left; simp
  · apply Prod.Lex.left; simp
  · apply Prod.Lex.right' <;> simp

/-- Twin of `iotaCerts` (certify a spine against a recursor telescope);
the bulk-instantiating accumulator loop at the empty accumulator. -/
@[specialize md r] def iotaCertsI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (lic : Bool)
    (ty : Expr md) (args : List (Expr md)) : (CheckCM md) Bool :=
  iotaCertsIAux r fe depth lic ty [] args

/-- Twin of `defEqList`. -/
@[specialize md r] def defEqListI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) :
    List (Expr md) → List (Expr md) → (CheckCM md) Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← r.defeq depth a b then
      defEqListI r fe depth as bs
    else pure false
  | _, _ => pure false

/-- Twin of `iotaIndexOk` (the canonical-index comparison, only where
the recursor has indices). -/
@[specialize md r] def iotaIndexOkI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (mI rP cnP : Nat)
    (tyCtor : Expr md) (margs idx : List (Expr md)) : (CheckCM md) Bool :=
  if mI = rP then pure true
  else do
    match ← piResidualM tyCtor margs with
    | some residual => do
      let resArgs ← pure (Expr.getAppArgsC residual)
      defEqListI r fe depth (resArgs.drop cnP) idx
    | none => pure false

/-! ## Zero-allocation array-slice helpers for ι reduction (B12) -/

/-- Append `a[i:j]` to `acc` without intermediate allocations. -/
@[specialize md] def pushRange (acc : Array (Expr md)) (a : @& Array (Expr md))
    (i j : Nat) : Array (Expr md) :=
  if h : i < j ∧ i < a.size then pushRange (acc.push a[i]) a (i + 1) j
  else acc
termination_by j - i

/-- Values substituted for an unfolded ι rule's `rP + nfields` binders:
`args[0:p]` followed by `margs[q:]` (innermost last). -/
@[inline, specialize md] def iotaVals (args : @& Array (Expr md)) (p : Nat)
    (margs : @& Array (Expr md)) (q : Nat) : Array (Expr md) :=
  pushRange (pushRange (Array.emptyWithCapacity (p + (margs.size - q))) args 0 p)
    margs q margs.size

/-- Values substituted for a prefix-folded ι rule body (`ruleBodyAtWithM`, B12):
the redex's prefix node `pn` for the variable bound outside the prefix, followed
by `args[0:p]` and `margs[q:]`. -/
@[inline, specialize md] def iotaValsAt (pn : Expr md) (args : @& Array (Expr md)) (p : Nat)
    (margs : @& Array (Expr md)) (q : Nat) : Array (Expr md) :=
  pushRange (pushRange ((Array.emptyWithCapacity (p + 1 + (margs.size - q))).push pn) args 0 p)
    margs q margs.size

/-- Zero-allocation pairwise definitional equality of array slices
`a[ia : stopA]` and `b[ib : stopB]`, matching `defEqList` element-by-element
without allocating extracted arrays or lists. -/
@[specialize md r] def defEqArrSliceI (r : CoreFnsI md) (depth : Nat)
    (a : @& Array (Expr md)) (ia stopA : Nat) (b : @& Array (Expr md)) (ib stopB : Nat) :
    (CheckCM md) Bool :=
  if ha : ia < stopA ∧ ia < a.size then
    if hb : ib < stopB ∧ ib < b.size then do
      if ← r.defeq depth a[ia] b[ib] then
        defEqArrSliceI r depth a (ia + 1) stopA b (ib + 1) stopB
      else pure false
    else pure false
  else
    pure (!(ib < stopB && ib < b.size))
termination_by stopA - ia

/-- Array-slice ι-telescope certification over `args[i:stop]` with deferred
substitution slice `args[s:i]` via `Expr.instantiateRevRange` (zero `List`,
zero `Array.extract`, zero `instC` HashMap traffic). Returns `some (ty', s')`
for continuing with a trailing argument (`major`) or `none` on mismatch. -/
@[specialize md r] def iotaCertsArrGo (r : CoreFnsI md) (depth : Nat) (lic : Bool)
    (ty : Expr md) (args : @& Array (Expr md)) (s i stop : Nat) :
    (CheckCM md) (Option (Expr md × Nat)) :=
  if hi : i < stop ∧ i < args.size then
    let arg := args[i]
    match ty with
    | .forallE dom body mb =>
      if lic && mb.pw.isNever then
        iotaCertsArrGo r depth lic body args s (i + 1) stop
      else do
        let dom' := Expr.instantiateRevRange dom args s i
        let ta ← r.inferIO depth arg
        if ← r.defeq depth ta dom' then
          iotaCertsArrGo r depth lic body args s (i + 1) stop
        else pure none
    | .bvar _ =>
      if s < i then
        let ty' := Expr.instantiateRevRange ty args s i
        iotaCertsArrGo r depth lic ty' args i i stop
      else pure none
    | _ => pure none
  else pure (some (ty, s))
termination_by (stop - i, i - s)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega

/-- Certify `args[0:stop]` against telescope `ty` with zero list allocations. -/
@[inline, specialize md r] def iotaCertsArrI (r : CoreFnsI md) (depth : Nat) (lic : Bool)
    (ty : Expr md) (args : @& Array (Expr md)) (stop : Nat) : (CheckCM md) Bool := do
  match ← iotaCertsArrGo r depth lic ty args 0 0 stop with
  | some _ => pure true
  | none => pure false

/-- Certify a single trailing argument `last` against residual telescope `ty`
with deferred substitution slice `args[s:stop]`. -/
@[specialize md r] def iotaCertsArrLast (r : CoreFnsI md) (depth : Nat) (lic : Bool)
    (ty : Expr md) (args : @& Array (Expr md)) (s stop : Nat) (last : Expr md) :
    (CheckCM md) Bool :=
  match ty with
  | .forallE dom _ mb =>
    if lic && mb.pw.isNever then pure true
    else do
      let dom' := Expr.instantiateRevRange dom args s stop
      let ta ← r.inferIO depth last
      r.defeq depth ta dom'
  | .bvar _ =>
    if s < stop then
      let ty' := Expr.instantiateRevRange ty args s stop
      match ty' with
      | .forallE dom _ mb =>
        if lic && mb.pw.isNever then pure true
        else do
          let ta ← r.inferIO depth last
          r.defeq depth ta dom
      | _ => pure false
    else pure false
  | _ => pure false

/-- Certify `args[0:stop] ++ [last]` against telescope `ty` without allocating
an extracted array, a list, or an appended list. -/
@[inline, specialize md r] def iotaCertsArrPlusI (r : CoreFnsI md) (depth : Nat) (lic : Bool)
    (ty : Expr md) (args : @& Array (Expr md)) (stop : Nat) (last : Expr md) :
    (CheckCM md) Bool := do
  match ← iotaCertsArrGo r depth lic ty args 0 0 stop with
  | some (ty', s') => iotaCertsArrLast r depth lic ty' args s' stop last
  | none => pure false

/-- Peel `margs.size` `∀`-binders from `ty` with deferred substitution over
`margs[s:i]` via `Expr.instantiateRevRange` (zero `List` allocation). -/
@[specialize md] def piResidualArrGo (ty : Expr md) (margs : @& Array (Expr md))
    (s i : Nat) : Option (Expr md) :=
  if i < margs.size then
    match ty with
    | .forallE _ body _ => piResidualArrGo body margs s (i + 1)
    | .bvar _ =>
      if s < i then
        piResidualArrGo (Expr.instantiateRevRange ty margs s i) margs i i
      else none
    | _ => none
  else some (Expr.instantiateRevRange ty margs s i)
termination_by (margs.size - i, i - s)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega

/-- Array-slice twin of `iotaIndexOk`: short-circuits `mI = rP` with zero
allocations, and otherwise computes the constructor's residual type and compares
its index arguments against `args[rP:mI]` without allocating lists. -/
@[specialize md r] def iotaIndexOkArrI (r : CoreFnsI md) (depth : Nat)
    (mI rP cnP : Nat) (tyCtor : Expr md) (margs args : @& Array (Expr md)) :
    (CheckCM md) Bool :=
  if mI = rP then pure true
  else
    match piResidualArrGo tyCtor margs 0 0 with
    | some residual =>
      let resArgs := Expr.getAppArgsArr residual
      defEqArrSliceI r depth resArgs cnP resArgs.size args rP mI
    | none => pure false

/-- Zero-allocation left-to-right pairwise definitional equality of two
equal-length application spines, matching `defEqListI r fe depth a.getAppArgs b.getAppArgs`. -/
@[specialize md r] def defEqAppArgsI (r : CoreFnsI md) (depth : Nat) :
    Expr md → Expr md → (CheckCM md) Bool
  | .app f₁ x₁, .app f₂ x₂ => do
    if ← defEqAppArgsI r depth f₁ f₂ then r.defeq depth x₁ x₂
    else pure false
  | _, _ => pure true

/-- Twin of `defeqSpine` (checks spine length without allocating lists, then
compares arguments left-to-right via `defEqAppArgsI`). -/
@[specialize md r] def defeqSpineI (r : CoreFnsI md) (_fe : FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  match Expr.getAppFn a with
  | .const n us =>
    match Expr.getAppFn b with
    | .const n' us' =>
      if n == n' && Expr.appSpineLen a 0 == Expr.appSpineLen b 0 then
        match ← isEquivListLM us us' with
        | some true => defEqAppArgsI r depth a b
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- Twin of `proofIrrel`. -/
@[specialize md r] def proofIrrelI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  let ta ← r.inferIO depth a
  let wta ← r.whnf depth ta
  if ← pure (isUnitLikeTyC fe wta) then do
    let tb ← r.inferIO depth b
    let wtb ← r.whnf depth tb
    if ← pure (isUnitLikeTyC fe wtb) then
      pure true
    else
      pure false
  else do
    let tta ← r.inferIO depth ta
    let wtta ← r.whnf depth tta
    match wtta with
    | .sort uT => do
      let z ← pure .zero
      let okA ← liftFueled "level comparison" (← isEquivLM uT z)
      let tb ← r.inferIO depth b
      let ttb ← r.inferIO depth tb
      let wttb ← r.whnf depth ttb
      match wttb with
      | .sort vT => do
        let z ← pure .zero
        let okB ← liftFueled "level comparison" (← isEquivLM vT z)
        pure (okA && okB)
      | _ => pure false
    | _ => pure false

/- **The body template's parameter**: every configured body below takes
`mode : CheckMode` and is instantiated at the two named concrete cores
at the end of this module (`…PC` at `.verified`, `…TC` at `.trusted`).
Every read below is one of the `CheckMode` functions of
`IxCK/Kernel/Env.lean`, each a `match` on the enum.  The ι cone
(`structEtaCertWithI` → `majorToCtorI` → `prepareMajorI` → `iotaRecI`)
reads its ι-slot licence off `mode.betaGate` — the same function the β
site reads — and keeps `mode.ttChecks` at `false` for both modes. -/
variable (mode : CheckMode)

/-! ### The certificate-family switch (the twin's retirement, 2026-09-06)

`CheckMode.certs` (`IxCK/Kernel/Env.lean`) is the task-#76 skip
list as a mode function: the certificate families the reference
kernel does not run and only the soundness proof consumes.  Every such
certificate below is spelled through one of the two wrappers here, so
the list of `certAtI`/`certUnlessI` sites — plus the `betaSkip` and
`ioSkip` reads — **is** the list of what the trusted core omits beyond
group A.  At `.verified` the function is `true`, so `certAtI .verified
c` is `c` by `rfl` (`certAtI_verified`); the simulation tower
(`IxCK/Kernel/Verify/Cached/*`), stated under `hμ : mode.verifiedChecks =
true`, sees through the wrapper by `certAtI_of_verifiedChecks` — the
spec bodies carry no such wrapper. -/

/-- Run the certificate `c` when the mode runs the certificate
families; otherwise it is `true` without running. -/
@[inline] def certAtI (mode : CheckMode) (c : (CheckCM md) Bool) : (CheckCM md) Bool :=
  if mode.certs then c else pure true

/-- `certAtI` with a *verdict-relevant* exception: `keep = true` runs
the check at every mode (the twin's judgement at ι's parameter
comparison — nested-rule comparands and projection-function rules
compare in both modes, ordinary plain rules only when certifying). -/
@[inline] def certUnlessI (mode : CheckMode) (keep : Bool) (c : (CheckCM md) Bool) :
    (CheckCM md) Bool :=
  if mode.certs || keep then c else pure true

/-- At a mode running the certificate families the wrapper is the
certificate — the simulation tower's blindness to the switch, under
its `hμ`. -/
@[simp] theorem certAtI_of_verifiedChecks {mode : CheckMode}
    (hμ : mode.verifiedChecks = true) (c : (CheckCM md) Bool) :
    certAtI mode c = c := by
  cases mode <;> simp_all [certAtI, CheckMode.certs, CheckMode.verifiedChecks]
@[simp] theorem certUnlessI_of_verifiedChecks {mode : CheckMode}
    (hμ : mode.verifiedChecks = true) (keep : Bool) (c : (CheckCM md) Bool) :
    certUnlessI mode keep c = c := by
  cases mode <;> simp_all [certUnlessI, CheckMode.certs, CheckMode.verifiedChecks]
/-- … and at the two modes the wrapper is the certificate or the
constant `true`, by `rfl`. -/
@[simp] theorem certAtI_verified (c : (CheckCM md) Bool) :
    certAtI .verified c = c := rfl
@[simp] theorem certAtI_trusted (c : (CheckCM md) Bool) :
    certAtI .trusted c = pure true := rfl

/-- Specialized `headTypePW` reading `fe.find?` directly without allocating
a closure per call. -/
@[specialize md] def headTypePWF (fe : @& FEnv md) : Expr md → Nat → Option PropWhen
  | .const I us, n =>
    fe.withFind? I (fun _ => none) fun ci =>
      if ci.isTowerEntry then none else
      let cv := ci.toConstantVal
      if sameLen us cv.levelParams then
        (residualPW (cv.type.peelNeverPis n)).map
          (Level.substPW cv.levelParams us)
      else none
  | .fvar _ ty, n => residualPW (ty.peelNeverPis n)
  | _, _ => none

theorem headTypePWF_eq (fe : FEnv md) (h : Expr md) (n : Nat) :
    headTypePWF fe h n = headTypePW fe.find? h n := by
  cases h with
  | const I us =>
    unfold headTypePWF headTypePW
    dsimp only
    rw [FEnv.withFind?_eq]
    cases fe.find? I with
    | none => rfl
    | some ci => simp [sameLen_eq]
  | _ => rfl

/-- Specialized `typeSortPW` reading `fe.find?` directly. -/
@[inline] def typeSortPWF (fe : @& FEnv md) (T : Expr md) : Option PropWhen :=
  match T with
  | .forallE _ _ m => some m.pw
  | .sort _ => some .never
  | T => headTypePWF fe T.getAppFn T.numArgs

theorem typeSortPWF_eq (fe : FEnv md) (T : Expr md) :
    typeSortPWF fe T = typeSortPW fe.find? T := by
  cases T <;> simp [typeSortPWF, typeSortPW, headTypePWF_eq]

/-- Specialized `headProofPW` reading `fe.find?` directly. -/
@[specialize md] def headProofPWF (fe : @& FEnv md) : Expr md → Option PropWhen
  | .const c us =>
    fe.withFind? c (fun _ => none) fun ci =>
      if ci.isTowerEntry then none else
      let cv := ci.toConstantVal
      if sameLen us cv.levelParams then
        (typeSortPWF fe cv.type).map (Level.substPW cv.levelParams us)
      else none
  | .fvar _ ty => typeSortPWF fe ty
  | .sort _ | .forallE .. | .lit _ => some .never
  | _ => none

theorem headProofPWF_eq (fe : FEnv md) (h : Expr md) :
    headProofPWF fe h = headProofPW fe.find? h := by
  cases h with
  | const c us =>
    unfold headProofPWF headProofPW
    dsimp only
    rw [FEnv.withFind?_eq]
    cases fe.find? c <;> simp [sameLen_eq, typeSortPWF_eq]
  | _ => simp [headProofPWF, headProofPW, typeSortPWF_eq]

/-- Specialized `proofPW` reading `fe.find?` directly. -/
@[inline] def proofPWF (fe : @& FEnv md) (a : Expr md) : Option PropWhen :=
  match a with
  | .lam _ _ m => some m.pw
  | a => headProofPWF fe a.getAppFn

theorem proofPWF_eq (fe : FEnv md) (a : Expr md) :
    proofPWF fe a = proofPW fe.find? a := by
  cases a <;> simp [proofPWF, proofPW, headProofPWF_eq]

theorem propIrrelI_fast_eq (fe : FEnv md) (a b : Expr md) (rest : (CheckCM md) Bool) :
    (let pa := proofPWF fe a
     if (match pa with | some pw => !pw.isProp | none => false) then pure false
     else
       let pb := proofPWF fe b
       if (match pb with | some pw => !pw.isProp | none => false) then pure false
       else if (match pa with | some pw => pw.isProp | none => false) &&
               (match pb with | some pw => pw.isProp | none => false) then pure true
       else rest) =
    (if notProofFast fe.find? a || notProofFast fe.find? b then pure false
     else if isProofFast fe.find? a && isProofFast fe.find? b then pure true
     else rest) := by
  dsimp only
  rw [proofPWF_eq, proofPWF_eq]
  unfold notProofFast isProofFast
  cases proofPW fe.find? a with
  | none =>
    cases proofPW fe.find? b with
    | none => simp
    | some pwb => cases hpwb : pwb.isProp <;> simp [hpwb]
  | some pwa =>
    cases hpwa : pwa.isProp with
    | false => simp [hpwa]
    | true =>
      cases proofPW fe.find? b with
      | none => simp [hpwa]
      | some pwb => cases hpwb : pwb.isProp <;> simp [hpwa, hpwb]

/-- Specialized `propIrrelI` twin (`@[csimp]` replacement): reads `fe.find?`
directly without closure allocation and evaluates `proofPWF` at most once per side. -/
@[specialize md r] def propIrrelIFast (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  let pa := proofPWF fe a
  if (match pa with | some pw => !pw.isProp | none => false) then
    pure false
  else
  let pb := proofPWF fe b
  if (match pb with | some pw => !pw.isProp | none => false) then
    pure false
  else if (match pa with | some pw => pw.isProp | none => false) &&
          (match pb with | some pw => pw.isProp | none => false) then
    pure true
  else
  let ta ← r.inferIO depth a
  let tta ← r.inferIO depth ta
  let wtta ← r.whnf depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← liftFueled "level comparison" (← isEquivLM uT z)
    let tb ← r.inferIO depth b
    let ttb ← r.inferIO depth tb
    let wttb ← r.whnf depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← liftFueled "level comparison" (← isEquivLM vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

/-- Twin of `propIrrel` (task #168): the hoisted `Prop`-branch test
with both head-symbol arms.  Ungated since 2026-09-06 — the readers
run in both modes, so this body takes no `CheckMode` at all. -/
@[specialize md r] def propIrrelI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  if notProofFast fe.find? a || notProofFast fe.find? b then
    pure false
  else if isProofFast fe.find? a && isProofFast fe.find? b then
    pure true
  else
  let ta ← r.inferIO depth a
  let tta ← r.inferIO depth ta
  let wtta ← r.whnf depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← liftFueled "level comparison" (← isEquivLM uT z)
    let tb ← r.inferIO depth b
    let ttb ← r.inferIO depth tb
    let wttb ← r.whnf depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← liftFueled "level comparison" (← isEquivLM vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

@[csimp] theorem propIrrelI_eq_fast : @propIrrelI = @propIrrelIFast := by
  funext md r fe depth a b
  unfold propIrrelI propIrrelIFast
  exact (propIrrelI_fast_eq fe a b _).symm

/-- The projection-application spine
`[proj_0 targs b, …]` (structural recursion; the spec side is a pure
`List.map`). -/
def projAppsFnI (T : Key md) (us' : List Level) (targs : List (Expr md))
    (b : Expr md) : List Nat → (CheckCM md) (List (Expr md))
  | [] => pure []
  | i :: rest => do
    let pf ← pure (projFnName T i)
    let h ← pure (Expr.const pf us')
    let r ← mkAppNM h (targs ++ [b])
    let rs ← projAppsFnI T us' targs b rest
    pure (r :: rs)

/-- The `.proj T i b` spine (the tower spelling). -/
def projNodesI (T : Key md) (b : Expr md) : List Nat → (CheckCM md) (List (Expr md))
  | [] => pure []
  | i :: rest => do
    let r ← pure (Expr.proj T i b)
    let rs ← projNodesI T b rest
    pure (r :: rs)

/-- Twin of `etaProjs`: the tower spelling at an all-tower slot family
(`towerSlotsAll` through the index), the projection-function spelling
otherwise. -/
@[specialize md] def projAppsI (fe : @& FEnv md) (Tn T : Key md) (us' : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    (CheckCM md) (List (Expr md)) :=
  if fe.towerSlotsAllF Tn nF then
    projNodesI T b (List.range nF)
  else projAppsFnI T us' targs b (List.range nF)

/-- Twin of `structEtaProjCerts`. -/
@[specialize md r] def structEtaProjCertsI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (TI : Key md) (T : Key md) (us' : List Level) (targs : List (Expr md))
    (b : Expr md)
    (lpsT : List LevelParam) : List Nat → (CheckCM md) Bool
  | [] => pure true
  | i :: rest => do
    match fe.find? (projFnName T i) with
    | some (.recInfo cvp _ _ _) =>
      if cvp.levelParams = lpsT ∧
          (cvp.type.stripPis (targs.length + 1)).isSome = true then do
        let pf ← pure (projFnName TI i)
        let pty ← constTyAtM fe pf (projFnName T i) us'
        if ← iotaCertsI r fe depth false pty (targs ++ [b]) then
          structEtaProjCertsI r fe depth TI T us' targs b lpsT rest
        else pure false
      else pure false
    | _ => pure false

/-- Twin of `structEtaCertWith`. -/
@[specialize md r] def structEtaCertWithI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (a b wtb : Expr md) : (CheckCM md) Bool := do
  match Expr.getAppFn a with
  | .const c us => do
    let cn ← pure c
    match fe.find? cn with
    | some (.ctorInfo cvc cnP cnF) => do
      let aargs ← pure (Expr.getAppArgsC a)
      if aargs.length = cnP + cnF then
        match Expr.getAppFn wtb with
        | .const T us' => do
          let Tn ← pure T
          match fe.find? Tn with
          | some (.indInfo cvT caps) => do
            let targs ← pure (Expr.getAppArgsC wtb)
            if caps.eta = true ∧ caps.etaCtor = some cn ∧
                reservedBasisNames.contains Tn = false ∧
                reservedBasisNames.contains cn = false ∧
                targs.length = caps.etaParams ∧
                us'.length = cvT.levelParams.length ∧
                cvc.levelParams = cvT.levelParams ∧
                (fe.towerSlotsAllF Tn caps.etaFields ||
                  fe.recSlotsAllF Tn caps.etaFields) = true then do
              if ← liftFueled "level comparison"
                  (← isEquivListLM us us') then do
                let tyT ← constTyAtM fe T Tn us'
                -- the type-former telescope certificate and the
                -- per-slot ones are certificate families (official's
                -- `try_eta_struct_core` runs neither); off at `.trusted`
                if ← certAtI mode (iotaCertsI r fe depth false tyT targs) then do
                  -- the per-slot certificates are for the projection-function
                  -- kind only; a tabled family has none
                  if ← certAtI mode
                      (if fe.towerSlotsAllF Tn caps.etaFields then pure true
                      else structEtaProjCertsI r fe depth T Tn us'
                        targs b cvT.levelParams
                        (List.range caps.etaFields)) then do
                    if ← defEqListI r fe depth
                        (aargs.take caps.etaParams) targs then do
                      let projs ← projAppsI fe Tn T us' targs b caps.etaFields
                      -- synthetic-spine certification (task #137): the
                      -- fabricated constructor application
                      -- `c targs (proj_i … b)` is certified against the
                      -- constructor's own telescope, here rather than at
                      -- the callers, so that BOTH consumers get it —
                      -- `majorToCtorI`'s eta rescue ran it already
                      -- (task #71), `defeq`'s `structEtaCertI` did not.
                      -- TT-lane check (task #147): skipped unless
                      -- `mode.ttChecks`, a literal `false` at
                      -- both shipped cores.
                      if ← (if mode.ttChecks then do
                          let tyCtor ← constTyAtM fe c cn us
                          iotaCertsI r fe depth false tyCtor (targs ++ projs)
                        else pure true) then
                        defEqListI r fe depth (aargs.drop caps.etaParams) projs
                      else pure false
                    else pure false
                  else pure false
                else pure false
              else pure false
            else pure false
          | _ => pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- Twin of `structEtaCert`. -/
@[specialize md r] def structEtaCertI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  -- the constructor-shape gate first (D13), as in the spec
  let sh ← pure (etaCtorShapeC fe a)
  if sh then
    let tb ← r.inferIO depth b
    let wtb ← r.whnf depth tb
    structEtaCertWithI mode r fe depth a b wtb
  else pure false

/-- Twin of `structUnitCert`. -/
@[specialize md r] def structUnitCertI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  let ta ← r.inferIO depth a
  let wta ← r.whnf depth ta
  match Expr.getAppFn wta with
  | .const T us' => do
    let Tn ← pure T
    match fe.find? Tn with
    | some (.indInfo cvT caps) => do
      let targs ← pure (Expr.getAppArgsC wta)
      if caps.unitlike = true ∧
          reservedBasisNames.contains Tn = false ∧
          targs.length = caps.unitParams ∧
          us'.length = cvT.levelParams.length then do
        let tb ← r.inferIO depth b
        let wtb ← r.whnf depth tb
        if ← r.defeq depth wta wtb then do
          -- the type-former telescope certificate (a certificate
          -- family: official's `is_def_eq_unit_like` stops at the
          -- defeq above); off at `.trusted`
          let tyT ← constTyAtM fe T Tn us'
          certAtI mode (iotaCertsI r fe depth false tyT targs)
        else pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- Twin of `etaCert` (the λ's pieces come pre-destructured, as in the
spec). -/
@[specialize mode md r] def etaCertI (r : CoreFnsI md) (_fe : FEnv md) (depth : Nat)
    (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (b : Expr md) :
    (CheckCM md) Bool := do
  let tb ← r.inferIO depth b
  let wtb ← r.whnf depth tb
  match wtb with
  | .forallE ty₂ _ m₂ => do
    -- prop-ness agreement checked LAST
    -- (task #161); see `etaCert`
    if ← r.defeq depth ty₂ ty₁ then do
      let fv ← pure (Expr.fvar depth ty₁)
      let b₁ ← inst1M body₁ fv
      let ba ← pure (Expr.app b fv)
      unless ← r.defeq (depth + 1) b₁ ba do return false
      if mode.verifiedChecks && !(m₁.pw == m₂.pw) then
        throw (.notImplemented "sort-annotation mismatch (eta)")
      pure true
    else pure false
  | _ => pure false

/-- Twin of `stuckIrrel`. -/
@[specialize mode md r] def stuckIrrelI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  if ← structEtaCertI mode r fe depth a b then pure true
  else if ← structEtaCertI mode r fe depth b a then pure true
  else if ← structUnitCertI mode r fe depth a b then pure true
  else proofIrrelI r fe depth a b

/-- Twin of `majorToCtor`. -/
@[specialize mode md r] def majorToCtorI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (_recName : Key md) (rules : List (RecRule md)) (major : Expr md) :
    (CheckCM md) (Expr md) := do
  if ← pure (isCtorAppC fe major) then pure major else
  match rules with
  | [rl] =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj cnP _cnF) =>
      match (cvj.type.piResult).getAppFn with
      | .const T _ =>
        match fe.find? T with
        | some (.indInfo cvT caps) =>
          if rl.k = true then do
            let tmaj₀ ← r.inferIO depth major
            let tmaj ← r.whnf depth tmaj₀
            match Expr.getAppFn tmaj with
            | .const T' ust =>
              if (← pure (T' == T)) ∧ cvj.levelParams.length = ust.length then do
                let margs ← pure (Expr.getAppArgsC tmaj)
                if cnP ≤ margs.length then do
                  let ctorI ← pure rl.ctor
                  let h ← pure (Expr.const ctorI ust)
                  let fab ← mkAppNM h (margs.take cnP)
                  if ← pure (Expr.wscopedBC depth fab &&
                      Expr.looseBVarsBounded 0 fab &&
                      Expr.leafGuard fab major) then do
                    -- synthetic-spine certification (task #71): a
                    -- fabricated constructor spine keeps the ungated
                    -- telescope certificate, relocated here from the
                    -- fire path
                    let tyCtor ← constTyAtM fe ctorI rl.ctor ust
                    -- (a certificate family; off at `.trusted`)
                    if ← certAtI mode (iotaCertsI r fe depth false tyCtor
                        (margs.take cnP)) then do
                      -- official `to_cnstr_when_K` fabrication type
                      -- check (load-bearing with the major-slot
                      -- certificate gated at nonzero motives, tasks
                      -- #49/#71; arena bad/098_ruleKbad) — runs in
                      -- both modes; `proofIrrelI` stays as the
                      -- soundness certificate, a certificate family
                      -- (official stops at the type check), off at
                      -- `.trusted`
                      let tfab ← r.inferIO depth fab
                      if ← r.defeq depth tmaj tfab then
                        if ← certAtI mode (proofIrrelI r fe depth fab major) then
                          pure fab
                        else pure major
                      else pure major
                    else pure major
                  else pure major
                else pure major
              else pure major
            | _ => pure major
          else if rl.eta = true then do
            let tmaj₀ ← r.inferIO depth major
            let tmaj ← r.whnf depth tmaj₀
            match Expr.getAppFn tmaj with
            | .const T' ust => do
              let margs ← pure (Expr.getAppArgsC tmaj)
              let ustL ← pure ust
              -- instantiated non-Prop guard, as in the spec body
              -- `majorToCtor` (task #61)
              if (← pure (T' == T)) ∧ margs.length = caps.etaParams ∧
                  ust.length = cvT.levelParams.length ∧
                  capsNeverZero cvT.levelParams ustL caps = true then do
                let TI ← pure T
                let projs ← projAppsI fe T TI ust margs major caps.etaFields
                let ctorI ← pure rl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs ++ projs)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then do
                  -- synthetic-spine certification, as in the K
                  -- branch (task #71)
                  let tyCtor ← constTyAtM fe ctorI rl.ctor ust
                  -- (a certificate family; off at `.trusted`)
                  if ← certAtI mode (iotaCertsI r fe depth false tyCtor
                      (margs ++ projs)) then do
                    if ← structEtaCertWithI mode r fe depth fab major
                        tmaj then
                      pure fab
                    else if caps.etaFields = 0 then
                      if ← proofIrrelI r fe depth fab major then
                        pure fab
                      else pure major
                    else pure major
                  else pure major
                else pure major
              else pure major
            | _ => pure major
          else if T = andName then do
            -- the `And`-only rescue, as in the spec body
            let tmaj₀ ← r.inferIO depth major
            let tmaj ← r.whnf depth tmaj₀
            match Expr.getAppFn tmaj with
            | .const T' ust => do
              let margs ← pure (Expr.getAppArgsC tmaj)
              if (← pure (T' == T)) ∧ margs.length = cnP ∧
                  cvj.levelParams.length = ust.length ∧
                  fe.andRescueSlotsF rl.ctor cnP ust = true then do
                let TI ← pure T
                let projs ← projNodesI TI major [0, 1]
                let ctorI ← pure rl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs ++ projs)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then do
                  let tyCtor ← constTyAtM fe ctorI rl.ctor ust
                  if ← certAtI mode (iotaCertsI r fe depth false tyCtor
                      (margs ++ projs)) then do
                    let tfab ← r.inferIO depth fab
                    if ← r.defeq depth tmaj tfab then
                      if ← certAtI mode (proofIrrelI r fe depth fab major) then
                        pure fab
                      else pure major
                    else pure major
                  else pure major
                else pure major
              else pure major
            | _ => pure major
          else pure major
        | _ => pure major
      | _ => pure major
    | _ => pure major
  | _ => pure major

/-- Twin of `litMajorToCtor`. -/
@[specialize md r] def litMajorToCtorI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (e : Expr md) :
    (CheckCM md) (Expr md) := do
  match e with
  | .lit (.strVal s) =>
    if strLitSupportedF fe then do
      let x ← pure (strLitToConstructor s)
      r.whnf depth x
    else pure e
  | _ => litToCtorIfNatI fe e

/-- Twin of `projLitToCtor`. -/
@[specialize md r] def projLitToCtorI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (e : Expr md) :
    (CheckCM md) (Expr md) := do
  match e with
  | .lit (.strVal s) =>
    if strLitSupportedF fe then do
      let x ← pure (strLitToConstructor s)
      r.whnf depth x
    else pure e
  | _ => pure e

/-- Twin of `prepareMajor`: the major's preparation in the official
order (K rescue on the raw major, then whnf and the literal
conversion; elsewhere whnf, literal, eta).  The K flag is the single
rule's stored bit, as in the spec (`recRuleK`). -/
@[specialize mode md r] def prepareMajorI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (recName : Key md) (rules : List (RecRule md)) (major : Expr md) :
    (CheckCM md) (Expr md) := do
  if recRuleK rules then do
    let majorK ← majorToCtorI mode r fe depth recName rules major
    let major₀ ← r.whnf depth majorK
    litMajorToCtorI r fe depth major₀
  else do
    let major₀ ← r.whnf depth major
    let major₁ ← litMajorToCtorI r fe depth major₀
    majorToCtorI mode r fe depth recName rules major₁

/-- The nested-rule pin instantiations (structural recursion;
the spec side is `(recFireComparands …).2`'s `List.map`). -/
def pinArgsI (lps : List LevelParam) (us : List Level) (args : List (Expr md))
    (t : Nat) : List (Expr md) → (CheckCM md) (List (Expr md))
  | [] => pure []
  | p :: ps => do
    let praw ← pure p
    let pi ← instLevelParamsM lps us praw
    let r ← instSpineM args t pi
    let rs ← pinArgsI lps us args t ps
    pure (r :: rs)

/-- The length of an application spine, without building its argument
list. -/
@[inline] def iotaNumArgs (e : Expr md) (n : Nat) : Nat := Expr.appSpineLen e n

/-- The arity pre-check of the ι step: `iotaRecI` returns `none`
unless the head is a stored recursor applied to exactly `majorIdx + 1`
arguments with the recursor's own number of levels
(`iotaRecI_of_arityOk_false`). -/
@[specialize md] def iotaArityOk (fe : @& FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI _ _) =>
      iotaNumArgs e 0 == mI + 1 && sameLen us cv.levelParams
    | _ => false
  | _ => false

/-- Shared guard, level/param comparison, and telescope certification of the
array-spine ι step (closure-free, zero intermediate `List` or `Array.extract`
allocations on plain rules). Returns `some (rl, margs)` when the rule fires. -/
@[specialize mode md r] def iotaCheckArrI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (c : Key md) (us : List Level) (cv : ConstantVal md) (mI rP : Nat)
    (rules : List (RecRule md)) (args : @& Array (Expr md)) (hmI : mI < args.size) :
    (CheckCM md) (Option (RecRule md × Array (Expr md))) := do
  let major ← prepareMajorI mode r fe depth c rules args[mI]
  match Expr.getAppFn major with
  | .const cj usj =>
    match fe.find? cj with
    | some (.ctorInfo cvj _ _) =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl =>
        if Expr.appSpineLen major 0 = rl.ctorParams + rl.nfields then
          if rl.fire = .inert then
            throw (.notImplemented
              "iota reduction over a nested auxiliary recursor rule")
          else do
            let margs := Expr.getAppArgsArr major
            let cmpLvls : List Level :=
              match rl.fire with
              | .nested lvls _ => lvls.map (Level.subst cv.levelParams us)
              | _ => substLevelParamsC cv.levelParams us cvj.levelParams
            if ← liftFueled "level comparison" (← isEquivListLM usj cmpLvls) then do
              let rP' := min rP (mI + 1)
              let paramsOk ←
                if rl.compareParams then
                  match rl.fire with
                  | .nested _ pins =>
                    let cmpArgs ← pinArgsI cv.levelParams us (args.extract 0 rP').toList (rP - 1) pins
                    defEqListI r fe depth (margs.extract 0 rl.ctorParams).toList cmpArgs
                  | _ =>
                    if mode.certs || Key.isProjFnShape c then
                      defEqArrSliceI r depth margs 0 rl.ctorParams args 0 (min rl.ctorParams (mI + 1))
                    else pure true
                else pure true
              if paramsOk then do
                let certsOk ←
                  if mode.certs then do
                    let tyRec ← constTyAtWithM c cv us
                    if ← iotaCertsArrPlusI r depth mode.betaGate tyRec args mI major then do
                      let tyCtor ← constTyAtWithM cj cvj usj
                      if ← iotaCertsArrI r depth mode.betaGate tyCtor margs margs.size then
                        iotaIndexOkArrI r depth mI rP rl.ctorParams tyCtor margs args
                      else pure false
                    else pure false
                  else pure true
                if certsOk then pure (some (rl, margs))
                else pure none
              else pure none
            else pure none
        else pure none
      | none => pure none
    | _ => pure none
  | _ => pure none

/-- Array-spine ι step (tasks #577, #591): builds the raw reduct expression
for `iotaRecI`. -/
@[specialize mode md r] def iotaRecArrI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (c : Key md) (us : List Level) (cv : ConstantVal md) (mI rP : Nat)
    (rules : List (RecRule md)) (args : @& Array (Expr md)) (hmI : mI < args.size) :
    (CheckCM md) (Option (Expr md)) := do
  match ← iotaCheckArrI mode r fe depth c us cv mI rP rules args hmI with
  | none => pure none
  | some (rl, margs) =>
    let rP' := min rP (mI + 1)
    let rhs ← ruleRhsAtWithM c rl.ctor cv rl us
    pure (some (Expr.mkAppRange (Expr.mkAppRange rhs args 0 rP') margs rl.ctorParams margs.size))

/-- Outcome of the stuck-spine ι step (B12 / con-leche #670):
* `none`: rule did not fire;
* `reduced e`: all `rP + rl.nfields` binders skip β-cert; substituted directly
  from the folded/peeled rule body with zero `.app` allocations;
* `app rhs vals`: `.lam` rule RHS with a checked binder, passed straight to
  `whnfAppI`/`betaPeelI` on `vals` with zero `.app` allocations;
* `raw e`: fallback raw reduct. -/
inductive IotaRes (md : Mode) where
  | none
  | reduced (e : Expr md)
  | app (rhs : Expr md) (vals : Array (Expr md))
  | raw (e : Expr md)

/-- Stuck-spine ι step with B12 direct ι-β reduction and prefix-folded rule
bodies (`ruleBodyAtWithM` + `iotaValsAt`), avoiding intermediate `.app`
allocations and redundant `betaPeel` round-trips. -/
@[specialize mode md r] def iotaRecStepArrI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (c : Key md) (us : List Level) (cv : ConstantVal md) (mI rP : Nat)
    (rules : List (RecRule md)) (e : Expr md) (args : @& Array (Expr md))
    (hmI : mI < args.size) : (CheckCM md) (IotaRes md) := do
  match ← iotaCheckArrI mode r fe depth c us cv mI rP rules args hmI with
  | none => pure .none
  | some (rl, margs) =>
    let rP' := min rP (mI + 1)
    if rP ≤ mI + 1 && allLamBetaSkip mode cv.levelParams us (rP + rl.nfields) rl.rhs then
      let pn := dropArgsC (args.size - rP) e
      if pn.looseBVarsBounded 0 then do
        let body ← ruleBodyAtWithM c rl.ctor cv rl rP us
        pure (.reduced (Expr.instantiateRev body (iotaValsAt pn args rP margs rl.ctorParams)))
      else
        let rawBody := lamBodyN (rP + rl.nfields) rl.rhs
        let body :=
          if isIdLevelSubstS cv.levelParams us || !rawBody.hasLP then rawBody
          else Expr.instLevelParams cv.levelParams us rawBody
        pure (.reduced (Expr.instantiateRev body (iotaVals args rP margs rl.ctorParams)))
    else do
      let rhs ← ruleRhsAtWithM c rl.ctor cv rl us
      match rhs with
      | .lam .. =>
        let vals := iotaVals args rP' margs rl.ctorParams
        if vals.size > 0 then pure (.app rhs vals)
        else pure (.raw rhs)
      | _ =>
        pure (.raw (Expr.mkAppRange (Expr.mkAppRange rhs args 0 rP') margs rl.ctorParams margs.size))

/-- Twin of `iotaRec`. -/
@[specialize mode md r] def iotaRecI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (e : Expr md) :
    (CheckCM md) (Option (Expr md)) :=
  match Expr.getAppFn e with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP rules) =>
      if Expr.appSpineLen e 0 = mI + 1 ∧ us.length = cv.levelParams.length then
        let args := Expr.getAppArgsArr e
        if hmI : mI < args.size then
          iotaRecArrI mode r fe depth c us cv mI rP rules args hmI
        else pure none
      else pure none
    | _ => pure none
  | _ => pure none

/-- Twin of `projCert`. -/
@[specialize md r] def projCertI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (lic : Bool)
    (c : Key md) (us : List Level) (args : List (Expr md)) : (CheckCM md) Bool := do
  let cn ← pure c
  match fe.find? cn with
  | some (.ctorInfo _ _ _) => do
    let tyC ← constTyAtM fe c cn us
    iotaCertsI r fe depth lic tyC args
  | _ => pure false

/-- Twin of `projCertAt`. -/
@[specialize md r] def projCertAtI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (verified lic : Bool)
    (c : Key md) (us : List Level) (args : List (Expr md)) : (CheckCM md) Bool :=
  if verified then projCertI r fe depth lic c us args else pure true

/-- Twin of `reduceProjCore`. -/
@[specialize mode md r] def reduceProjCoreI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (sn : Key md)
    (i : Nat) (c : Expr md) : (CheckCM md) (Option (Expr md)) := do
  let e' ← projLitToCtorI r fe depth c
  let snn ← pure sn
  match fe.findProj? snn i with
  | some entry =>
    match Expr.getAppFn e' with
    | .const k us => do
      let args ← pure (Expr.getAppArgsC e')
      if (← pure (k == entry.ctor)) ∧ i < entry.numFields ∧
          args.length = entry.numParams + entry.numFields ∧
          us.length = entry.levelParams.length ∧
          entry.fireOk us = true then do
        let bvar0 ← pure (Expr.mkBvar (md := md) 0)
        let arg := args.getD (entry.numParams + i) bvar0
        -- see the spec `reduceProjCore`
        if ← projCertAtI r fe depth mode.verifiedChecks mode.betaGate k us args then
          pure (some arg)
        else pure none
      else pure none
    | _ => pure none
  | none => pure none

/-- Is `e` its own head normal form and not a lambda?  A spine with such a
head can only reduce by ι at one prefix; otherwise it returns itself unchanged
by pointer (`whnfStuckI`, task #556 P-A). -/
@[inline] def isStuckHeadC : Expr md → Bool
  | .sort _ | .fvar .. | .forallE .. | .const .. | .lit _ => true
  | _ => false

mutual

/-- Bulk-beta argument loop on array spines (tasks #50, #577, #583): consume
`args[i:]` against the whnf'd head `v`.  A lambda head enters `betaPeelI`,
which peels over `args[s:i]` and substitutes directly with `instantiateRevRange`
(no list cells, no `instListM` memo traffic, no `.toArray`). -/
def whnfAppI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (k : Expr md → (CheckCM md) (Expr md))
    (v : Expr md) (args : @& Array (Expr md)) (i : Nat) : (CheckCM md) (Expr md) :=
  if hi : i < args.size then
    let a := args[i]
    match v with
    | .lam ty body mb =>
      if mode.betaSkip mb.pw then
        betaPeelI r fe depth k body i args (i + 1)
      else do
        let ta ← r.inferIO depth a
        if ← r.defeq depth ta ty then
          betaPeelI r fe depth k body i args (i + 1)
        else
          pure (Expr.mkAppRange (Expr.app v a) args (i + 1) args.size)
    | _ => do
      let fa := Expr.app v a
      match ← (if iotaArityOk fe fa then iotaRecI mode r fe depth fa
               else pure none) with
      | some e'' => do
        let v' ← k e''
        whnfAppI r fe depth k v' args (i + 1)
      | none => whnfAppI r fe depth k fa args (i + 1)
  else pure v
termination_by (args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

/-- Peel loop of `whnfAppI` (tasks #572, #583): `t` is the raw lambda body
after the binders consumed so far, whose arguments are the spine slice
`args[s:i]` (innermost last).  Substitutes straight from `args` via
`Expr.instantiateRevRange` without memoizing across calls (`instListM`). -/
def betaPeelI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (k : Expr md → (CheckCM md) (Expr md))
    (t : Expr md) (s : Nat) (args : @& Array (Expr md)) (i : Nat) : (CheckCM md) (Expr md) :=
  if hi : i < args.size then
    let a := args[i]
    match t with
    | .lam ty body mb =>
      if mode.betaSkip mb.pw then
        betaPeelI r fe depth k body s args (i + 1)
      else do
        let ty' := Expr.instantiateRevRange ty args s i
        let ta ← r.inferIO depth a
        if ← r.defeq depth ta ty' then
          betaPeelI r fe depth k body s args (i + 1)
        else
          let f' := Expr.instantiateRevRange t args s i
          pure (Expr.mkAppRange (Expr.app f' a) args (i + 1) args.size)
    | _ => do
      let e' := Expr.instantiateRevRange t args s i
      let v ← k e'
      whnfAppI r fe depth k v args i
  else do
    let e' := Expr.instantiateRevRange t args s i
    k e'
termination_by (args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

end

/-- Stuck-spine fast path (task #556 P-A, #577, #591): a spine `e` whose head
`h` satisfies `isStuckHeadC h` is tried for ι once at `mI + 1` if `h` is a
stored recursor with enough arguments, and otherwise returns `e` itself by
pointer without allocating an argument array or rebuilding the spine. -/
def whnfStuckI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (k : Expr md → (CheckCM md) (Expr md)) (h e : Expr md) : (CheckCM md) (Expr md) :=
  match h with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP rules) =>
      if us.length = cv.levelParams.length ∧ mI + 1 ≤ Expr.appSpineLen e 0 then
        let args := Expr.getAppArgsArr e
        if hmI : mI < args.size then do
          match ← iotaRecStepArrI mode r fe depth c us cv mI rP rules e args hmI with
          | .reduced e'' | .raw e'' =>
            if mI + 1 == args.size then k e''
            else do
              let v' ← k e''
              whnfAppI mode r fe depth k v' args (mI + 1)
          | .app rhs vals =>
            if mI + 1 == args.size then whnfAppI mode r fe depth k rhs vals 0
            else do
              let v' ← whnfAppI mode r fe depth k rhs vals 0
              whnfAppI mode r fe depth k v' args (mI + 1)
          | .none => pure e
        else pure e
      else pure e
    | _ => pure e
  | _ => pure e

/-- One head-normalization step of `whnfCoreBody` (beta, iota,
projection) with the loop's continuation `k` abstracted, in the
open-recursion style of the whole module; `cheap` is the official
`cheap_proj` flag (see `whnfCoreBody`). -/
def whnfCoreStepI (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool) (depth : Nat)
    (k : Expr md → (CheckCM md) (Expr md)) (e : Expr md) : (CheckCM md) (Expr md) := do
    match e with
    | .sort _ | .fvar .. | .forallE ..
    | .lam .. | .const .. | .lit _ => pure e
    | .app _ _ =>
      let h := Expr.getAppFn e
      if isStuckHeadC h then whnfStuckI mode r fe depth k h e
      else do
        let args := Expr.getAppArgsArr e
        let v ← r.whnfCore cheap depth h
        whnfAppI mode r fe depth k v args 0
    | .proj sn i pe => do
      let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
      match ← reduceProjCoreI mode r fe depth sn i c with
      | some m' => k m'
      | none => pure e
    | .letE _ _ _ _ =>
      throw (.internal "whnfCore: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "whnf beyond the supported fragment")

/-- Twin of `whnfCoreLoop`: iterate `whnfCoreStepI` on its own step
budget. -/
def whnfCoreLoopI (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool) (depth : Nat) :
    Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnfCore loop")
  | n + 1, e =>
    whnfCoreStepI mode r fe cheap depth (whnfCoreLoopI r fe cheap depth n) e

/-! ### The reduction loops' executed forms (native stack)

`whnfCoreLoopI` and `whnfLoopI` hand the loop to the step
as a continuation `k`, and the step calls `k` from inside its body.  The
call goes through a closure (`lean_apply` and a boxed wrapper), which the
C compiler does not turn into a jump, so every reduction step kept two to
three native frames: a chain of 52,000 unfoldings of one-line definitions
overflowed an 8 MiB stack, 13,000 a 2 MiB one, although the steps are
iteration and charge no recursion-depth budget.

Each loop's executed form (`…LoopFast`) runs a twin of the step
(`…StepR`) that *returns* what the step would hand to `k` at a tail call
(`LoopStep.next`) or the step's own answer (`.done`),
and continues by a self tail call, which the compiler emits as a loop.
The twin is the step's text with each tail call `k x` replaced by
`pure (.next x)` and each answer `y` by `pure (.done y)`.  `…Step_factor`
proves `step k = stepR >>= run k` for every `k`, so the executed form is
the loop by induction on the fuel (`…LoopI_eq_…LoopFast`, swapped in by
`@[csimp]`; each depends on the standard axioms only).  The
specifications and every statement about them are unchanged; the fuels
stay, as step bounds.

`whnfCoreStepI` also calls `k` where it is not the step's last action:
`whnfAppI` after an ι reduction with arguments left over, and `betaPeelI`
when the peeled body is not a λ while arguments remain.  There the
normalised head is needed before the spine continues, so the call is
nesting, not iteration: the twin keeps it (`whnfAppR`, `betaPeelR` take
`k` and call it), and it is bounded by the loop's fuel, as before.  An
ι reduction with no argument left over is a tail call
(`k e >>= pure = k e`) and iterates. -/

/-- What one step of `whnfCoreLoopI` or `whnfLoopI` decides: continue the
loop on `e` (the step's tail call of its continuation), or stop with `x`. -/
inductive LoopStep (α : Type) where
  | next (e : α)
  | done (x : α)

/-- Resume the loop's continuation from a step's decision. -/
@[inline] def LoopStep.run {md : Mode} (k : Expr md → (CheckCM md) (Expr md)) :
    LoopStep (Expr md) → (CheckCM md) (Expr md)
  | .next e => k e
  | .done x => pure x

namespace LoopStep

/-! Monad facts the factorisations use (any lawful monad). -/

theorem bind_congr {m : Type → Type} [Monad m] {α β : Type} (x : m α) {f g : α → m β}
    (h : ∀ a, f a = g a) : x >>= f = x >>= g := by
  rw [funext h]

theorem bind_factor {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type} {x : m α}
    {g : α → m γ} {g' : α → m β} {f : β → m γ} (h : ∀ a, g a = g' a >>= f) :
    x >>= g = (x >>= g') >>= f := by
  rw [bind_assoc, funext h]

theorem ite_factor {m : Type → Type} [Monad m] {α β : Type} {c : Prop} [Decidable c]
    {A B : m β} {A' B' : m α} {f : α → m β}
    (h₁ : c → A = A' >>= f) (h₂ : ¬c → B = B' >>= f) :
    (if c then A else B) = (if c then A' else B') >>= f := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact h₁ h
  · simp only [h, ↓reduceIte]; exact h₂ h

theorem ite_bind {m : Type → Type} [Monad m] {α β : Type} {c : Prop} [Decidable c]
    (x y : m α) (f : α → m β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by
  split <;> rfl

theorem bind_pure_eta {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (x : m α) :
    (x >>= fun a => pure a) = x := bind_pure x

theorem throw_bind {md : Mode} {α β : Type} (e : CheckError md) (f : α → (CheckCM md) β) :
    (throw e : (CheckCM md) α) >>= f = throw e := rfl

end LoopStep

/-- Close a leaf of a factorisation (`orig = stepR >>= run k`). -/
local macro "loop_factor_close" : tactic => `(tactic| first
  | rfl
  | (simp only [pure_bind, bind_assoc, bind_pure, LoopStep.bind_pure_eta, LoopStep.throw_bind,
      LoopStep.run]; done))

/-- One step of a factorisation: close the goal, or match one conditional
or bind the two sides share. -/
local macro "loop_factor_step" : tactic => `(tactic| first
  | loop_factor_close
  | (refine LoopStep.ite_factor (fun _ => ?_) (fun _ => ?_))
  | (refine ite_congr rfl (fun _ => ?_) (fun _ => ?_))
  | (refine LoopStep.bind_congr _ (fun _ => ?_))
  | (refine LoopStep.bind_factor (fun _ => ?_)))

/-- Is `e`'s application head a stored recursor in `fe`? Checked once in
`whnfAppR` and `whnfCoreStepR` so non-recursor spines skip O(k²) `iotaArityOk`
scans and exit directly. -/
@[inline, specialize md] def headIsRec (fe : @& FEnv md) (e : @& Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const c _ =>
    match fe.find? c with
    | some (.recInfo ..) => true
    | _ => false
  | _ => false

theorem reApplySpine_getAppFn :
    ∀ (e : Expr md), Expr.reApplySpine (Expr.getAppFn e) e = e
  | .app f a => by
    simp only [Expr.getAppFn, Expr.reApplySpine]
    rw [reApplySpine_getAppFn f]; rfl
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lam .. | .forallE ..
  | .letE .. | .lit _ | .proj .. => rfl

private theorem appSpineLen_add' :
    ∀ (e : Expr md) (n : Nat), Expr.appSpineLen e n = Expr.appSpineLen e 0 + n
  | .app f _, n => by
    simp only [Expr.appSpineLen]
    rw [appSpineLen_add' f (n + 1), appSpineLen_add' f 1]; omega
  | .bvar _, _ | .fvar .., _ | .sort _, _ | .const .., _ | .lam .., _ | .forallE .., _
  | .letE .., _ | .lit _, _ | .proj .., _ => by
    simp only [Expr.appSpineLen, Nat.zero_add]

private theorem list_drop_set_self {α : Type} :
    ∀ (l : List α) (i : Nat) (a : α), i < l.length →
      (l.set i a).drop i = a :: l.drop (i + 1)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, a, h => list_drop_set_self xs i a (by simpa using h)
  | [], _, _, h => nomatch h

private theorem getAppArgsArrGo_toList' :
    ∀ (e : Expr md) (i : Nat) (acc : Array (Expr md)),
      i = Expr.appSpineLen e 0 → i ≤ acc.size →
      (Expr.getAppArgsArrGo e i acc).toList = Expr.getAppArgs e ++ acc.toList.drop i
  | .app f a, i + 1, acc, hi, hle => by
    have hfl : i = Expr.appSpineLen f 0 := by
      simp only [Expr.appSpineLen] at hi; rw [appSpineLen_add'] at hi; omega
    have hacc' : i ≤ (acc.set! i a).size := by
      simp only [Array.set!, Array.size_setIfInBounds]; omega
    rw [Expr.getAppArgsArrGo, getAppArgsArrGo_toList' f i (acc.set! i a) hfl hacc']
    have hlt : i < acc.toList.length := by simp; omega
    have hdrop : (acc.set! i a).toList.drop i = a :: acc.toList.drop (i + 1) := by
      rw [Array.set!, Array.toList_setIfInBounds]
      exact list_drop_set_self acc.toList i a hlt
    rw [hdrop, Expr.getAppArgs, List.append_assoc, List.singleton_append]
  | .app f _, 0, _, hi, _ => by
    simp only [Expr.appSpineLen] at hi; rw [appSpineLen_add'] at hi; omega
  | .bvar _, 0, acc, _, _ | .fvar .., 0, acc, _, _ | .sort _, 0, acc, _, _
  | .const .., 0, acc, _, _ | .lam .., 0, acc, _, _ | .forallE .., 0, acc, _, _
  | .letE .., 0, acc, _, _ | .lit _, 0, acc, _, _ | .proj .., 0, acc, _, _ => by
    simp [Expr.getAppArgsArrGo, Expr.getAppArgs]
  | .bvar _, _ + 1, _, hi, _ | .fvar .., _ + 1, _, hi, _ | .sort _, _ + 1, _, hi, _
  | .const .., _ + 1, _, hi, _ | .lam .., _ + 1, _, hi, _ | .forallE .., _ + 1, _, hi, _
  | .letE .., _ + 1, _, hi, _ | .lit _, _ + 1, _, hi, _ | .proj .., _ + 1, _, hi, _ => by
    simp [Expr.appSpineLen] at hi

private theorem getAppArgsArr_toList' (e : Expr md) :
    (Expr.getAppArgsArr e).toList = Expr.getAppArgs e := by
  unfold Expr.getAppArgsArr
  have h := getAppArgsArrGo_toList' e (Expr.appSpineLen e 0)
    (Array.replicate (Expr.appSpineLen e 0) e) rfl (by simp)
  rw [h]
  have hdrop : (Array.replicate (Expr.appSpineLen e 0) e).toList.drop (Expr.appSpineLen e 0) = [] := by
    apply List.drop_eq_nil_of_le; simp
  rw [hdrop, List.append_nil]

private theorem mkAppRange_eq_foldl (f : Expr md) (args : Array (Expr md)) (i : Nat) :
    Expr.mkAppRange f args i args.size = (args.toList.drop i).foldl Expr.app f := by
  rw [Expr.mkAppRange]
  by_cases hi : i < args.size
  · rw [dite_eq_left ⟨hi, hi⟩]
    have hlt : i < args.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hlt, List.foldl_cons]
    exact mkAppRange_eq_foldl (Expr.app f args[i]) args (i + 1)
  · rw [dite_eq_right (fun h => hi h.1)]
    have hge : args.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
termination_by args.size - i

private theorem foldl_app_getAppArgs_eq_reApplySpine (v : Expr md) :
    ∀ (e : Expr md), (Expr.getAppArgs e).foldl Expr.app v = Expr.reApplySpine v e
  | .app f a => by
    simp only [Expr.getAppArgs, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Expr.reApplySpine]
    rw [foldl_app_getAppArgs_eq_reApplySpine v f]; rfl
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lam .. | .forallE ..
  | .letE .. | .lit _ | .proj .. => rfl

private theorem mkAppRange_getAppArgsArr_eq_reApplySpine (v e : Expr md) :
    Expr.mkAppRange v (Expr.getAppArgsArr e) 0 (Expr.getAppArgsArr e).size =
      Expr.reApplySpine v e := by
  rw [mkAppRange_eq_foldl, List.drop_zero, getAppArgsArr_toList',
    foldl_app_getAppArgs_eq_reApplySpine]

private theorem instantiateRevP_singleton (a : Expr md) :
    ∀ (e : Expr md) (d : Nat),
      Expr.instantiateRevP #[a] 1 e 1 d = Expr.instantiate1P a e d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    by_cases hcut : (Expr.bvar (md := md) i).bvarB ≤ d
    · simp [hcut]
    · simp only [Nat.one_ne_zero, ↓reduceIte, hcut]
      by_cases hi : i < d
      · have hne : ¬ i = d := by omega
        have hng : ¬ i > d := by omega
        simp [hi, hne, hng]
      · by_cases heq : i = d
        · subst heq; simp
        · have hgt : i > d := by omega
          have hnotlt : ¬ i - d < 1 := by omega
          simp [hi, hnotlt, heq, hgt]
  | fvar _ _ _ | sort _ | const _ _ | lit _ =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    simp
  | app f x ihf ihx =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    by_cases hcut : (Expr.app f x).bvarB ≤ d
    · simp [hcut]
    · simp only [Nat.one_ne_zero, ↓reduceIte, hcut, ihf d, ihx d]
  | lam ty b m iht ihb =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    by_cases hcut : (Expr.lam ty b m).bvarB ≤ d
    · simp [hcut]
    · simp only [Nat.one_ne_zero, ↓reduceIte, hcut, iht d, ihb (d + 1)]
  | forallE ty b m iht ihb =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    by_cases hcut : (Expr.forallE ty b m).bvarB ≤ d
    · simp [hcut]
    · simp only [Nat.one_ne_zero, ↓reduceIte, hcut, iht d, ihb (d + 1)]
  | letE ty v b l iht ihv ihb =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    by_cases hcut : (Expr.letE ty v b l).bvarB ≤ d
    · simp [hcut]
    · simp only [Nat.one_ne_zero, ↓reduceIte, hcut, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ih =>
    intro d
    rw [Expr.instantiateRevP.eq_def, Expr.instantiate1P.eq_def]
    by_cases hcut : (Expr.proj s i sub).bvarB ≤ d
    · simp [hcut]
    · simp only [Nat.one_ne_zero, ↓reduceIte, hcut, ih d]

private theorem instantiateRevRange_single (body a : Expr md) :
    Expr.instantiateRevRange body #[a] 0 1 = Expr.instantiate1C body a 0 := by
  have hsz : #[a].size = 1 := rfl
  unfold Expr.instantiateRevRange Expr.instantiate1C
  simp only [hsz, Nat.min_self, Nat.sub_zero, Nat.one_ne_zero, ↓reduceDIte]
  split
  · rfl
  · rw [Expr.resTerm_eq, Expr.resTerm_eq]
    exact instantiateRevP_singleton a body 0

private theorem whnfAppI_nonLam_nonRec (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (k : Expr md → (CheckCM md) (Expr md)) (v : Expr md) (args : Array (Expr md)) (i : Nat)
    (hnl : ∀ ty body mb, v ≠ .lam ty body mb) (hnr : headIsRec fe v = false) :
    whnfAppI mode r fe depth k v args i = pure (Expr.mkAppRange v args i args.size) := by
  rw [whnfAppI, Expr.mkAppRange]
  by_cases hi : i < args.size
  · rw [dite_eq_left hi, dite_eq_left ⟨hi, hi⟩]
    have hiota : iotaArityOk fe (Expr.app v args[i]) = false := by
      unfold iotaArityOk
      unfold headIsRec at hnr
      simp only [Expr.getAppFn]
      cases hg : Expr.getAppFn v with
      | const c us =>
        rw [hg] at hnr
        dsimp only at hnr ⊢
        cases hfc : fe.find? c with
        | none => rfl
        | some ci =>
          rw [hfc] at hnr
          cases ci with
          | recInfo _ _ _ _ => exact nomatch hnr
          | _ => rfl
      | _ => rfl
    cases v
    case lam ty body mb => exact absurd rfl (hnl ty body mb)
    all_goals
      simp only [hiota, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact whnfAppI_nonLam_nonRec r fe depth k _ args (i + 1) (fun _ _ _ h => by cases h) hnr
  · rw [dite_eq_right hi, dite_eq_right (fun h => hi h.1)]
termination_by args.size - i

mutual

/-- `whnfAppI`'s closure-free twin for the executed loop on array spines:
passes remaining loop fuel `n` directly and calls `whnfCoreLoopFast` statically
instead of allocating a continuation closure per loop step.  Checks `headIsRec`
once on non-λ heads to avoid O(k²) `iotaArityOk` rescans. -/
@[specialize mode md r] def whnfAppR (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (v : Expr md) (args : @& Array (Expr md)) (i : Nat) :
    (CheckCM md) (LoopStep (Expr md)) :=
  if hi : i < args.size then
    let a := args[i]
    match v with
    | .lam ty body mb =>
      if mode.betaSkip mb.pw then
        betaPeelR r fe cheap depth n body i args (i + 1)
      else do
        let ta ← r.inferIO depth a
        if ← r.defeq depth ta ty then
          betaPeelR r fe cheap depth n body i args (i + 1)
        else
          pure (.done (Expr.mkAppRange (Expr.app v a) args (i + 1) args.size))
    | _ =>
      if headIsRec fe v then do
        let fa := Expr.app v a
        match ← (if iotaArityOk fe fa then iotaRecI mode r fe depth fa
                 else pure none) with
        | some e'' =>
          if i + 1 == args.size then pure (.next e'')
          else do
            let v' ← whnfCoreLoopFast r fe cheap depth n e''
            whnfAppR r fe cheap depth n v' args (i + 1)
        | none => whnfAppR r fe cheap depth n fa args (i + 1)
      else
        pure (.done (Expr.mkAppRange v args i args.size))
  else pure (.done v)
termination_by (n, 1, args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `betaPeelI`'s closure-free twin for the executed loop on array spines. -/
@[specialize mode md r] def betaPeelR (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (t : Expr md) (s : Nat) (args : @& Array (Expr md)) (i : Nat) :
    (CheckCM md) (LoopStep (Expr md)) :=
  if hi : i < args.size then
    let a := args[i]
    match t with
    | .lam ty body mb =>
      if mode.betaSkip mb.pw then
        betaPeelR r fe cheap depth n body s args (i + 1)
      else do
        let ty' := Expr.instantiateRevRange ty args s i
        let ta ← r.inferIO depth a
        if ← r.defeq depth ta ty' then
          betaPeelR r fe cheap depth n body s args (i + 1)
        else
          let f' := Expr.instantiateRevRange t args s i
          pure (.done (Expr.mkAppRange (Expr.app f' a) args (i + 1) args.size))
    | _ => do
      let e' := Expr.instantiateRevRange t args s i
      let v ← whnfCoreLoopFast r fe cheap depth n e'
      whnfAppR r fe cheap depth n v args i
  else
    let e' := Expr.instantiateRevRange t args s i
    pure (.next e')
termination_by (n, 1, args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `whnfStuckI`'s closure-free twin for the executed loop. -/
@[specialize mode md r] def whnfStuckR (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (h e : Expr md) :
    (CheckCM md) (LoopStep (Expr md)) :=
  match h with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP rules) =>
      if sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0 then
        let args := Expr.getAppArgsArr e
        if hmI : mI < args.size then do
          match ← iotaRecStepArrI mode r fe depth c us cv mI rP rules e args hmI with
          | .reduced e'' | .raw e'' =>
            if mI + 1 == args.size then pure (.next e'')
            else do
              let v' ← whnfCoreLoopFast r fe cheap depth n e''
              whnfAppR r fe cheap depth n v' args (mI + 1)
          | .app rhs vals =>
            if mI + 1 == args.size then whnfAppR r fe cheap depth n rhs vals 0
            else do
              let step ← whnfAppR r fe cheap depth n rhs vals 0
              let v' ← LoopStep.run (whnfCoreLoopFast r fe cheap depth n) step
              whnfAppR r fe cheap depth n v' args (mI + 1)
          | .none => pure (.done e)
        else pure (.done e)
      else pure (.done e)
    | _ => pure (.done e)
  | _ => pure (.done e)
termination_by (n, 2, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

/-- `whnfCoreStepI`'s closure-free twin for the executed loop: the projection's
tail call returns `.next`, 1-arg λ applications skip `#[a]` allocation, and
non-stuck spines normalize `h` before `Expr.getAppArgsArr e` so unchanged
non-λ non-recursor heads (e.g. stuck `.proj`) short-circuit by pointer identity
(`reusePtr1`) with zero array or `Expr.app` allocations. -/
@[specialize mode md r] def whnfCoreStepR (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (e : Expr md) :
    (CheckCM md) (LoopStep (Expr md)) := do
    match he : e with
    | .sort _ | .fvar .. | .forallE ..
    | .lam .. | .const .. | .lit _ => pure (.done e)
    | .app f a =>
      match f with
      | .lam _ _ _ => do
        let v ← r.whnfCore cheap depth f
        match v with
        | .lam ty' body' mb' =>
          if mode.betaSkip mb'.pw then
            pure (.next (Expr.instantiate1C body' a 0))
          else do
            let ta ← r.inferIO depth a
            if ← r.defeq depth ta ty' then
              pure (.next (Expr.instantiate1C body' a 0))
            else
              pure (.done (Expr.app v a))
        | _ => whnfAppR r fe cheap depth n v #[a] 0
      | _ =>
        let h := Expr.getAppFn f
        if isStuckHeadC h then whnfStuckR r fe cheap depth n h e
        else do
          let v ← r.whnfCore cheap depth h
          match v with
          | .lam .. =>
            let args := Expr.getAppArgsArr e
            whnfAppR r fe cheap depth n v args 0
          | _ =>
            if headIsRec fe v then
              let args := Expr.getAppArgsArr e
              whnfAppR r fe cheap depth n v args 0
            else
              let res :=
                (Expr.reusePtr1 (y := Expr.reApplySpine v e) h v Expr.ptrDecFast
                  (fun hv => ⟨e, by rw [hv, he]; exact (reApplySpine_getAppFn (.app f a)).symm⟩)
                  (fun _ => ⟨Expr.reApplySpine v e, rfl⟩)).1
              pure (.done res)
    | .proj sn i pe => do
      let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
      match ← reduceProjCoreI mode r fe depth sn i c with
      | some m' => pure (.next m')
      | none => pure (.done e)
    | .letE _ _ _ _ =>
      throw (.internal "whnfCore: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "whnf beyond the supported fragment")
termination_by (n, 3, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

/-- `whnfCoreLoopI`'s executed form: closure-free step twin followed by a self
tail call (compiled to a tight C loop with zero closure allocations). -/
@[specialize mode md r] def whnfCoreLoopFast (r : CoreFnsI md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) : Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnfCore loop")
  | n + 1, e => do
    match ← whnfCoreStepR r fe cheap depth n e with
    | .next e' => whnfCoreLoopFast r fe cheap depth n e'
    | .done x => pure x
termination_by n _ => (n, 0, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; omega)

end

mutual

/-- `whnfAppI` at `k := whnfCoreLoopFast ... n` factors through `whnfAppR`. -/
theorem whnfAppI_factor (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool) (depth n : Nat)
    (v : Expr md) (args : Array (Expr md)) (i : Nat) :
    whnfAppI mode r fe depth (whnfCoreLoopFast mode r fe cheap depth n) v args i =
      whnfAppR mode r fe cheap depth n v args i >>=
        LoopStep.run (whnfCoreLoopFast mode r fe cheap depth n) := by
  by_cases hi : i < args.size
  · by_cases hrec : headIsRec fe v = true
    · cases v
      case lam ty body mb =>
        rw [whnfAppI, whnfAppR, dite_eq_left hi, dite_eq_left hi]
        dsimp only
        simp only [LoopStep.ite_bind, bind_assoc]
        refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
        · exact betaPeelI_factor r fe cheap depth n body i args (i + 1)
        · refine congrArg _ (funext fun ta => ?_)
          refine congrArg _ (funext fun c => ?_)
          refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
          · exact betaPeelI_factor r fe cheap depth n body i args (i + 1)
          · simp [LoopStep.run]
      all_goals
        rw [whnfAppI, whnfAppR, dite_eq_left hi, dite_eq_left hi]
        dsimp only
        rw [ite_eq_left hrec]
        simp only [bind_assoc]
        refine congrArg _ (funext fun o => ?_)
        cases o with
        | some e'' =>
          simp only [LoopStep.ite_bind, bind_assoc]
          by_cases h : (i + 1 == args.size) = true
          · rw [ite_eq_left h]
            have hge : ¬ i + 1 < args.size := by simp at h; omega
            simp only [LoopStep.run, pure_bind]
            have hfn : (fun v' => whnfAppI mode r fe depth
                (whnfCoreLoopFast mode r fe cheap depth n) v' args (i + 1)) = pure :=
              funext fun v' => by rw [whnfAppI, dite_eq_right hge]
            rw [hfn, bind_pure]
          · rw [ite_eq_right h]
            exact congrArg _ (funext fun v' => whnfAppI_factor r fe cheap depth n v' args (i + 1))
        | none => exact whnfAppI_factor r fe cheap depth n _ args (i + 1)
    · cases v
      case lam ty body mb =>
        rw [whnfAppI, whnfAppR, dite_eq_left hi, dite_eq_left hi]
        dsimp only
        simp only [LoopStep.ite_bind, bind_assoc]
        refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
        · exact betaPeelI_factor r fe cheap depth n body i args (i + 1)
        · refine congrArg _ (funext fun ta => ?_)
          refine congrArg _ (funext fun c => ?_)
          refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
          · exact betaPeelI_factor r fe cheap depth n body i args (i + 1)
          · simp [LoopStep.run]
      all_goals
        rw [whnfAppR, dite_eq_left hi]
        dsimp only
        rw [ite_eq_right hrec]
        have hnr : headIsRec fe _ = false := Bool.eq_false_iff.mpr hrec
        rw [whnfAppI_nonLam_nonRec mode r fe depth _ _ args i (fun _ _ _ h => by cases h) hnr]
        simp [LoopStep.run]
  · rw [whnfAppI, whnfAppR, dite_eq_right hi, dite_eq_right hi]
    simp [LoopStep.run]
termination_by (args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

/-- `betaPeelI` at `k := whnfCoreLoopFast ... n` factors through `betaPeelR`. -/
theorem betaPeelI_factor (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool) (depth n : Nat)
    (t : Expr md) (s : Nat) (args : Array (Expr md)) (i : Nat) :
    betaPeelI mode r fe depth (whnfCoreLoopFast mode r fe cheap depth n) t s args i =
      betaPeelR mode r fe cheap depth n t s args i >>=
        LoopStep.run (whnfCoreLoopFast mode r fe cheap depth n) := by
  rw [betaPeelI, betaPeelR]
  by_cases hi : i < args.size
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    cases t
    case lam ty body mb =>
      simp only [LoopStep.ite_bind, bind_assoc]
      refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
      · exact betaPeelI_factor r fe cheap depth n body s args (i + 1)
      · refine congrArg _ (funext fun ta => ?_)
        refine congrArg _ (funext fun c => ?_)
        refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
        · exact betaPeelI_factor r fe cheap depth n body s args (i + 1)
        · simp [LoopStep.run]
    all_goals
      simp only [bind_assoc]
      exact congrArg _ (funext fun v => whnfAppI_factor r fe cheap depth n v args i)
  · rw [dite_eq_right hi, dite_eq_right hi]
    simp [LoopStep.run]
termination_by (args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp)

end

/-- `whnfStuckI` at `k := whnfCoreLoopFast ... n` factors through `whnfStuckR`. -/
theorem whnfStuckI_factor (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool) (depth n : Nat)
    (h e : Expr md) :
    whnfStuckI mode r fe depth (whnfCoreLoopFast mode r fe cheap depth n) h e =
      whnfStuckR mode r fe cheap depth n h e >>=
        LoopStep.run (whnfCoreLoopFast mode r fe cheap depth n) := by
  unfold whnfStuckI whnfStuckR
  cases h
  case const c us =>
    dsimp only
    cases fe.find? c with
    | none => simp [LoopStep.run]
    | some ci =>
      cases ci with
      | recInfo cv mI rP rules =>
        dsimp only
        simp only [sameLen_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        split
        · split
          · simp only [bind_assoc]
            refine congrArg _ (funext fun o => ?_)
            cases o with
            | none => simp [LoopStep.run]
            | reduced e'' =>
              simp only [LoopStep.ite_bind, bind_assoc]
              refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
              · simp [LoopStep.run]
              · exact congrArg _ (funext fun v' =>
                  whnfAppI_factor mode r fe cheap depth n v' _ (mI + 1))
            | raw e'' =>
              simp only [LoopStep.ite_bind, bind_assoc]
              refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
              · simp [LoopStep.run]
              · exact congrArg _ (funext fun v' =>
                  whnfAppI_factor mode r fe cheap depth n v' _ (mI + 1))
            | app rhs vals =>
              simp only [LoopStep.ite_bind, bind_assoc]
              refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
              · exact whnfAppI_factor mode r fe cheap depth n rhs vals 0
              · rw [whnfAppI_factor mode r fe cheap depth n rhs vals 0, bind_assoc]
                refine congrArg _ (funext fun step => ?_)
                exact congrArg _ (funext fun v' =>
                  whnfAppI_factor mode r fe cheap depth n v' _ (mI + 1))
          · simp [LoopStep.run]
        · simp [LoopStep.run]
      | _ => simp [LoopStep.run]
  all_goals simp [LoopStep.run]

/-- `whnfCoreStepI` at `k := whnfCoreLoopFast ... n` factors through `whnfCoreStepR`. -/
theorem whnfCoreStepI_factor (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool) (depth n : Nat)
    (e : Expr md) :
    whnfCoreStepI mode r fe cheap depth (whnfCoreLoopFast mode r fe cheap depth n) e =
      whnfCoreStepR mode r fe cheap depth n e >>=
        LoopStep.run (whnfCoreLoopFast mode r fe cheap depth n) := by
  cases e
  case app f a =>
    cases hs : isStuckHeadC (Expr.getAppFn f) with
    | true =>
      cases f
      case lam ty body mb =>
        simp [Expr.getAppFn, isStuckHeadC] at hs
      all_goals
        simp only [Expr.getAppFn] at hs
        simp only [whnfCoreStepI, whnfCoreStepR, Expr.getAppFn, hs, ↓reduceIte]
        exact whnfStuckI_factor mode r fe cheap depth n _ _
    | false =>
      cases f
      case lam ty body mb =>
        simp only [whnfCoreStepI, whnfCoreStepR, Expr.getAppFn, isStuckHeadC,
          Bool.false_eq_true, ↓reduceIte, bind_assoc]
        have hargs : Expr.getAppArgsArr (Expr.app (.lam ty body mb) a) = #[a] := by
          unfold Expr.getAppArgsArr
          simp only [Expr.appSpineLen, Expr.getAppArgsArrGo]
          rfl
        rw [hargs]
        refine congrArg _ (funext fun v => ?_)
        cases v
        case lam ty' body' mb' =>
          have hsz : #[a].size = 1 := rfl
          have hget : (#[a])[0] = a := rfl
          have hpeel : betaPeelI mode r fe depth (whnfCoreLoopFast mode r fe cheap depth n)
              body' 0 #[a] 1 =
              whnfCoreLoopFast mode r fe cheap depth n (Expr.instantiate1C body' a 0) := by
            rw [betaPeelI, dite_eq_right (by simp [hsz]), instantiateRevRange_single]
          have hmk : Expr.mkAppRange (Expr.app (.lam ty' body' mb') a) #[a] 1 #[a].size =
              Expr.app (.lam ty' body' mb') a := by
            rw [Expr.mkAppRange, dite_eq_right (by simp [hsz])]
          rw [whnfAppI, dite_eq_left (by simp [hsz])]
          dsimp only [hget]
          simp only [LoopStep.ite_bind, bind_assoc]
          refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
          · rw [hpeel]; simp [LoopStep.run]
          · refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
            refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
            · rw [hpeel]; simp [LoopStep.run]
            · simp only [hget, Nat.zero_add, hmk, pure_bind]; rfl
        all_goals
          exact whnfAppI_factor mode r fe cheap depth n _ #[a] 0
      all_goals
        simp only [Expr.getAppFn] at hs
        simp only [whnfCoreStepI, whnfCoreStepR, Expr.getAppFn, hs, Bool.false_eq_true, ↓reduceIte,
          bind_assoc]
        refine congrArg _ (funext fun v => ?_)
        by_cases hrec : headIsRec fe v = true
        · cases v
          case lam ty' body' mb' =>
            exact whnfAppI_factor mode r fe cheap depth n (.lam ty' body' mb') _ 0
          all_goals
            dsimp only
            rw [ite_eq_left hrec]
            exact whnfAppI_factor mode r fe cheap depth n _ _ 0
        · cases v
          case lam ty' body' mb' =>
            exact whnfAppI_factor mode r fe cheap depth n (.lam ty' body' mb') _ 0
          all_goals
            dsimp only
            rw [ite_eq_right hrec]
            have hnr : headIsRec fe _ = false := Bool.eq_false_iff.mpr hrec
            have hsub : ∀ {α : Type} {y : α} (x : { r : α // r = y }), x.1 = y := fun x => x.2
            rw [hsub, whnfAppI_nonLam_nonRec mode r fe depth _ _ _ 0 (fun _ _ _ h => by cases h) hnr,
              mkAppRange_getAppArgsArr_eq_reApplySpine]
            simp [LoopStep.run]
  case proj sn i pe =>
    cases cheap
    · simp only [whnfCoreStepI, whnfCoreStepR, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine LoopStep.bind_congr _ (fun c => ?_)
      refine LoopStep.bind_congr _ (fun o => ?_)
      cases o <;> loop_factor_close
    · simp only [whnfCoreStepI, whnfCoreStepR, ↓reduceIte, bind_assoc]
      refine LoopStep.bind_congr _ (fun c => ?_)
      refine LoopStep.bind_congr _ (fun o => ?_)
      cases o <;> loop_factor_close
  all_goals simp only [whnfCoreStepI, whnfCoreStepR]
  all_goals loop_factor_close

@[csimp] theorem whnfCoreLoopI_eq_whnfCoreLoopFast : @whnfCoreLoopI = @whnfCoreLoopFast := by
  funext md mode r fe cheap depth n
  induction n with
  | zero => funext e; rw [whnfCoreLoopI, whnfCoreLoopFast]
  | succ n ih =>
    funext e
    rw [whnfCoreLoopI, whnfCoreLoopFast, ih, whnfCoreStepI_factor]
    refine congrArg _ (funext fun s => ?_)
    cases s <;> rfl

/-- Twin of `whnfCoreBody`: the head-normalization loop at its own step
budget. -/
@[specialize mode md r] def whnfCoreBodyI (r : CoreFnsI md) (fe : @& FEnv md) :
    Bool → Nat → Expr md → (CheckCM md) (Expr md) :=
  fun cheap depth e => whnfCoreLoopI mode r fe cheap depth whnfCoreLoopFuel e

/-- Application-inference spine loop on array slices (tasks #50, #583):
walks the raw Π-telescope against `args[i:]` with deferred substitution over
the slice `args[s:i]` via `Expr.instantiateRevRange` — zero `List` cells, zero
`acc.push` reallocations, zero `#[a]` allocations. -/
@[specialize md r] def inferSpineI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (ty : Expr md) (args : @& Array (Expr md)) (s i : Nat) : (CheckCM md) (Expr md) :=
  if hi : i < args.size then
    let a := args[i]
    match ty with
    | .forallE dom body _mt => do
      let dom' := Expr.instantiateRevRange dom args s i
      let ta ← r.infer depth a
      unless ← r.defeq depth ta dom' do
        throw (.invalid (Msg.withTerms "application type mismatch"
          [("argument", a), ("argument has type", ta), ("but is expected to have type", dom')]))
      inferSpineI r fe depth body args s (i + 1)
    | _ => do
      let ty' := Expr.instantiateRevRange ty args s i
      let w ← r.whnf depth ty'
      match w with
      | .forallE dom body _mt => do
        let ta ← r.infer depth a
        unless ← r.defeq depth ta dom do
          throw (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        inferSpineI r fe depth body args i (i + 1)
      | _ => throw (.invalid (Msg.withTerms "function expected"
        [("argument", a), ("function has type", w)]))
  else pure (Expr.instantiateRevRange ty args s i)
termination_by args.size - i

/-- **The io-grade spine walk on array slices** (tasks #172 B4, #583):
`inferSpineI` with the per-argument certificate gated off `mode.ioSkip mt.pw`. -/
@[specialize mode md r] def inferSpineIOI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (ty : Expr md) (args : @& Array (Expr md)) (s i : Nat) : (CheckCM md) (Expr md) :=
  if hi : i < args.size then
    let a := args[i]
    match ty with
    | .forallE dom body mt => do
      unless mode.ioSkip mt.pw do
        let dom' := Expr.instantiateRevRange dom args s i
        let ta ← r.infer depth a
        unless ← r.defeq depth ta dom' do
          throw (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom')]))
      inferSpineIOI r fe depth body args s (i + 1)
    | _ => do
      let ty' := Expr.instantiateRevRange ty args s i
      let w ← r.whnf depth ty'
      match w with
      | .forallE dom body mt => do
        unless mode.ioSkip mt.pw do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta dom do
            throw (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        inferSpineIOI r fe depth body args i (i + 1)
      | _ => throw (.invalid (Msg.withTerms "function expected"
        [("argument", a), ("function has type", w)]))
  else pure (Expr.instantiateRevRange ty args s i)
termination_by args.size - i

/-- Twin of `whnfStep` (task #556 P-W: when `litDone` holds — every step with
at least one loop step remaining — a literal returned by `reduceNatI` exits
immediately without a redundant loop iteration). -/
def whnfStepI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (litDone : Bool)
    (k : Expr md → (CheckCM md) (Expr md)) (e : Expr md) : (CheckCM md) (Expr md) := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNatI r fe depth e₁ with
  | some e₂ => if litDone && e₂.isLit then pure e₂ else k e₂
  | none =>
    match ← unfoldDefinitionI fe e₁ with
    | some e₂ => k e₂
    | none => pure e₁

/-- Twin of `whnfLoop`. -/
def whnfLoopI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) :
    Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => whnfStepI r fe depth (n != 0) (whnfLoopI r fe depth n) e

/-- `whnfStepI`'s twin for the executed loop (both calls of `k` are tail
calls). -/
@[specialize md r] def whnfStepR (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (litDone : Bool) (e : Expr md) : (CheckCM md) (LoopStep (Expr md)) := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNatI r fe depth e₁ with
  | some e₂ => if litDone && e₂.isLit then pure (.done e₂) else pure (.next e₂)
  | none =>
    match ← unfoldDefinitionI fe e₁ with
    | some e₂ => pure (.next e₂)
    | none => pure (.done e₁)

/-- `whnfStepI` factors through its twin, for every continuation. -/
theorem whnfStepI_factor (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (litDone : Bool)
    (k : Expr md → (CheckCM md) (Expr md)) (e : Expr md) :
    whnfStepI r fe depth litDone k e = whnfStepR r fe depth litDone e >>= LoopStep.run k := by
  simp only [whnfStepI, whnfStepR, bind_assoc]
  refine congrArg _ (funext fun e₁ => ?_)
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | some e₂ =>
    by_cases h : (litDone && e₂.isLit) = true
    · simp [h, LoopStep.run]
    · simp [h, LoopStep.run]
  | none =>
    simp only [bind_assoc]
    refine congrArg _ (funext fun o' => ?_)
    cases o' <;> simp [LoopStep.run]

/-- `whnfLoopI`'s executed form: the step's twin, then a self tail call. -/
@[specialize md r] def whnfLoopFast (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) :
    Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    match ← whnfStepR r fe depth (n != 0) e with
    | .next e' => whnfLoopFast r fe depth n e'
    | .done x => pure x

@[csimp] theorem whnfLoopI_eq_whnfLoopFast : @whnfLoopI = @whnfLoopFast := by
  funext md r fe depth n
  induction n with
  | zero => funext e; rfl
  | succ n ih =>
    funext e
    rw [whnfLoopI, whnfLoopFast, whnfStepI_factor, ih]
    refine congrArg _ (funext fun s => ?_)
    cases s <;> rfl

/-- Twin of `whnfBody`. -/
@[specialize md r] def whnfBodyI (r : CoreFnsI md) (fe : @& FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun depth e => whnfLoopI r fe depth whnfLoopFuel e

/-- Twin of `ensureSort` (returns the level; no readback needed). -/
@[specialize md r] def ensureSortI (r : CoreFnsI md) (depth : Nat) (e : Expr md) : (CheckCM md) Level := do
  let w ← r.whnf depth e
  match w with
  | .sort u => pure u
  | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", w)]))

/-! ### Binder-telescope loops (task #72)

The official-kernel discipline (lean4lean's `inferLambda`/`inferForall`
loops): peel a whole binder telescope accumulating opened free
variables, substituting only each binder's *domain* on the way in
(domains are small; `instListM` against the accumulator), infer or
annotate the leaf once on the bulk-opened body, then rebuild with one
`abstractRange` per domain and one over the leaf.  Each loop replays
exactly the per-binder checks of the chained recursion, in order; the
value-level identification with the chained spec bodies is
`IxCK/Kernel/Verify/BinderLoop.lean` (the `DiscI` walks relate the loops to
their pure mirrors, and `_sound_body` theorems reproduce a mirror run
in the original one-binder-at-a-time body at some fuel).
The peel fuel is semantically transparent: on exhaustion the leaf phase hands
the residual binder chain back to the knot, which is exactly the
chained spec's next step. -/

/-- Stack entry of `inferLamsI`: binder name, opened domain and binder
meta. -/
abbrev InferLamEntry (md : Mode) := Expr md × BinderMeta

/-- Rebuild loop of `inferLamsI`: fold the stack (innermost binder
first, `j` its binder level relative to the ambient depth `d`).  The
intermediate `∀`-node inferences of the chained body are
value-determined by the peel phase's domain sorts and the leaf phase's
body-type sort and cannot fail (task #100 stage 6: the per-level
λ-annotation re-check is gone with the stored annotations). -/
@[specialize mode md] def inferLamsOutI (d : Nat) :
    List (InferLamEntry md) → Nat → Expr md → PropWhen → (CheckCM md) (Expr md)
  | [], _j, cur, _prevPw => pure cur
  | (tyo, mb) :: rest, j, cur, prevPw => do
    -- Task #161, the chain rule (see `inferBody`'s `.lam` clause): a
    -- node's prop-ness annotation must agree with its inner
    -- neighbour's (the innermost step compares the entry with itself
    -- — vacuously true).
    if mode.verifiedChecks && !(mb.pw == prevPw) then
      throw (.notImplemented "sort-annotation mismatch (lam-cod-chain)")
    let tyAbs ← abstractRangeM tyo d j
    let node ← pure (Expr.forallE tyAbs cur mb)
    inferLamsOutI d rest (j - 1) node mb.pw

/-- Leaf phase of `inferLamsI`: bulk-open the residual body, infer it,
then rebuild outward.

Task #152: at the verified modes the chain's body type is
sort-checked here — the spec's codomain check (`inferBody`'s `.lam`
clause), which fires at the innermost binder of a λ-chain, i.e.
exactly when the peel stops on a non-λ residual.  The guard is the
same one the spec uses, on the same term. -/
@[specialize mode md r] def inferLamsLeafI (r : CoreFnsI md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (InferLamEntry md)) : (CheckCM md) (Expr md) := do
  let ob ← instListRevM t fvs
  let bt ← r.infer (d + k) ob
  match t with
  | .lam .. => pure ()
  | _ =>
    if mode.verifiedChecks then
      let btt ← r.inferIO (d + k) bt
      let wbtt ← r.whnf (d + k) btt
      match wbtt with
      | .sort vb =>
        -- Task #161: validate the innermost binder's prop-ness
        -- annotation against the chain's body-type sort — the leaf
        -- half of the spec's `.lam` clause check.
        match stk with
        | (_, mb₀) :: _ => do
          let pv ← pure (Level.zeronessOf vb)
          unless pv == mb₀.pw do
            throw (.notImplemented
              "sort-annotation mismatch (lam-cod-leaf)")
        | [] => pure ()
      | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wbtt)]))
  let cur ← abstractRangeM bt d k
  -- The fold's initial neighbour: a λ residual (the fuel-exhausted
  -- path) supplies its own annotation — the head entry's chain check
  -- then compares against it, exactly as the spec's per-node clause
  -- does; a non-λ residual makes the head entry's step vacuous (its
  -- codomain fact is the leaf check above).
  let prevPw ← do
    match t with
    | .lam _ _ mbT => pure mbT.pw
    | _ =>
      pure (match stk with
        | (_, mb₀) :: _ => mb₀.pw
        | [] => .never)
  inferLamsOutI mode d stk (k - 1) cur prevPw

/-- λ-telescope inference loop (task #72; used by `inferBodyI`'s and
`inferBodyIOI`'s lam cases): peel the raw λ-chain, checking each opened
domain to be a type on the way in.  `k` counts the opened binders
(`≥ 1`: the caller peels the first binder inline), `fvs` their free
variables innermost-first. -/
@[specialize mode md r] def inferLamsI (r : CoreFnsI md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → List (InferLamEntry md) → (CheckCM md) (Expr md)
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .lam ty body mb => do
      let tyo ← instListRevM ty fvs
      let tty ← r.infer (d + k) tyo
      let wtty ← r.whnf (d + k) tty
      match wtty with
      | .sort _ => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferLamsI r d fuel body (k + 1) (fvs.push fv)
          ((tyo, mb) :: stk)
      | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | _ => inferLamsLeafI mode r d t k fvs stk
  | 0, t, k, fvs, stk => inferLamsLeafI mode r d t k fvs stk

/-- Rebuild loop of `inferPisI`: fold the accumulated domain sorts by
`imax`, innermost binder first — exactly the chained `∀`-rule's result
value, each node hash-consed (`internLM`, the identity in the logic), so
that a telescope's levels built again are the objects built before.

Task #272 (GitHub issue #9): the codomain sort's zero-ness datum is
THREADED, not recomputed.  `zeronessOf (imax u v) = zeronessOf v`
holds definitionally, so every node of a ∀ telescope shares the leaf's
datum — the chain the annotation loop already folds
(`annotateBindersOutI`).  The fold used to read it out of a
`Level`-keyed memo, which MISSED at every step (a node's key
`.imax u v` is new each time) and then walked `zeronessOf` down the
growing right spine: `O(k²)` in the telescope depth `k`, and it was
90 % of the check phase on a ∀ chain of 40 000 binders. -/
@[specialize mode md] def inferPisOutI : List (Level × PropWhen) → Level → PropWhen →
    (CheckCM md) Level
  | [], v, _pv => pure v
  | (u, pw) :: rest, v, pv => do
    -- Task #161: validate the node's prop-ness annotation against its
    -- inferred codomain sort (`pv` is the zero-ness of `v`, the spec
    -- `∀`-clause's `v` at this node).
    if mode.verifiedChecks && !(pv == pw) then
      throw (.notImplemented "sort-annotation mismatch (forall-cod)")
    let v' ← internLM (.imax u v)
    -- `zeronessOf v' = zeronessOf v = pv` (the `.imax` clause).
    inferPisOutI rest v' pv

/-- Leaf phase of `inferPisI`: bulk-open the residual body, infer its
sort, then fold the domain sorts outward. -/
@[specialize mode md r] def inferPisLeafI (r : CoreFnsI md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (Level × PropWhen)) : (CheckCM md) (Expr md) := do
  let ob ← instListRevM t fvs
  let bt ← r.infer (d + k) ob
  let wbt ← r.whnf (d + k) bt
  match wbt with
  | .sort v => do
    let iv ← inferPisOutI mode stk v (Level.zeronessOf v)
    pure (Expr.sort iv)
  | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wbt)]))

/-- ∀-telescope inference loop (task #100 stage 6: the `∀`-rule infers
its codomain sort — the stored annotation is not read): peel the raw
∀-chain, checking each opened domain to be a type on the way in and
accumulating its sort, infer the bulk-opened leaf's sort once, and
fold `imax` outward. -/
@[specialize mode md r] def inferPisI (r : CoreFnsI md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → List (Level × PropWhen) →
      (CheckCM md) (Expr md)
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .forallE ty body mb => do
      let tyo ← instListRevM ty fvs
      let tty ← r.infer (d + k) tyo
      let wtty ← r.whnf (d + k) tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferPisI r d fuel body (k + 1) (fvs.push fv)
          ((u, mb.pw) :: stk)
      | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | _ => inferPisLeafI mode r d t k fvs stk
  | 0, t, k, fvs, stk => inferPisLeafI mode r d t k fvs stk

/-- Twin of `inferBody`. -/
@[specialize mode md r] def inferBodyI (r : CoreFnsI md) (fe : @& FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun depth e => do
    match e with
    | .sort u => do
      let su ← pure (.succ u)
      pure (Expr.sort su)
    | .fvar idx ty =>
      if idx < depth then pure ty
      else throw (.invalid "free variable out of scope")
    | .const n us => do
      let nm ← pure n
      match fe.find? nm with
      | none => throw (unknownConstError nm)
      | some ci =>
        unless !ci.isTowerEntry do
          throw (.invalid msg!"projection table entry used as a constant {nm}")
        let cv := ci.toConstantVal
        unless us.length = cv.levelParams.length do
          throw (.invalid msg!"incorrect number of universe levels for {nm}")
        constTyAtWithM nm cv us
    | .lit (.natVal _) => do
      if natLitSupportedF fe then do
        let ni ← pure natName
        pure (Expr.const ni [])
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) => do
      if strLitSupportedF fe then do
        let si ← pure stringName
        pure (Expr.const si [])
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .forallE ty body mb => withChain depth e do
      -- Binder-telescope loop (task #72 discipline; the codomain sort
      -- is inferred; task #161: each node's prop-ness annotation is
      -- validated against it in the rebuild fold).
      let tty ← r.infer depth ty
      let wtty ← r.whnf depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelToM true (·.inferC) body
        inferPisI mode r depth fuel body 1 #[fv] [(u, mb.pw)]
      | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | .lam ty body mb => withChain depth e do
      let tty ← r.infer depth ty
      let wtty ← r.whnf depth tty
      match wtty with
      | .sort _ => do
        -- Binder-telescope loop (task #72): peel the whole λ-chain,
        -- open in bulk, rebuild with `abstractRange`.
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelToM false (·.inferC) body
        inferLamsI mode r depth fuel body 1 #[fv] [(ty, mb)]
      | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | .app _ _ => do
      -- Bulk telescope consumption (tasks #50, #583): infer the spine head
      -- once and walk its Π-telescope against the array spine slice.
      let h := Expr.getAppFn e
      let args := Expr.getAppArgsArr e
      let tf ← r.infer depth h
      inferSpineI r fe depth tf args 0 0
    | .proj sn i pe => do
      let tpe ← r.infer depth pe
      let te ← r.whnf depth tpe
      match Expr.getAppFn te with
      | .const T us => do
        let Tn ← pure T
        match fe.findProj? Tn i with
        | some entry => do
          let targs ← pure (Expr.getAppArgsC te)
          if T = sn ∧ targs.length = entry.numParams ∧
              us.length = entry.levelParams.length then do
            -- the official `infer_proj` restriction, as in the spec body
            if Level.isZero entry.structSort then
              unless Level.isZero
                  (Level.subst entry.levelParams us entry.fieldSort) do
                throw (.invalid
                  "projection from a propositional structure must be a proposition")
            -- instantiate the stored body at the arguments and the
            -- subject, as in the spec body — through the memoized,
            -- sharing-preserving `Expr` instantiations
            -- (`ProjEntry.typeAtI`; the spec's `typeAt` is a tree walk
            -- that copied the subject and the parameters — the affine
            -- frontier's out-of-memory, DESIGN.md "The affine frontier")
            pure (entry.typeAtI us targs pe)
          else throw (.notImplemented "projection without a native entry")
        | none => throw (.notImplemented "projection without a native entry")
      | _ => throw (.notImplemented "projection without a native entry")
    | .letE _ _ _ _ =>
      -- unreachable by construction, as in the spec body (task #241):
      -- the official `infer_let` triple lives in `annotateBodyI`'s own
      -- `.letE` clause, which returns the ζ reduct
      throw (.internal "inferType: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "inferType beyond the supported fragment")

/-- **The io-grade inference body** (task #172 B4): `inferBodyI` with
exactly the application clause changed — the spine walk is the gated
`inferSpineIOI` (the ONE io-graded check).  Every non-application
view dispatches to `inferBodyI`'s own clause, so there is no textual
clone to drift: the two bodies differ in one clause by construction.
Recursion grade is the record's: the knot ties this body to
`CoreFnsI.ioView`, so `r.infer` here is the io slot one level down —
the grade propagates exactly as official's `infer_only` does. -/
@[specialize mode md r] def inferBodyIOI (r : CoreFnsI md) (fe : @& FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun depth e => do
    match e with
    | .app _ _ => do
      let h := Expr.getAppFn e
      let args := Expr.getAppArgsArr e
      let tf ← r.infer depth h
      inferSpineIOI mode r fe depth tf args 0 0
    | .forallE ty body mb => withChain depth e do
      -- the pure io ∀ clause, **chained** (deliberately not the
      -- task-#72 telescope loop: the loops are the front door's
      -- optimization, and looping the io lane would owe the whole
      -- loop-identification walk family a second, io-graded instance
      -- for a lane whose subjects are internal re-inferences —
      -- recorded in the B4 seal as a measured-need follow-up)
      let tty ← r.infer depth ty
      let wtty ← r.whnf depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let ob ← inst1M body fv
        let bt ← r.infer (depth + 1) ob
        let v ← ensureSortI r (depth + 1) bt
        if mode.verifiedChecks then
          unless Level.zeronessOf v == mb.pw do
            throw (.notImplemented "sort-annotation mismatch (forall-cod)")
        let iu ← internLM (.imax u v)
        pure (Expr.sort iu)
      | _ => throw (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | .lam ty body mb => withChain depth e do
      -- the pure io λ clause, chained; no domain-sort run (task #168
      -- stage 2, as in the spec)
      let fv ← pure (Expr.fvar depth ty)
      let ob ← inst1M body fv
      let bt ← r.infer (depth + 1) ob
      if mode.verifiedChecks then
        match body.lamPw with
        | some pwI =>
          unless mb.pw == pwI do
            throw (.notImplemented
              "sort-annotation mismatch (lam-cod-chain)")
        | none =>
          let btt ← r.infer (depth + 1) bt
          let vb ← ensureSortI r (depth + 1) btt
          unless Level.zeronessOf vb == mb.pw do
            throw (.notImplemented
              "sort-annotation mismatch (lam-cod-leaf)")
      let bAbs ← abstract1M bt depth
      pure (Expr.forallE ty bAbs mb)
    | _ => inferBodyI mode r fe depth e

/-- Twin of `boolTrueShortcut`. -/
@[specialize md r] def boolTrueShortcutI (r : CoreFnsI md) (depth : Nat) (a : Expr md) : (CheckCM md) Bool := do
  let w ← r.whnf depth a
  pure (Expr.isBoolTrue w)

/-- Descent budget of the batched binder-telescope comparison (`defeqBindersI`,
task #520). Exhaustion compares the level reached as the innermost one. -/
@[irreducible, noinline] def defeqBindersFuel : Nat := 4611686018427387904

/-- Match two consecutive binders of the same kind (`lam = true` for `λ`,
`false` for `∀`). -/
@[inline] def binderPair? (lam : Bool) (a b : Expr md) :
    Option (Expr md × Expr md × BinderMeta × Expr md × Expr md × BinderMeta) :=
  match lam, a, b with
  | false, .forallE ty₁ b₁ m₁, .forallE ty₂ b₂ m₂ => some (ty₁, b₁, m₁, ty₂, b₂, m₂)
  | true, .lam ty₁ b₁ m₁, .lam ty₂ b₂ m₂ => some (ty₁, b₁, m₁, ty₂, b₂, m₂)
  | _, _, _ => none

/-- Batched binder-telescope comparison (task #520, official `is_def_eq_binding`):
opens each domain once over the accumulated variables `fvs` (skipping the domain
`defeq` when `ty₁ == ty₂`), tracks `pw` agreement across the telescope, and opens
both bodies in one `Expr.instantiateRev` pass at the innermost level instead of
quadratic per-binder `instantiate1`. -/
@[specialize mode md r] def defeqBindersI (r : CoreFnsI md) (lam : Bool) :
    Nat → Nat → Array (Expr md) → Bool →
    Expr md → Expr md → BinderMeta → Expr md → Expr md → BinderMeta → (CheckCM md) Bool
  | fuel, depth, fvs, pwOk, ty₁, body₁, m₁, ty₂, body₂, m₂ => do
    let dom₂ := Expr.instantiateRev ty₂ fvs
    let domOk ←
      if ty₁ == ty₂ then pure true
      else r.defeq depth (Expr.instantiateRev ty₁ fvs) dom₂
    unless domOk do return false
    let pwOk' := pwOk && (m₁.pw == m₂.pw)
    let fvs' := fvs.push (Expr.fvar depth dom₂)
    match fuel, binderPair? lam body₁ body₂ with
    | fuel + 1, some (ty₁', body₁', m₁', ty₂', body₂', m₂') =>
      defeqBindersI r lam fuel (depth + 1) fvs' pwOk' ty₁' body₁' m₁' ty₂' body₂' m₂'
    | _, _ => do
      let b₁ := Expr.instantiateRev body₁ fvs'
      let b₂ := Expr.instantiateRev body₂ fvs'
      unless ← r.defeq (depth + 1) b₁ b₂ do return false
      if mode.verifiedChecks && !pwOk' then
        throw (.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
          else "sort-annotation mismatch (defeq-forall)"))
      pure true

/-- Twin of `quickDefEq` (with task #520 batched binder-telescope comparison). -/
@[specialize mode md r] def quickDefEqI (r : CoreFnsI md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) (Option Bool) :=
  if a == b then pure (some true) else
  match a, b with
  | .sort u, .sort v => do
    let ok ← liftFueled "level comparison" (← isEquivLM u v)
    pure (some ok)
  | .lit l₁, .lit l₂ => pure (some (l₁ == l₂))
  | .forallE ty₁ body₁ m₁, .forallE ty₂ body₂ m₂ => do
    let ok ← defeqBindersI mode r false defeqBindersFuel depth #[] true ty₁ body₁ m₁ ty₂ body₂ m₂
    pure (some ok)
  | .lam ty₁ body₁ m₁, .lam ty₂ body₂ m₂ => do
    let ok ← defeqBindersI mode r true defeqBindersFuel depth #[] true ty₁ body₁ m₁ ty₂ body₂ m₂
    pure (some ok)
  | _, _ => pure none

/-- Twin of `defeqOffset`. -/
@[specialize md r] def defeqOffsetI (r : CoreFnsI md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) (Option Bool) :=
  if a.isNatZero && b.isNatZero then pure (some true) else
  if a.isLit && b.isLit then pure none else
  match a.natPred?, b.natPred? with
  | some x, some y => do
    let ok ← r.defeq depth x y
    pure (some ok)
  | _, _ => pure none

/-- Twin of `tryUnfoldProjApp`. -/
@[specialize md r] def tryUnfoldProjAppI (r : CoreFnsI md) (depth : Nat) (e : Expr md) :
    (CheckCM md) (Option (Expr md)) :=
  if Expr.headIsProj e then do
    let e' ← r.whnfCore false depth e
    if e' == e then pure none else pure (some e')
  else pure none

/-- Twin of `deltaQuick`. -/
@[specialize mode md r] def deltaQuickI (r : CoreFnsI md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) (DeltaStep md) := do
  match ← quickDefEqI mode r depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)

/-- Twin of `lazyDeltaStep`: single `unfoldInfoC` lookup per side (1 `getAppFn`
+ 1 `fe.find?` instead of 4 `fe.find?` + 5 `getAppFn`). -/
@[specialize mode md r] def lazyDeltaStepI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (a b : Expr md) : (CheckCM md) (DeltaStep md) := do
  match unfoldInfoC fe a, unfoldInfoC fe b with
  | none, none => pure .unknown
  | some (na, usa, cva, va, _), none =>
    match ← tryUnfoldProjAppI r depth b with
    | some b₂ => deltaQuickI mode r depth a b₂
    | none =>
      let a₂ ← unfoldWithInfoI na usa cva va a
      let a₃ ← r.whnfCore true depth a₂
      deltaQuickI mode r depth a₃ b
  | none, some (nb, usb, cvb, vb, _) =>
    match ← tryUnfoldProjAppI r depth a with
    | some a₂ => deltaQuickI mode r depth a₂ b
    | none =>
      let b₂ ← unfoldWithInfoI nb usb cvb vb b
      let b₃ ← r.whnfCore true depth b₂
      deltaQuickI mode r depth a b₃
  | some (na, usa, cva, va, ha), some (nb, usb, cvb, vb, hb) =>
    if ReducibilityHint.lt hb ha then
      let a₂ ← unfoldWithInfoI na usa cva va a
      let a₃ ← r.whnfCore true depth a₂
      deltaQuickI mode r depth a₃ b
    else if ReducibilityHint.lt ha hb then
      let b₂ ← unfoldWithInfoI nb usb cvb vb b
      let b₃ ← r.whnfCore true depth b₂
      deltaQuickI mode r depth a b₃
    else if ← (if ReducibilityHint.sameRegular ha hb &&
        (a matches .app ..) && (b matches .app ..) && na == nb then
        if Expr.appSpineLen a 0 == Expr.appSpineLen b 0 then do
          match ← isEquivListLM usa usb with
          | some true => defEqAppArgsI r depth a b
          | _ => pure false
        else pure false
        else pure false) then pure .eq
    else
      let a₂ ← unfoldWithInfoI na usa cva va a
      let b₂ ← unfoldWithInfoI nb usb cvb vb b
      let a₃ ← r.whnfCore true depth a₂
      let b₃ ← r.whnfCore true depth b₂
      deltaQuickI mode r depth a₃ b₃

/-- Twin of `lazyDeltaReduction`. -/
@[specialize mode md r] def lazyDeltaReductionI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) :
    Nat → Expr md → Expr md → (CheckCM md) (LazyRes md)
  | 0, _, _ => throw (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b => do
    match ← defeqOffsetI r depth a b with
    | some v => pure (.verdict v)
    | none =>
    let fold ← pure (!Expr.hasFvar a && !Expr.hasFvar b)
    match ← (if fold then reduceNatI r fe depth a else pure none) with
    | some a₂ => do
      let v ← r.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatI r fe depth b else pure none) with
    | some b₂ => do
      let v ← r.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStepI mode r fe depth a b with
    | .cont a' b' => lazyDeltaReductionI r fe depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

/-- Twin of `lazyDeltaProjReduction`. -/
@[specialize mode md r] def lazyDeltaProjReductionI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (sn : Key md) (i : Nat) : Nat → Expr md → Expr md → (CheckCM md) Bool
  | 0, _, _ => throw (.internal "fuel exhausted: lazy delta projection loop")
  | n + 1, a, b => do
    match ← lazyDeltaStepI mode r fe depth a b with
    | .cont a' b' => lazyDeltaProjReductionI r fe depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match ← reduceProjCoreI mode r fe depth sn i a with
      | some x =>
        match ← reduceProjCoreI mode r fe depth sn i b with
        | some y => r.defeq depth x y
        | none => r.defeq depth a b
      | none => r.defeq depth a b

/-- Twin of `defeqProjPair`. -/
@[specialize mode md r] def defeqProjPairI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (a b : Expr md) : (CheckCM md) Bool :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionI mode r fe depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false

/-- Twin of `defeqStuck`. -/
@[specialize mode md r] def defeqStuckI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat)
    (a b : Expr md) : (CheckCM md) Bool :=
  match a, b with
  | .lit l, .app fO _x => do
    match l, fO with
    | .strVal s, .const cO usO =>
      if (← pure (cO == stringOfListName)) ∧ usO = [] ∧ strLitSupportedF fe then do
        let sc ← pure (strLitToConstructor s)
        r.defeq depth sc b
      else stuckIrrelI mode r fe depth a b
    | _, _ => stuckIrrelI mode r fe depth a b
  | .app fO _x, .lit l => do
    match l, fO with
    | .strVal s, .const cO usO =>
      if (← pure (cO == stringOfListName)) ∧ usO = [] ∧ strLitSupportedF fe then do
        let sc ← pure (strLitToConstructor s)
        r.defeq depth a sc
      else stuckIrrelI mode r fe depth a b
    | _, _ => stuckIrrelI mode r fe depth a b
  | .fvar i _, .fvar j _ =>
    if i == j then pure true
    else stuckIrrelI mode r fe depth a b
  | .const n us, .const n' us' =>
    if n = n' then do
      if ← liftFueled "level comparison" (← isEquivListLM us us') then
        pure true
      else stuckIrrelI mode r fe depth a b
    else stuckIrrelI mode r fe depth a b
  | .app _f₁ _a₁, .app _f₂ _a₂ => do
    -- spine-wise congruence without allocating argument lists
    if Expr.appSpineLen a 0 == Expr.appSpineLen b 0 then
      if ← r.defeq depth (Expr.getAppFn a) (Expr.getAppFn b) then
        if ← defEqAppArgsI r depth a b then pure true
        else stuckIrrelI mode r fe depth a b
      else stuckIrrelI mode r fe depth a b
    else stuckIrrelI mode r fe depth a b
  | .lam ty₁ body₁ m₁, _ => do
    if ← etaCertI mode r fe depth ty₁ body₁ m₁ b then pure true
    else stuckIrrelI mode r fe depth a b
  | _, .lam ty₂ body₂ m₂ => do
    if ← etaCertI mode r fe depth ty₂ body₂ m₂ a then pure true
    else stuckIrrelI mode r fe depth a b
  | _, _ => stuckIrrelI mode r fe depth a b

/-- Twin of `defeqBody`. -/
@[specialize mode md r] def defeqBodyI (r : CoreFnsI md) (fe : @& FEnv md) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  fun depth a b => do
    if a == b then pure true else
    -- the eq-true shortcut, as in the spec
    let bt ← pure (Expr.isBoolTrue b)
    let af ← pure (Expr.hasFvar a)
    if ← (if bt && !af then boolTrueShortcutI r depth a
        else pure false) then pure true else
    let a' ← r.whnfCore true depth a
    let b' ← r.whnfCore true depth b
    match ← quickDefEqI mode r depth a' b' with
    | some v => pure v
    | none =>
    if ← propIrrelI r fe depth a' b' then pure true else
    match ← lazyDeltaReductionI mode r fe depth defeqLoopFuel a' b' with
    | .verdict v => pure v
    | .unknown a₁ b₁ =>
    if ← defeqProjPairI mode r fe depth a₁ b₁ then pure true else
    if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
      defeqStuckI mode r fe depth a₁ b₁ else
    let a₂ ← r.whnfCore false depth a₁
    let b₂ ← r.whnfCore false depth b₁
    if a₂ == a₁ && b₂ == b₁ then defeqStuckI mode r fe depth a₁ b₁
    else r.defeq depth a₂ b₂

/-- Twin of `isPropType`. -/
@[specialize md r] def isPropTypeI (r : CoreFnsI md) (_fe : FEnv md) (depth : Nat) (ty : Expr md) :
    (CheckCM md) Bool := do
  let ty' ← r.annotate depth ty
  let tty ← r.inferIO depth ty'
  let s ← ensureSortI r depth tty
  let z ← pure .zero
  liftFueled "level comparison" (← isEquivLM s z)

/-! ### Annotation binder-telescope loops (task #72; see the
`inferLamsI` block comment) -/

/-- Stack entry of the annotation loops: binder name, annotated opened
domain, binder info. -/
abbrev AnnotBinderEntry (md : Mode) := Expr md × BinderMeta

/-- The cached twin of `annotBinderMeta`, writing through
`BinderMeta.withPw` (reusing a shared object where one exists;
`annotBinderMetaI_eq`). -/
def annotBinderMetaI (pw? : Option PropWhen) (mb : BinderMeta) : BinderMeta :=
  match pw? with
  | some pw => if pwWritten mb.pw then mb else mb.withPw pw
  | none => mb

/-- Rebuild loop of the annotation binder-telescope loops: fold the
stack (innermost binder first, `j` its binder level), rebuilding one
binder node per entry.

Task #161 P5 — the untrusted write: `pw?` is the datum written just
below, threaded outward (`zeronessOf (imax u v) = zeronessOf v` makes
every ∀ node's codomain-sort zero-ness its inner neighbour's, and the
λ chain rule says the same of λ nodes — so the telescope pays one
computation, in the leaf phase, and every node above reads).  `none` =
no write (unverified mode).  A node whose input datum is a real
annotation (`pwWritten`) is left alone — validation judges it, and it
is that datum that travels on. -/
@[specialize md mk] def annotateBindersOutI (mk : Expr md → Expr md → BinderMeta → Expr md)
    (d : Nat) (pw? : Option PropWhen) :
    List (AnnotBinderEntry md) → Nat → Expr md → (CheckCM md) (Expr md)
  | [], _j, cur => pure cur
  | (ty', mb) :: rest, j, cur => do
    let tyAbs ← abstractRangeM ty' d j
    let node ← pure (mk tyAbs cur (annotBinderMetaI pw? mb))
    -- Task #161 P5 (proof-lane repair): thread the datum *just
    -- written* outward rather than re-stamping the leaf's.  The two
    -- differ only above an explicitly-annotated binder, and there the
    -- chain rule is what the spec's `annotPwPi`/`annotPwLam` read —
    -- they see the rebuilt inner node, not the leaf.  One fold, one
    -- rule, both passes.
    annotateBindersOutI mk d
      (pw?.map fun _ => (annotBinderMetaI pw? mb).pw)
      rest (j - 1) node

/-- The ∀ telescope's datum (task #161 P5), computed once: the leaf
codomain sort's zero-ness — shared by every node of the telescope
because `zeronessOf (imax u v) = zeronessOf v`.  A ∀ residual (the
fuel path) supplies its own already-written datum instead, exactly as `annotPwPi` reads it. -/
@[specialize md r] def annotPwPiI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (body' : Expr md) :
    (CheckCM md) PropWhen := do
  -- task #168 stage 2: the head-symbol reader first (it subsumes the
  -- chain read), as in the spec
  match typeSortPW fe.find? body' with
  | some pw => pure pw
  | none => do
    let bt ← r.inferIO depth body'
    let v ← ensureSortI r depth bt
    pure (Level.zeronessOf v)

@[specialize md r] def annotPwPiIFast (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (body' : Expr md) :
    (CheckCM md) PropWhen := do
  match typeSortPWF fe body' with
  | some pw => pure pw
  | none => do
    let bt ← r.inferIO depth body'
    let v ← ensureSortI r depth bt
    pure (Level.zeronessOf v)

@[csimp] theorem annotPwPiI_eq_fast : @annotPwPiI = @annotPwPiIFast := by
  funext md r fe depth body'
  unfold annotPwPiI annotPwPiIFast
  rw [typeSortPWF_eq]

/-- The telescope loop's write.  UNGATED since 2026-09-06: writing the
datum is part of the real checker's algorithm (the readers and the
licences consume it); only *validating* it is certification-only work,
so the trusted mode annotates exactly as the verified mode does.  The
`Option` shape is kept — `annotBinderMetaI` still leaves an
already-written annotation alone. -/
@[specialize md r] def annotatePisPwI (r : CoreFnsI md) (fe : @& FEnv md) (d k : Nat) (leaf' : Expr md) :
    (CheckCM md) (Option PropWhen) := do
  let p ← annotPwPiI r fe (d + k) leaf'
  pure (some p)

/-- Leaf phase of `annotatePisI`: bulk-open and annotate the residual
body, then rebuild outward. -/
@[specialize md r] def annotatePisLeafI (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (AnnotBinderEntry md)) : (CheckCM md) (Expr md) := do
  let to ← instListRevM t fvs
  let leaf' ← r.annotate (d + k) to
  let pw? ← annotatePisPwI r fe d k leaf'
  let cur ← abstractRangeM leaf' d k
  annotateBindersOutI (fun ty b mb => .forallE ty b mb) d pw?
    stk (k - 1) cur

/-- ∀-telescope annotation loop (task #72; `annotateBodyI`'s forallE
case): peel the raw ∀-chain, annotating each opened domain on the way
in.  `k ≥ 1` counts the opened binders (first binder peeled inline by
the caller), `fvs` their free variables innermost-first. -/
@[specialize md r] def annotatePisI (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → List (AnnotBinderEntry md) → (CheckCM md) (Expr md)
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .forallE ty body mb => do
      let tyo ← instListRevM ty fvs
      let ty' ← r.annotate (d + k) tyo
      let fv ← pure (Expr.fvar (d + k) ty')
      annotatePisI r fe d fuel body (k + 1) (fvs.push fv)
        ((ty', mb) :: stk)
    | _ => annotatePisLeafI r fe d t k fvs stk
  | 0, t, k, fvs, stk => annotatePisLeafI r fe d t k fvs stk

/-- The λ chain's datum (task #161 P5): the zero-ness of the sort of
the innermost body's TYPE; every λ node of the chain shares it (the
`(lam-cod-chain)` rule).  A λ residual supplies its own already-written
datum, exactly as `inferLamsLeafI` reads it. -/
@[specialize md r] def annotPwLamI (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (body' : Expr md) :
    (CheckCM md) PropWhen := do
  -- task #168 stage 2: the reader first, as in the spec
  match proofPW fe.find? body' with
  | some pw => pure pw
  | none => do
    let bt ← r.inferIO depth body'
    let btt ← r.inferIO depth bt
    let vb ← ensureSortI r depth btt
    pure (Level.zeronessOf vb)

@[specialize md r] def annotPwLamIFast (r : CoreFnsI md) (fe : @& FEnv md) (depth : Nat) (body' : Expr md) :
    (CheckCM md) PropWhen := do
  match proofPWF fe body' with
  | some pw => pure pw
  | none => do
    let bt ← r.inferIO depth body'
    let btt ← r.inferIO depth bt
    let vb ← ensureSortI r depth btt
    pure (Level.zeronessOf vb)

@[csimp] theorem annotPwLamI_eq_fast : @annotPwLamI = @annotPwLamIFast := by
  funext md r fe depth body'
  unfold annotPwLamI annotPwLamIFast
  rw [proofPWF_eq]

/-- The λ twin of `annotatePisPwI`, ungated with it. -/
@[specialize md r] def annotateLamsPwI (r : CoreFnsI md) (fe : @& FEnv md) (d k : Nat) (leaf' : Expr md) :
    (CheckCM md) (Option PropWhen) := do
  let p ← annotPwLamI r fe (d + k) leaf'
  pure (some p)

/-- Leaf phase of `annotateLamsI` (as `annotatePisLeafI`, rebuilding
λ-nodes). -/
@[specialize md r] def annotateLamsLeafI (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (AnnotBinderEntry md)) : (CheckCM md) (Expr md) := do
  let to ← instListRevM t fvs
  let leaf' ← r.annotate (d + k) to
  let pw? ← annotateLamsPwI r fe d k leaf'
  let cur ← abstractRangeM leaf' d k
  annotateBindersOutI (fun ty b mb => .lam ty b mb) d pw?
    stk (k - 1) cur

/-- λ-telescope annotation loop (task #72; `annotateBodyI`'s lam
case). -/
@[specialize md r] def annotateLamsI (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → List (AnnotBinderEntry md) → (CheckCM md) (Expr md)
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .lam ty body mb => do
      let tyo ← instListRevM ty fvs
      let ty' ← r.annotate (d + k) tyo
      let fv ← pure (Expr.fvar (d + k) ty')
      annotateLamsI r fe d fuel body (k + 1) (fvs.push fv)
        ((ty', mb) :: stk)
    | _ => annotateLamsLeafI r fe d t k fvs stk
  | 0, t, k, fvs, stk => annotateLamsLeafI r fe d t k fvs stk

/-- Twin of `annotateBody`. -/
@[specialize md r] def annotateBodyI (r : CoreFnsI md) (fe : @& FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun depth e => do
    match e with
    | .bvar _ => pure e
    | .fvar idx _ =>
      if idx < depth then pure e
      else throw (.invalid "free variable out of scope")
    | .sort _ => pure e
    | .const .. => pure e
    | .lit (.natVal _) => do
      if natLitSupportedF fe then pure e
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) => do
      if strLitSupportedF fe then pure e
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .app f a => do
      -- structural (task #100 stage 6: the application checks moved to
      -- the driver's inference sweep)
      let f' ← r.annotate depth f
      let a' ← r.annotate depth a
      pure (Expr.app f' a')
    | .forallE ty body mb => withChain depth e do
      -- Binder-telescope loop (task #72): peel the whole ∀-chain,
      -- open in bulk, rebuild with `abstractRange`.
      let ty' ← r.annotate depth ty
      let fv ← pure (Expr.fvar depth ty')
      let fuel ← peelFuelToM true (·.annotC) body
      annotatePisI r fe depth fuel body 1 #[fv] [(ty', mb)]
    | .lam ty body mb => withChain depth e do
      -- The λ-loop is chain-identical only on bvar-closed nodes (the
      -- chained tails re-open exactly what they closed); disciplined
      -- inputs always are, and the cached bound decides in O(1).
      if (← bvarBoundM e) = 0 then do
        let ty' ← r.annotate depth ty
        let fv ← pure (Expr.fvar depth ty')
        let fuel ← peelFuelToM false (·.annotC) body
        annotateLamsI r fe depth fuel body 1 #[fv] [(ty', mb)]
      else do
        let ty' ← r.annotate depth ty
        let fv ← pure (Expr.fvar depth ty')
        let ob ← inst1M body fv
        let body' ← r.annotate (depth + 1) ob
        let bAbs ← abstract1M body' depth
        -- task #161 P5: the single-binder write (the λ-loop's rule at
        -- a chain of length one; see `annotateLamsLeafI`)
        let pw ← if !pwWritten mb.pw then
            annotPwLamI r fe (depth + 1) body'
          else pure mb.pw
        pure (Expr.lam ty' bAbs (mb.withPw pw))
    | .letE ty v b _ => do
      -- official `infer_let` check order (see the spec body): the
      -- annotation is a type, the value's inferred type matches it,
      -- then the body with the value transparent (zeta at annotate;
      -- `inst1M` keeps the substitution sharing-preserving). The
      -- official `infer_let` triple runs here because this pass returns
      -- the ζ reduct, so `inferBodyI`'s `.letE` arm never sees the node
      -- — task #241 made that arm a positive `.internal` error.
      let ty' ← r.annotate depth ty
      let tty ← r.infer depth ty'
      let _ ← ensureSortI r depth tty
      let v' ← r.annotate depth v
      let tv ← r.infer depth v'
      unless ← r.defeq depth tv ty' do
        throw (.invalid (Msg.withTerms "let value type mismatch"
          [("value", v'), ("has type", tv), ("but is expected to have type", ty')]))
      let ob ← inst1M b v
      r.annotate depth ob
    | .proj sn i pe => do
      let e' ← r.annotate depth pe
      let tpe ← r.inferIO depth e'
      let te ← r.whnf depth tpe
      match Expr.getAppFn te with
      | .const T _ => do
        let Tn ← pure T
        match fe.findProj? Tn i with
        | some entry => do
          let targs ← pure (Expr.getAppArgsC te)
          -- TASK #271 (issue #7), as in the pure twin
          unless T = sn do
            throw (.invalid "invalid projection: the node names another structure")
          unless targs.length = entry.numParams do
            throw (.invalid "projection parameter mismatch")
          pure (Expr.proj T i e')
        | none =>
          throw (if (fe.findProj? Tn 0).isSome then
              CheckError.invalid "projection index out of range"
            else .notImplemented "projection on a non-structure-like type")
      | _ => throw (.notImplemented "projection on a non-structure type")

/-! ## The memoized knot -/

/-- Memoize a unary entry point under its node (`O(1)` key).

`@[inline]` (the retired twin's perf-eng E2, now the one knot's): after
inlining the getter/setter lambdas beta-reduce away and the memo probe
compiles into the record field's own closure.  A compiler attribute
only — the term the proofs unfold is unchanged. -/
@[inline] def memoEI (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e => do
    match (get' (← get))[e]? with
    | some r => pure r
    | none =>
      let r ← f d e
      modify fun st =>
        let mp := get' st
        let st := set' st ∅
        set' st (mp.insert e r)
      pure r

/-- Memoize the definitional-equality entry point under the
index pair (`@[inline]` as `memoEI`). -/
@[inline] def memoBI (f : Nat → Expr md → Expr md → (CheckCM md) Bool) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  fun d a b => do
    match (← get).defeqC[(a, b)]? with
    | some r => pure r
    | none =>
      let r ← f d a b
      modify fun st =>
        let mp := st.defeqC
        let st := { st with defeqC := ∅ }
        { st with defeqC := mp.insert a b r }
      pure r

/-- Memoize a reduction entry point, skipping insertion when the result is
unchanged (`r == e`, task #556 P-A2): avoids polluting `whnfCoreC` /
`whnfCoreCheapC` with stuck spines and stuck projections. -/
@[inline] def memoRedEI (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e => do
    match (get' (← get))[e]? with
    | some r => pure r
    | none =>
      let r ← f d e
      if r == e then pure r
      else
        modify fun st =>
          let mp := get' st
          let st := set' st ∅
          set' st (mp.insert e r)
        pure r

/-- Guaranteed-stuck pre-check for `whnfCore` (task #556 P-A): atoms and
applications whose head is stuck and not a firing-arity stored recursor return
themselves without probing or writing `whnfCoreC` / `whnfCoreCheapC`. -/
@[inline, specialize md] def isWhnfCoreStuck (fe : @& FEnv md) (e : Expr md) : Bool :=
  match e with
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => true
  | .app f _ =>
    match Expr.getAppFn f with
    | .sort _ | .fvar .. | .forallE .. | .lit _ => true
    | .const c us =>
      match fe.find? c with
      | some (.recInfo cv mI _ _) =>
        !(us.length == cv.levelParams.length && mI + 1 ≤ Expr.appSpineLen e 0)
      | _ => true
    | _ => false
  | _ => false

/-- Guaranteed-stuck pre-check for `whnf`: atoms, non-unfoldable constants,
and applications whose head cannot trigger β, ι, δ, or `reduceNat` return
themselves without probing or writing `whnfC`. -/
@[inline, specialize md] def isWhnfStuck (fe : @& FEnv md) (e : Expr md) : Bool :=
  match e with
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .lit _ => true
  | .const c us =>
    match fe.find? c with
    | some (.defnInfo cv _ _) => us.length != cv.levelParams.length
    | _ => true
  | .app f _ =>
    match Expr.getAppFn f with
    | .sort _ | .fvar .. | .forallE .. | .lit _ => true
    | .const c us =>
      match fe.find? c with
      | some (.defnInfo ..) | some (.recInfo ..) => false
      | _ =>
        if !us.isEmpty then true
        else match c with
        | .role .natSucc => false
        | _ => (NatBinOp.ofKey? c).isNone
    | _ => false
  | _ => false

/-- `whnfCore` wrapper short-circuiting guaranteed-stuck values and spines
before probing `whnfCoreC` / `whnfCoreCheapC`, and skipping memo insertion when
the answer is unchanged (`memoRedEI`, task #556). -/
@[inline] def memoWhnfCoreI (fe : FEnv md)
    (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    if isWhnfCoreStuck fe e then pure e
    else memoRedEI get' set' f d e

/-- Pure syntactic pre-check for `whnfCore` (zero `FEnv.find?`): atoms and
applications whose spine head is a stuck non-constant (`sort`/`fvar`/`forallE`/
`lit`) are unconditionally their own head normal form. -/
@[inline] def isWhnfCoreEasy : Expr md → Bool
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => true
  | .app g _ =>
    match Expr.getAppFn g with
    | .sort _ | .fvar .. | .forallE .. | .lit _ => true
    | _ => false
  | _ => false

/-- Cheap-mode `whnfCore` wrapper (official `whnf_core` / `con-leche` policy):
short-circuits syntactic easy/non-const-stuck forms and NEVER probes or writes
`whnfCoreCheapC` (eliminating cheap-mode `DHashMap` churn and `beqGoX`). -/
@[inline] def memoWhnfCoreCheapI
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => pure e
    | .app g _ =>
      match Expr.getAppFn g with
      | .sort _ | .fvar .. | .forallE .. | .lit _ => pure e
      | _ => f d e
    | _ => f d e

/-- Full-mode `whnfCore` wrapper (official `whnf_core` / `con-leche` policy):
short-circuits syntactic easy/non-const-stuck forms, never probes or inserts
`whnfCoreC` on `.const`-headed spines (the ι / stuck-head arm), and uses `memoEI`
directly (zero `r == e` `beqGoX` check on every miss, and caches stuck `.proj`s). -/
@[inline] def memoWhnfCoreFullI
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => pure e
    | .app g _ =>
      match Expr.getAppFn g with
      | .sort _ | .fvar .. | .forallE .. | .lit _ => pure e
      | .const .. => f d e
      | _ => memoEI (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp }) f d e
    | .proj .. =>
      memoEI (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp }) f d e
    | _ => f d e

/-- `whnf` wrapper short-circuiting guaranteed-stuck values, constants, and
spines before probing `whnfC`. -/
@[inline] def memoWhnfI (fe : FEnv md) (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    if isWhnfStuck fe e then pure e
    else memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) f d e

/-- `infer` / `inferIO` wrapper short-circuiting `sort` and `fvar` before probing `inferC`/`inferIOC`. -/
@[inline] def memoInferI (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .sort u => pure (Expr.sort (.succ u))
    | .fvar idx ty => if idx < d then pure ty else throw (.invalid "free variable out of scope")
    | _ => memoEI get' set' f d e

/-- `defeq` wrapper short-circuiting `a == b` (pointer-first `BEq`) before allocating `(a, b)`
or probing `defeqC`. -/
@[inline] def memoDefeqI (f : Nat → Expr md → Expr md → (CheckCM md) Bool) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  fun d a b =>
    if a == b then pure true
    else memoBI f d a b

/-- Annotation wrapper that short-circuits atoms (`bvar`/`fvar`/`sort`/`const`/`lit`)
before probing `CState.annotC`, avoiding useless hash-map probes and bucket
contention while matching `annotateBodyI` on every atom. -/
@[inline] def memoAnnotI (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .bvar _ | .sort _ | .const .. => pure e
    | .fvar idx _ => if idx < d then pure e else throw (.invalid "free variable out of scope")
    | .lit (.natVal _) =>
      if natLitSupportedF fe then pure e
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) =>
      if strLitSupportedF fe then pure e
      else throw (.notImplemented
        "string literals before the String support declarations")
    | _ => memoEI (·.annotC) (fun st mp => { st with annotC := mp }) f d e

set_option warn.classDefReducibility false in
/-- Tie the bodies at the memoizing state monad (fuel only
here, as in `coreKnot`; levels built lazily).

**The knot takes the mode** (task #185; from 2026-09-06 to then it
took a configuration record standing in for it).  `coreKnotI .verified`
is the verified core the capstones are stated about, and
`coreKnotI .trusted` is the trusted core `--trusted` runs — the same
function at the other mode.  The mode-parametric simulation tower
(`IxCK/Kernel/Verify/Cached/*`) is stated at `coreKnotI mode` under
`hμ : mode.verifiedChecks = true`. -/
@[specialize mode md] def coreKnotI (fe : FEnv md) : Nat → CoreFnsI md
  | 0 =>
    { whnfCore := fun _ _ _ => throw (.internal "fuel exhausted: whnfCore")
      whnf := fun _ _ => throw (.internal "fuel exhausted: whnf")
      infer := fun _ _ => throw (.internal "fuel exhausted: infer")
      defeq := fun _ _ _ => throw (.internal "fuel exhausted: defeq")
      annotate := fun _ _ => throw (.internal "fuel exhausted: annotate")
      inferIO := fun _ _ => throw (.internal "fuel exhausted: infer") }
  | fuel + 1 =>
    -- **NOT a `Thunk`** (task #179).  The previous fuel level used to be
    -- `Thunk`-cached (perf-eng E1: built once per record rather than once
    -- per cache-missing call), and that single word cost 13.8 % of
    -- `init-full`.  `lean_thunk_get_core` calls `mark_mt` on the forced
    -- **value** — the runtime's invariant is that a single-threaded object
    -- may not be reachable from a multi-threaded one, and a thunk may be
    -- forced from another thread — so forcing this thunk marked the whole
    -- reachable graph of its value multi-threaded, and the value's six
    -- closures capture `fe`.  Two consequences, both `O(|env|)` per
    -- *declaration*: (i) the mark itself walks the index's whole bucket
    -- array, and (ii) an MT object is never `lean_is_exclusive`, so
    -- `FEnv.push`'s `idx.insert` stopped updating in place and copied the
    -- bucket array (with an atomic `lean_inc` per slot) at every accepted
    -- constant — the two symbols task #177 left unattributed,
    -- `lean_mark_mt` (7.6 %) and `lean_copy_expand_array` (6.2 %).  The
    -- copy re-created the array as single-threaded, the next force marked
    -- it again, and the loop sustained itself.  A plain `Unit`-closure
    -- forces nothing and marks nothing; it pays E1 back (one record per
    -- cache-missing call) and that is the smaller number by 5×.
    -- `Thunk.get ⟨f⟩` is `f ()` by structure eta, so this is the same
    -- term: no proof in `IxCK/Kernel/Verify/Cached/*` moved.
    let prev : Unit → CoreFnsI md := fun _ => coreKnotI fe fuel
    -- The template's parameter is the mode, an enum passed down once
    -- per driver — nothing is built per knot level or per call.
    -- The two modes of `whnfCore` (official `cheap_proj`) under two
    -- memos: their results differ on a stuck projection.
    { whnfCore := fun c => if c then
          memoWhnfCoreCheapI (fun d e => whnfCoreBodyI mode (prev ()) fe true d e)
        else
          memoWhnfCoreFullI (fun d e => whnfCoreBodyI mode (prev ()) fe false d e)
      whnf := memoWhnfI fe
        (fun d e => whnfBodyI (prev ()) fe d e)
      infer := memoInferI (·.inferC) (fun st mp => { st with inferC := mp })
        (fun d e => inferBodyI mode (prev ()) fe d e)
      defeq := memoDefeqI
        (fun d a b => defeqBodyI mode (prev ()) fe d a b)
      annotate := memoAnnotI fe
        (fun d e => annotateBodyI (prev ()) fe d e)
      -- **The io slot** (task #170 / #172 B4), selected once per knot
      -- level: at `ioGate` the io body under its OWN memo
      -- (`CState.inferIOC` — the task-#170 memo ruling: a hit in the io
      -- memo never serves a full-infer query), tied to the io-grade
      -- view of the previous level (the grade propagates); at
      -- `ioGate = false` — no mode any more — the full inference
      -- closure, verbatim, under one memo, because the two grades are
      -- the same function there (task #170: "in R mode infer_only is
      -- just equivalent to infer").
      inferIO := if mode.ioGate then
          memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
            (fun d e => inferBodyIOI mode (prev ()).ioView fe d e)
        else
          memoInferI (·.inferC) (fun st mp => { st with inferC := mp })
            (fun d e => inferBodyI mode (prev ()) fe d e) }

/-! ## The named concrete cores

The template's whole point, spelled out: these are **definitions, not
clones** — one body, one name per family, and each unfolds to a term
with no `CheckMode` branch left in it.  Since the twin's retirement
the trusted core is the second instantiation of the same four bodies,
at `.trusted` (`…TC` below): of the `CheckMode` functions
(`IxCK/Kernel/Env.lean`) only `verifiedChecks` and `certs` differ
between the two constructors (`betaGate` does too, but every read of
it here sits under a `certs` read or a `verifiedChecks` read that is
off at `.trusted`), so **the `mode.verifiedChecks` reads plus the
`certAtI`/`certUnlessI`/`betaSkip`/`ioSkip` reads in this module are
the complete list of what the trusted mode omits**.

`whnfCoreBodyPC` is the P core's head normalization:
`CheckMode.betaSkip .verified` is `PropWhen.isNever`, so the surviving
branch reads the redex's **validated annotation datum**.  That is
data, and it is the licence's own subject (`WellDenotedV_beta_gate`), not
a flag.

B3 added the remaining three configured families.  Their config read
is `mode.verifiedChecks` — the λ-codomain sort check and the ∀/λ annotation
validation — which is `true` at `.verified`, so at the named core the `if`
is its own *then* arm by `rfl` and the check is unconditionally
present:

* `inferBodyPC` — the λ-chain codomain sort check and the ∀/λ
  chain-rule `pw` agreement, both unconditional;
* `defeqBodyPC` — the `pw`-agreement comparisons at the ∀/λ conversion
  clauses and inside `etaCertI`, unconditional;
* `annotateBodyPC` — the two annotation `pw` writes, unconditional.

**THE R HALF IS RETIRED** (2026-09-05).  `whnfCoreBodyRC`,
`inferBodyRC`, `defeqBodyRC` and `annotateBodyRC` were the same four
bodies at `cfgR` — every certificate unconditional, the census's part 2
§2(b) core.  The user's ruling removed the collapsed-model consistency
proof that was the R core's whole reason to exist, and with the
acceptance delta against the graded core measured at ZERO (B4: 225
fixtures plus init-full, byte-identical), the core went with its proof.
`cfgR` is gone, with the whole configuration record (task #185).

**`whnf` needs no instantiation and that is a finding, not an
omission.**  `whnfBodyI` (and `whnfStepI`/`whnfLoopI` under it) reads
no mode function at all: the whole δ/ι/β content sits in
`whnfCore`, which `whnf` reaches through the knot.

The `rfl` identities of the mode functions at the two constructors are
in `IxCK/Kernel/Verify/BetaGate.lean` (the implementation tier may not
import `Verify`): every landed statement about `inferBodyI mode`
(etc.) is a statement about this core at the concrete mode,
definitionally. -/

/-- **The P core's head-normalization body.**  Flag-free by
construction; the one surviving branch reads the validated annotation
datum. -/
def whnfCoreBodyPC (r : CoreFnsI md) (fe : @& FEnv md) : Bool → Nat → Expr md → (CheckCM md) (Expr md) :=
  whnfCoreBodyI .verified r fe

/-- **The P core's inference body.**  Flag-free:
`CheckMode.verifiedChecks .verified` is `true`, so the λ-codomain sort
check and the chain-rule annotation agreement are unconditional. -/
def inferBodyPC (r : CoreFnsI md) (fe : @& FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  inferBodyI .verified r fe

/-- **The P core's conversion body.**  Flag-free: the ∀/λ `pw`
agreement checks are unconditional. -/
def defeqBodyPC (r : CoreFnsI md) (fe : @& FEnv md) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  defeqBodyI .verified r fe

/-- **The P core's annotation pass.**  Flag-free: the two `pw` writes
are unconditional.  (Annotation stays its own pass in every core — the
user's concession; what the template removes is the *flag*, not the
pass.) -/
def annotateBodyPC (r : CoreFnsI md) (fe : @& FEnv md) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  annotateBodyI r fe

/-! ### The trusted core — the same bodies at `.trusted`

Unverified by construction (no capstone covers `.trusted`, and none will:
the mode is defined as *unvalidated*), but not a second
implementation: each definition below is its `…PC` sibling with the
mode swapped, and `verifiedChecks`/`certs` (both `false` at
`.trusted`) are the only reads that compute differently.
`annotateBodyI` reads no mode, so the annotation pass has one name for
both cores. -/

/-- **The trusted core's head-normalization body**: the β argument
certificate, the ι telescope certificates and index comparison, the
η/unit/K-rescue certificates and the projection certificate family
are all off (`CheckMode.certs .trusted`, `CheckMode.verifiedChecks
.trusted`); every guard and comparison official performs runs. -/
def whnfCoreBodyTC (r : CoreFnsI md) (fe : @& FEnv md) : Bool → Nat → Expr md → (CheckCM md) (Expr md) :=
  whnfCoreBodyI .trusted r fe

/-- **The trusted core's inference body**: the λ-codomain sort check
and the ∀/λ annotation validations are off; its io grade
(`inferBodyIOI .trusted`, the knot's `inferIO` slot) runs no
per-argument certificate at all (`ioSkip_trusted`). -/
def inferBodyTC (r : CoreFnsI md) (fe : @& FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  inferBodyI .trusted r fe

/-- **The trusted core's conversion body**: the ∀/λ `pw` agreement
checks (and `etaCertI`'s) are off, and so are the structure-η,
unit-like and K-rescue certificate families reached through
`stuckIrrelI`/`whnfCore`. -/
def defeqBodyTC (r : CoreFnsI md) (fe : @& FEnv md) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  defeqBodyI .trusted r fe

/-! ## Direct-call mutual knot (`@[csimp]` replacement for `coreKnotI`)

Placed after all logical definitions so auxiliary helpers never perturb the
pinned closure manifests. Passes `CoreFnsI` as a literal constructor of the
six mutual `fast*` entry points so `@[specialize r]` turns recursive knot calls
into direct static C calls without per-miss closure/record allocation.

Also folds three zero-proof-churn runtime optimizations into `coreKnotIFast`:
* **Pointer-reusing annotation** (`reuseAppWith`, `reuseProjWith`, `reuseLam`,
  `reuseForallE`, `AnnotStkFast`): avoids rebuilding unchanged nodes during
  `annotate` when children return pointer-equal.
* **1-arg application inference fast path** (`inferBodyIFast`,
  `inferBodyIOIFast`): skips `getAppArgsArr` allocation on 1-arg `.app f a`
  where `f` is not `.app`, substituting directly via `Expr.instantiate1C`.
* **Cached literal support flags** (`natOk`, `strOk`): evaluates
  `natLitSupportedF fe` and `strLitSupportedF fe` once at `coreKnotIFast` entry
  and threads them through `annotate`, `infer`, `inferIO`, `whnf`, and `defeq`. -/

/-- `Expr.withAddr` into the subsingleton `{ r : Expr md // r = c }`. -/
@[inline] def withExprEq {α : Type} {c : Expr md} (a : α)
    (k : USize → { r : Expr md // r = c }) : { r : Expr md // r = c } :=
  @Expr.withAddr α { r : Expr md // r = c }
    ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩ a k

/-- Pointer-reusing `Expr.app`: returns `orig` when both children are pointer-equal
to the originals (zero allocation, zero `hashW`/`data` recomputation), else
allocates `Expr.app f' a'`. -/
@[inline] def reuseAppWith (orig f a f' a' : Expr md) (h : orig = .app f a) : Expr md :=
  (withExprEq (c := Expr.app f' a') f fun pf =>
   withExprEq (c := Expr.app f' a') f' fun pf' =>
   if pf == pf' then
     withExprEq (c := Expr.app f' a') a fun pa =>
     withExprEq (c := Expr.app f' a') a' fun pa' =>
     if pa == pa' then
       match Expr.ptrDec f f', Expr.ptrDec a a' with
       | isTrue hf, isTrue ha => ⟨orig, by rw [h, hf, ha]⟩
       | _, _ => ⟨Expr.app f' a', rfl⟩
     else ⟨Expr.app f' a', rfl⟩
   else ⟨Expr.app f' a', rfl⟩).1

private theorem reuseAppWith_eq (orig f a f' a' : Expr md) (h : orig = .app f a) :
    reuseAppWith orig f a f' a' h = Expr.app f' a' :=
  Subtype.property (withExprEq (c := Expr.app f' a') f _)

/-- Pointer-reusing `Expr.proj`: returns `orig` when the subject is pointer-equal
to the original, else allocates `Expr.proj sn i e'`. -/
@[inline] def reuseProjWith (orig : Expr md) (sn : Key md) (i : Nat) (pe e' : Expr md)
    (h : orig = .proj sn i pe) : Expr md :=
  (withExprEq (c := Expr.proj sn i e') pe fun pp =>
   withExprEq (c := Expr.proj sn i e') e' fun pe' =>
   if pp == pe' then
     match Expr.ptrDec pe e' with
     | isTrue he => ⟨orig, by rw [h, he]⟩
     | isFalse _ => ⟨Expr.proj sn i e', rfl⟩
   else ⟨Expr.proj sn i e', rfl⟩).1

private theorem reuseProjWith_eq (orig : Expr md) (sn : Key md) (i : Nat) (pe e' : Expr md)
    (h : orig = .proj sn i pe) :
    reuseProjWith orig sn i pe e' h = Expr.proj sn i e' :=
  Subtype.property (withExprEq (c := Expr.proj sn i e') pe _)

/-- Pointer-reusing `Expr.lam`: returns `orig` when `orig = .lam ty b mb`,
`mb.pw = mb'.pw`, and both children are pointer-equal to the originals. -/
@[inline] def reuseLam (orig ty' b' : Expr md) (mb' : BinderMeta) : Expr md :=
  match h : orig with
  | .lam ty b mb =>
    if hp : mb.pw = mb'.pw then
      (withExprEq (c := Expr.lam ty' b' mb') ty fun pt =>
       withExprEq (c := Expr.lam ty' b' mb') ty' fun pt' =>
       if pt == pt' then
         withExprEq (c := Expr.lam ty' b' mb') b fun pb =>
         withExprEq (c := Expr.lam ty' b' mb') b' fun pb' =>
         if pb == pb' then
           match Expr.ptrDec ty ty', Expr.ptrDec b b' with
           | isTrue ht, isTrue hb =>
             ⟨orig, by
               rw [h, ht, hb]
               rcases mb with ⟨p₁, d₁⟩; rcases mb' with ⟨p₂, d₂⟩
               simp only at hp; subst hp
               rw [Subsingleton.elim d₁ d₂]⟩
           | _, _ => ⟨Expr.lam ty' b' mb', rfl⟩
         else ⟨Expr.lam ty' b' mb', rfl⟩
       else ⟨Expr.lam ty' b' mb', rfl⟩).1
    else Expr.lam ty' b' mb'
  | _ => Expr.lam ty' b' mb'

private theorem reuseLam_eq (orig ty' b' : Expr md) (mb' : BinderMeta) :
    reuseLam orig ty' b' mb' = Expr.lam ty' b' mb' := by
  cases orig <;> try rfl
  case lam ty b mb =>
    unfold reuseLam
    dsimp only
    split
    · exact Subtype.property (withExprEq (c := Expr.lam ty' b' mb') ty _)
    · rfl

/-- Pointer-reusing `Expr.forallE`: returns `orig` when `orig = .forallE ty b mb`,
`mb.pw = mb'.pw`, and both children are pointer-equal to the originals. -/
@[inline] def reuseForallE (orig ty' b' : Expr md) (mb' : BinderMeta) : Expr md :=
  match h : orig with
  | .forallE ty b mb =>
    if hp : mb.pw = mb'.pw then
      (withExprEq (c := Expr.forallE ty' b' mb') ty fun pt =>
       withExprEq (c := Expr.forallE ty' b' mb') ty' fun pt' =>
       if pt == pt' then
         withExprEq (c := Expr.forallE ty' b' mb') b fun pb =>
         withExprEq (c := Expr.forallE ty' b' mb') b' fun pb' =>
         if pb == pb' then
           match Expr.ptrDec ty ty', Expr.ptrDec b b' with
           | isTrue ht, isTrue hb =>
             ⟨orig, by
               rw [h, ht, hb]
               rcases mb with ⟨p₁, d₁⟩; rcases mb' with ⟨p₂, d₂⟩
               simp only at hp; subst hp
               rw [Subsingleton.elim d₁ d₂]⟩
           | _, _ => ⟨Expr.forallE ty' b' mb', rfl⟩
         else ⟨Expr.forallE ty' b' mb', rfl⟩
       else ⟨Expr.forallE ty' b' mb', rfl⟩).1
    else Expr.forallE ty' b' mb'
  | _ => Expr.forallE ty' b' mb'

private theorem reuseForallE_eq (orig ty' b' : Expr md) (mb' : BinderMeta) :
    reuseForallE orig ty' b' mb' = Expr.forallE ty' b' mb' := by
  cases orig <;> try rfl
  case forallE ty b mb =>
    unfold reuseForallE
    dsimp only
    split
    · exact Subtype.property (withExprEq (c := Expr.forallE ty' b' mb') ty _)
    · rfl

/-- Flat stack for `annotatePisIFast` / `annotateLamsIFast`: carries the original
binder node `orig` alongside `(ty', mb)` in one 4-field constructor. -/
inductive AnnotStkFast (md : Mode) where
  | nil
  | cons (orig ty' : Expr md) (mb : BinderMeta) (rest : AnnotStkFast md)

def AnnotStkFast.toList : AnnotStkFast md → List (AnnotBinderEntry md)
  | .nil => []
  | .cons _ ty' mb rest => (ty', mb) :: rest.toList

@[specialize md mk] def annotateBindersOutIFast
    (mk : Expr md → Expr md → Expr md → BinderMeta → Expr md)
    (d : Nat) (pw? : Option PropWhen) :
    AnnotStkFast md → Nat → Expr md → (CheckCM md) (Expr md)
  | .nil, _j, cur => pure cur
  | .cons orig ty' mb rest, j, cur => do
    let tyAbs ← abstractRangeM ty' d j
    let mb' := annotBinderMetaI pw? mb
    let node := mk orig tyAbs cur mb'
    annotateBindersOutIFast mk d (pw?.map fun _ => mb'.pw) rest (j - 1) node

private theorem annotateBindersOutIFast_eq
    (mk : Expr md → Expr md → Expr md → BinderMeta → Expr md)
    (mk₀ : Expr md → Expr md → BinderMeta → Expr md)
    (hmk : ∀ orig ty b mb, mk orig ty b mb = mk₀ ty b mb)
    (d : Nat) :
    ∀ (pw? : Option PropWhen) (stk : AnnotStkFast md) (j : Nat) (cur : Expr md),
      annotateBindersOutIFast mk d pw? stk j cur =
        annotateBindersOutI mk₀ d pw? stk.toList j cur
  | _, .nil, _, _ => rfl
  | pw?, .cons orig ty' mb rest, j, cur => by
    unfold annotateBindersOutIFast annotateBindersOutI AnnotStkFast.toList
    simp only [hmk, pure_bind]
    exact congrArg _ (funext fun tyAbs =>
      annotateBindersOutIFast_eq mk mk₀ hmk d _ rest (j - 1) _)

@[specialize md r] def annotatePisLeafIFast (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat)
    (t : Expr md) (k : Nat) (fvs : Array (Expr md)) (stk : AnnotStkFast md) :
    (CheckCM md) (Expr md) := do
  let to ← instListRevM t fvs
  let leaf' ← r.annotate (d + k) to
  let pw? ← annotatePisPwI r fe d k leaf'
  let cur ← abstractRangeM leaf' d k
  annotateBindersOutIFast reuseForallE d pw? stk (k - 1) cur

private theorem annotatePisLeafIFast_eq (r : CoreFnsI md) (fe : FEnv md) (d : Nat)
    (t : Expr md) (k : Nat) (fvs : Array (Expr md)) (stk : AnnotStkFast md) :
    annotatePisLeafIFast r fe d t k fvs stk =
      annotatePisLeafI r fe d t k fvs stk.toList := by
  unfold annotatePisLeafIFast annotatePisLeafI
  refine congrArg _ (funext fun to => congrArg _ (funext fun leaf' =>
    congrArg _ (funext fun pw? => congrArg _ (funext fun cur => ?_))))
  exact annotateBindersOutIFast_eq reuseForallE (fun ty b mb => .forallE ty b mb)
    reuseForallE_eq d pw? stk (k - 1) cur

@[specialize md r] def annotatePisIFast (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → AnnotStkFast md → (CheckCM md) (Expr md)
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .forallE ty body mb => do
      let tyo ← instListRevM ty fvs
      let ty' ← r.annotate (d + k) tyo
      let fv := Expr.fvar (d + k) ty'
      annotatePisIFast r fe d fuel body (k + 1) (fvs.push fv)
        (.cons t ty' mb stk)
    | _ => annotatePisLeafIFast r fe d t k fvs stk
  | 0, t, k, fvs, stk => annotatePisLeafIFast r fe d t k fvs stk

private theorem annotatePisIFast_eq (r : CoreFnsI md) (fe : FEnv md) (d : Nat) :
    ∀ (fuel : Nat) (t : Expr md) (k : Nat) (fvs : Array (Expr md)) (stk : AnnotStkFast md),
      annotatePisIFast r fe d fuel t k fvs stk =
        annotatePisI r fe d fuel t k fvs stk.toList
  | 0, t, k, fvs, stk => annotatePisLeafIFast_eq r fe d t k fvs stk
  | fuel + 1, t, k, fvs, stk => by
    unfold annotatePisIFast annotatePisI
    cases t
    case forallE ty body mb =>
      simp only [pure_bind]
      refine congrArg _ (funext fun tyo => congrArg _ (funext fun ty' => ?_))
      exact annotatePisIFast_eq r fe d fuel body (k + 1) _ (.cons _ ty' mb stk)
    all_goals exact annotatePisLeafIFast_eq r fe d _ k fvs stk

@[specialize md r] def annotateLamsLeafIFast (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat)
    (t : Expr md) (k : Nat) (fvs : Array (Expr md)) (stk : AnnotStkFast md) :
    (CheckCM md) (Expr md) := do
  let to ← instListRevM t fvs
  let leaf' ← r.annotate (d + k) to
  let pw? ← annotateLamsPwI r fe d k leaf'
  let cur ← abstractRangeM leaf' d k
  annotateBindersOutIFast reuseLam d pw? stk (k - 1) cur

private theorem annotateLamsLeafIFast_eq (r : CoreFnsI md) (fe : FEnv md) (d : Nat)
    (t : Expr md) (k : Nat) (fvs : Array (Expr md)) (stk : AnnotStkFast md) :
    annotateLamsLeafIFast r fe d t k fvs stk =
      annotateLamsLeafI r fe d t k fvs stk.toList := by
  unfold annotateLamsLeafIFast annotateLamsLeafI
  refine congrArg _ (funext fun to => congrArg _ (funext fun leaf' =>
    congrArg _ (funext fun pw? => congrArg _ (funext fun cur => ?_))))
  exact annotateBindersOutIFast_eq reuseLam (fun ty b mb => .lam ty b mb)
    reuseLam_eq d pw? stk (k - 1) cur

@[specialize md r] def annotateLamsIFast (r : CoreFnsI md) (fe : @& FEnv md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → AnnotStkFast md → (CheckCM md) (Expr md)
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .lam ty body mb => do
      let tyo ← instListRevM ty fvs
      let ty' ← r.annotate (d + k) tyo
      let fv := Expr.fvar (d + k) ty'
      annotateLamsIFast r fe d fuel body (k + 1) (fvs.push fv)
        (.cons t ty' mb stk)
    | _ => annotateLamsLeafIFast r fe d t k fvs stk
  | 0, t, k, fvs, stk => annotateLamsLeafIFast r fe d t k fvs stk

private theorem annotateLamsIFast_eq (r : CoreFnsI md) (fe : FEnv md) (d : Nat) :
    ∀ (fuel : Nat) (t : Expr md) (k : Nat) (fvs : Array (Expr md)) (stk : AnnotStkFast md),
      annotateLamsIFast r fe d fuel t k fvs stk =
        annotateLamsI r fe d fuel t k fvs stk.toList
  | 0, t, k, fvs, stk => annotateLamsLeafIFast_eq r fe d t k fvs stk
  | fuel + 1, t, k, fvs, stk => by
    unfold annotateLamsIFast annotateLamsI
    cases t
    case lam ty body mb =>
      simp only [pure_bind]
      refine congrArg _ (funext fun tyo => congrArg _ (funext fun ty' => ?_))
      exact annotateLamsIFast_eq r fe d fuel body (k + 1) _ (.cons _ ty' mb stk)
    all_goals exact annotateLamsLeafIFast_eq r fe d _ k fvs stk

/-- Pointer-reusing `annotateBodyI` using cached literal-support flags. -/
@[specialize md r] def annotateBodyIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  match he : e with
  | .bvar _ | .sort _ | .const .. => pure e
  | .fvar idx _ =>
    if idx < depth then pure e
    else throw (.invalid "free variable out of scope")
  | .lit (.natVal _) =>
    if natOk then pure e
    else throw (.invalid "Nat literal without the Nat basis declarations")
  | .lit (.strVal _) =>
    if strOk then pure e
    else throw (.notImplemented
      "string literals before the String support declarations")
  | .app f a => do
    let f' ← r.annotate depth f
    let a' ← r.annotate depth a
    pure (reuseAppWith e f a f' a' he)
  | .forallE ty body mb => withChain depth e do
    let ty' ← r.annotate depth ty
    let fv := Expr.fvar depth ty'
    let fuel ← peelFuelToM true (·.annotC) body
    annotatePisIFast r fe depth fuel body 1 #[fv] (.cons e ty' mb .nil)
  | .lam ty body mb => withChain depth e do
    if (← bvarBoundM e) = 0 then do
      let ty' ← r.annotate depth ty
      let fv := Expr.fvar depth ty'
      let fuel ← peelFuelToM false (·.annotC) body
      annotateLamsIFast r fe depth fuel body 1 #[fv] (.cons e ty' mb .nil)
    else do
      let ty' ← r.annotate depth ty
      let fv := Expr.fvar depth ty'
      let ob ← inst1M body fv
      let body' ← r.annotate (depth + 1) ob
      let bAbs ← abstract1M body' depth
      let pw ← if !pwWritten mb.pw then
          annotPwLamI r fe (depth + 1) body'
        else pure mb.pw
      pure (reuseLam e ty' bAbs (mb.withPw pw))
  | .letE .. => annotateBodyI r fe depth e
  | .proj sn i pe => do
    let e' ← r.annotate depth pe
    let tpe ← r.inferIO depth e'
    let te ← r.whnf depth tpe
    match Expr.getAppFn te with
    | .const T _ => do
      match fe.findProj? T i with
      | some entry => do
        if hT : T = sn then do
          unless Expr.appSpineLen te 0 = entry.numParams do
            throw (.invalid "projection parameter mismatch")
          pure (reuseProjWith e T i pe e' (by rw [he, hT]))
        else
          throw (.invalid "invalid projection: the node names another structure")
      | none =>
        throw (if (fe.findProj? T 0).isSome then
            CheckError.invalid "projection index out of range"
          else .notImplemented "projection on a non-structure-like type")
    | _ => throw (.notImplemented "projection on a non-structure type")

private theorem appSpineLen_eq_getAppArgsAccC_len (e : Expr md) :
    ∀ acc : List (Expr md), Expr.appSpineLen e acc.length = (Expr.getAppArgsAccC e acc).length := by
  induction e with
  | app f a ihf _ =>
    intro acc
    simp only [Expr.appSpineLen, Expr.getAppArgsAccC]
    exact ihf (a :: acc)
  | _ => intro acc; rfl

private theorem annotateBodyIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (e : Expr md) :
    annotateBodyIFast r fe (natLitSupportedF fe) (strLitSupportedF fe) depth e =
      annotateBodyI r fe depth e := by
  cases e with
  | bvar _ | sort _ | const _ _ | fvar _ _ | letE _ _ _ _ => rfl
  | lit l => cases l <;> rfl
  | app f a =>
    simp only [annotateBodyIFast, annotateBodyI, reuseAppWith_eq]
  | forallE ty body mb =>
    simp only [annotateBodyIFast, annotateBodyI, withChain, pure_bind]
    refine congrArg _ (funext fun ty' => congrArg _ (funext fun fuel => ?_))
    exact annotatePisIFast_eq r fe depth fuel body 1 #[Expr.fvar depth ty'] (.cons _ ty' mb .nil)
  | lam ty body mb =>
    simp only [annotateBodyIFast, annotateBodyI, withChain, pure_bind]
    refine congrArg _ (funext fun bnd => ?_)
    split
    · refine congrArg _ (funext fun ty' => congrArg _ (funext fun fuel => ?_))
      exact annotateLamsIFast_eq r fe depth fuel body 1 #[Expr.fvar depth ty'] (.cons _ ty' mb .nil)
    · refine congrArg _ (funext fun ty' => congrArg _ (funext fun ob =>
        congrArg _ (funext fun body' => congrArg _ (funext fun bAbs => ?_))))
      simp only [reuseLam_eq]
  | proj sn i pe =>
    simp only [annotateBodyIFast, annotateBodyI, pure_bind]
    refine congrArg _ (funext fun e' => congrArg _ (funext fun tpe =>
      congrArg _ (funext fun te => ?_)))
    cases Expr.getAppFn te
    case const T us =>
      dsimp only
      cases fe.findProj? T i with
      | none => rfl
      | some entry =>
        by_cases hT : T = sn
        · simp only [hT, ↓reduceDIte, ↓reduceIte, reuseProjWith_eq, Expr.getAppArgsC,
            ← appSpineLen_eq_getAppArgsAccC_len te [], List.length_nil]
        · simp only [hT, ↓reduceDIte, ↓reduceIte, LoopStep.throw_bind]
    all_goals rfl

private theorem instantiateRevRange_eq_self_of_bvar0 {md : Mode}
    (e : Expr md) (vs : Array (Expr md)) {s i : Nat}
    (hb : bvarOfData e.data = 0) :
    Expr.instantiateRevRange e vs s i = e := by
  unfold Expr.instantiateRevRange
  by_cases hk : min i vs.size - s = 0
  · rw [dite_eq_left hk]
  · rw [dite_eq_right hk]
    have hle : e.bvarB ≤ 0 :=
      Expr.bvarB_le_of_bvarOfData_le (d := 0) (by decide) (by rw [hb]; exact UInt64.le_refl _)
    cases hdec : Expr.bvarLeDec e 0 with
    | isTrue _ => rfl
    | isFalse hne => exact absurd hle hne

/-- Out-of-line slow path for `inferSpineIFastLoop` / `inferSpineIOIFastLoop`
when `s ≠ i`: checks `bvarOfData e.data == 0` in 1 instruction before
calling `Expr.instantiateRevRange`, keeping the spine loops compact for L1
icache and specialization. -/
@[noinline, specialize md] def instRevRangeSlow {md : Mode} (e : Expr md)
    (args : @& Array (Expr md)) (s i : USize) : Expr md :=
  if bvarOfData e.data == 0 then e
  else Expr.instantiateRevRange e args s.toNat i.toNat

private theorem instRevRangeIf_eq {md : Mode} (e : Expr md) (args : Array (Expr md))
    (s i : USize) :
    (if s == i then e else instRevRangeSlow e args s i) =
      Expr.instantiateRevRange e args s.toNat i.toNat := by
  by_cases hsi : (s == i) = true
  · rw [ite_eq_left hsi]
    have heq : s = i := beq_iff_eq.mp hsi
    subst heq
    unfold Expr.instantiateRevRange
    have hk : min s.toNat args.size - s.toNat = 0 := by omega
    rw [dite_eq_left hk]
  · rw [ite_eq_right hsi]
    unfold instRevRangeSlow
    by_cases hb : (bvarOfData e.data == 0) = true
    · rw [ite_eq_left hb, instantiateRevRange_eq_self_of_bvar0 e args (beq_iff_eq.mp hb)]
    · rw [ite_eq_right hb]

/-- Unboxed `USize`-cursor twin of `inferSpineI`: uses `args.uget` and skips
`instantiateRevRange` when `s == i` (register compare) or `bvarOfData == 0`. -/
@[specialize md r] def inferSpineIFastLoop (r : CoreFnsI md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) : (CheckCM md) (Expr md) :=
  if hi : i < n then
    have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    let a := args.uget i hi'
    let i1 := i + 1
    match ty with
    | .forallE dom body _mt => do
      let dom' := if s == i then dom else instRevRangeSlow dom args s i
      let ta ← r.infer depth a
      unless ← r.defeq depth ta dom' do
        throw (.invalid (Msg.withTerms "application type mismatch"
          [("argument", a), ("argument has type", ta), ("but is expected to have type", dom')]))
      inferSpineIFastLoop r fe depth body args n hn hlt s i1
    | _ => do
      let ty' := if s == i then ty else instRevRangeSlow ty args s i
      let w ← r.whnf depth ty'
      match w with
      | .forallE dom body _mt => do
        let ta ← r.infer depth a
        unless ← r.defeq depth ta dom do
          throw (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        inferSpineIFastLoop r fe depth body args n hn hlt i i1
      | _ => throw (.invalid (Msg.withTerms "function expected"
        [("argument", a), ("function has type", w)]))
  else
    pure (if s == i then ty else instRevRangeSlow ty args s i)
termination_by args.size - i.toNat
decreasing_by
  all_goals
    have hlt' := hlt
    simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem inferSpineIFastLoop_eq (r : CoreFnsI md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) :
    inferSpineIFastLoop r fe depth ty args n hn hlt s i =
      inferSpineI r fe depth ty args s.toNat i.toNat := by
  rw [inferSpineIFastLoop, inferSpineI]
  by_cases hi : i < n
  · have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    have hlt' := hlt; simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left hi, dite_eq_left hi']
    dsimp only [Array.uget]
    cases ty
    case forallE dom body mt =>
      dsimp only
      rw [instRevRangeIf_eq]
      refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
      cases ok with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rw [inferSpineIFastLoop_eq r fe depth body args n hn hlt s (i + 1), hinc]
    all_goals
      dsimp only
      rw [instRevRangeIf_eq]
      refine congrArg _ (funext fun w => ?_)
      cases w
      case forallE dom body mt =>
        dsimp only
        refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
        cases ok with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [inferSpineIFastLoop_eq r fe depth body args n hn hlt i (i + 1), hinc]
      all_goals rfl
  · have hi' : ¬ i.toNat < args.size := fun hlti =>
      hi (USize.lt_iff_toNat_lt.mpr (by rw [hn]; exact hlti))
    rw [dite_eq_right hi, dite_eq_right hi', instRevRangeIf_eq]
termination_by args.size - i.toNat
decreasing_by
  all_goals omega

@[inline, specialize md r] def inferSpineIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md)) : (CheckCM md) (Expr md) :=
  if hlt : args.size < USize.size then
    have hn : args.size.toUSize.toNat = args.size := by
      have hlt' := hlt; simp only [USize.size] at hlt'
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hlt']
    inferSpineIFastLoop r fe depth ty args args.size.toUSize hn hlt 0 0
  else
    inferSpineI r fe depth ty args 0 0

private theorem inferSpineIFast_eq (r : CoreFnsI md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md)) :
    inferSpineIFast r fe depth ty args = inferSpineI r fe depth ty args 0 0 := by
  unfold inferSpineIFast
  split
  · rw [inferSpineIFastLoop_eq]; rfl
  · rfl

/-- Unboxed `USize`-cursor twin of `inferSpineIOI`. -/
@[specialize mode md r] def inferSpineIOIFastLoop (r : CoreFnsI md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) : (CheckCM md) (Expr md) :=
  if hi : i < n then
    have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    let a := args.uget i hi'
    let i1 := i + 1
    match ty with
    | .forallE dom body mt => do
      unless mode.ioSkip mt.pw do
        let dom' := if s == i then dom else instRevRangeSlow dom args s i
        let ta ← r.infer depth a
        unless ← r.defeq depth ta dom' do
          throw (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom')]))
      inferSpineIOIFastLoop r fe depth body args n hn hlt s i1
    | _ => do
      let ty' := if s == i then ty else instRevRangeSlow ty args s i
      let w ← r.whnf depth ty'
      match w with
      | .forallE dom body mt => do
        unless mode.ioSkip mt.pw do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta dom do
            throw (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        inferSpineIOIFastLoop r fe depth body args n hn hlt i i1
      | _ => throw (.invalid (Msg.withTerms "function expected"
        [("argument", a), ("function has type", w)]))
  else
    pure (if s == i then ty else instRevRangeSlow ty args s i)
termination_by args.size - i.toNat
decreasing_by
  all_goals
    have hlt' := hlt
    simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem inferSpineIOIFastLoop_eq (r : CoreFnsI md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) :
    inferSpineIOIFastLoop mode r fe depth ty args n hn hlt s i =
      inferSpineIOI mode r fe depth ty args s.toNat i.toNat := by
  rw [inferSpineIOIFastLoop, inferSpineIOI]
  by_cases hi : i < n
  · have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    have hlt' := hlt; simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left hi, dite_eq_left hi']
    dsimp only [Array.uget]
    cases ty
    case forallE dom body mt =>
      dsimp only
      cases mode.ioSkip mt.pw
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [instRevRangeIf_eq]
        refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
        cases ok with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [inferSpineIOIFastLoop_eq r fe depth body args n hn hlt s (i + 1), hinc]
      · simp only [↓reduceIte]
        rw [inferSpineIOIFastLoop_eq r fe depth body args n hn hlt s (i + 1), hinc]
    all_goals
      dsimp only
      rw [instRevRangeIf_eq]
      refine congrArg _ (funext fun w => ?_)
      cases w
      case forallE dom body mt =>
        dsimp only
        cases mode.ioSkip mt.pw
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
          cases ok with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [inferSpineIOIFastLoop_eq r fe depth body args n hn hlt i (i + 1), hinc]
        · simp only [↓reduceIte]
          rw [inferSpineIOIFastLoop_eq r fe depth body args n hn hlt i (i + 1), hinc]
      all_goals rfl
  · have hi' : ¬ i.toNat < args.size := fun hlti =>
      hi (USize.lt_iff_toNat_lt.mpr (by rw [hn]; exact hlti))
    rw [dite_eq_right hi, dite_eq_right hi', instRevRangeIf_eq]
termination_by args.size - i.toNat
decreasing_by
  all_goals omega

@[inline, specialize mode md r] def inferSpineIOIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md)) : (CheckCM md) (Expr md) :=
  if hlt : args.size < USize.size then
    have hn : args.size.toUSize.toNat = args.size := by
      have hlt' := hlt; simp only [USize.size] at hlt'
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hlt']
    inferSpineIOIFastLoop mode r fe depth ty args args.size.toUSize hn hlt 0 0
  else
    inferSpineIOI mode r fe depth ty args 0 0

private theorem inferSpineIOIFast_eq (r : CoreFnsI md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md)) :
    inferSpineIOIFast mode r fe depth ty args =
      inferSpineIOI mode r fe depth ty args 0 0 := by
  unfold inferSpineIOIFast
  split
  · rw [inferSpineIOIFastLoop_eq]; rfl
  · rfl

private theorem inferSpineI_single (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (tf a : Expr md) :
    inferSpineI r fe depth tf #[a] 0 0 =
      (match tf with
      | .forallE dom body _ => do
        let ta ← r.infer depth a
        unless ← r.defeq depth ta dom do
          throw (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        pure (Expr.instantiate1C body a 0)
      | _ => do
        let w ← r.whnf depth tf
        match w with
        | .forallE dom body _ => do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta dom do
            throw (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
          pure (Expr.instantiate1C body a 0)
        | _ => throw (.invalid (Msg.withTerms "function expected"
          [("argument", a), ("function has type", w)]))) := by
  have hsz : #[a].size = 1 := rfl
  have hget : (#[a])[0] = a := rfl
  have hdone : ∀ (body : Expr md),
      inferSpineI r fe depth body #[a] 0 1 = pure (Expr.instantiate1C body a 0) := fun body => by
    rw [inferSpineI]
    simp only [hsz, Nat.lt_irrefl, ↓reduceDIte]
    rw [instantiateRevRange_single]
  have hempty : ∀ (e : Expr md), Expr.instantiateRevRange e #[a] 0 0 = e := fun _ => rfl
  rw [inferSpineI]
  simp only [hsz, Nat.zero_lt_one, ↓reduceDIte, hget]
  cases tf
  case forallE dom body mt =>
    dsimp only
    simp only [hempty]
    refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
    cases ok <;> simp [hdone]
  all_goals
    dsimp only
    simp only [hempty]
    refine congrArg _ (funext fun w => ?_)
    cases w
    case forallE dom body mt =>
      dsimp only
      refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
      cases ok <;> simp [hdone]
    all_goals rfl

private theorem inferSpineIOI_single (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (tf a : Expr md) :
    inferSpineIOI mode r fe depth tf #[a] 0 0 =
      (match tf with
      | .forallE dom body mt => do
        unless mode.ioSkip mt.pw do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta dom do
            throw (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        pure (Expr.instantiate1C body a 0)
      | _ => do
        let w ← r.whnf depth tf
        match w with
        | .forallE dom body mt => do
          unless mode.ioSkip mt.pw do
            let ta ← r.infer depth a
            unless ← r.defeq depth ta dom do
              throw (.invalid (Msg.withTerms "application type mismatch"
                [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
          pure (Expr.instantiate1C body a 0)
        | _ => throw (.invalid (Msg.withTerms "function expected"
          [("argument", a), ("function has type", w)]))) := by
  have hsz : #[a].size = 1 := rfl
  have hget : (#[a])[0] = a := rfl
  have hdone : ∀ (body : Expr md),
      inferSpineIOI mode r fe depth body #[a] 0 1 = pure (Expr.instantiate1C body a 0) := fun body => by
    rw [inferSpineIOI]
    simp only [hsz, Nat.lt_irrefl, ↓reduceDIte]
    rw [instantiateRevRange_single]
  have hempty : ∀ (e : Expr md), Expr.instantiateRevRange e #[a] 0 0 = e := fun _ => rfl
  rw [inferSpineIOI]
  simp only [hsz, Nat.zero_lt_one, ↓reduceDIte, hget]
  cases tf
  case forallE dom body mt =>
    dsimp only
    simp only [hempty]
    cases mode.ioSkip mt.pw
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
      cases ok <;> simp [hdone]
    · simp [hdone]
  all_goals
    dsimp only
    simp only [hempty]
    refine congrArg _ (funext fun w => ?_)
    cases w
    case forallE dom body mt =>
      dsimp only
      cases mode.ioSkip mt.pw
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine congrArg _ (funext fun ta => congrArg _ (funext fun ok => ?_))
        cases ok <;> simp [hdone]
      · simp [hdone]
    all_goals rfl

/-- `inferBodyI` with 1-argument `.app f a` array-free fast path, unboxed
`USize` spine loop (`inferSpineIFast`), and cached literal-support flags. -/
@[specialize mode md r] def inferBodyIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  match e with
  | .const n us => do
    match fe.find? n with
    | none => throw (unknownConstError n)
    | some ci =>
      unless !ci.isTowerEntry do
        throw (.invalid msg!"projection table entry used as a constant {n}")
      let cv := ci.toConstantVal
      unless sameLen us cv.levelParams do
        throw (.invalid msg!"incorrect number of universe levels for {n}")
      constTyAtWithM n cv us
  | .lit (.natVal _) =>
    if natOk then pure (Expr.const natName [])
    else throw (.invalid "Nat literal without the Nat basis declarations")
  | .lit (.strVal _) =>
    if strOk then pure (Expr.const stringName [])
    else throw (.notImplemented
      "string literals before the String support declarations")
  | .app f a =>
    match f with
    | .app _ _ => do
      let h := Expr.getAppFn f
      let args := Expr.getAppArgsArr e
      let tf ← r.infer depth h
      inferSpineIFast r fe depth tf args
    | _ => do
      let tf ← r.infer depth f
      match tf with
      | .forallE dom body _ => do
        let ta ← r.infer depth a
        unless ← r.defeq depth ta dom do
          throw (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        pure (Expr.instantiate1C body a 0)
      | _ => do
        let w ← r.whnf depth tf
        match w with
        | .forallE dom body _ => do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta dom do
            throw (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
          pure (Expr.instantiate1C body a 0)
        | _ => throw (.invalid (Msg.withTerms "function expected"
          [("argument", a), ("function has type", w)]))
  | _ => inferBodyI mode r fe depth e

private theorem array_replicate_one_set! (e a : Expr md) :
    (Array.replicate 1 e).set! 0 a = #[a] := rfl

private theorem inferBodyIFast_eq (r : CoreFnsI md) (fe : FEnv md)
    (depth : Nat) (e : Expr md) :
    inferBodyIFast mode r fe (natLitSupportedF fe) (strLitSupportedF fe) depth e =
      inferBodyI mode r fe depth e := by
  cases e with
  | const n us =>
    simp only [inferBodyIFast, inferBodyI, pure_bind, sameLen_eq, beq_iff_eq]
  | lit l => cases l <;> rfl
  | app f a =>
    cases f
    case app f' a' =>
      unfold inferBodyIFast inferBodyI
      dsimp only [Expr.getAppFn]
      refine congrArg _ (funext fun tf => inferSpineIFast_eq r fe depth tf _)
    all_goals
      unfold inferBodyIFast inferBodyI
      dsimp only [Expr.getAppFn, Expr.getAppArgsArr, Expr.appSpineLen, Expr.getAppArgsArrGo]
      rw [array_replicate_one_set!]
      refine congrArg _ (funext fun tf => ?_)
      rw [inferSpineI_single]; cases tf <;> rfl
  | _ => rfl

/-- `inferBodyIOI` with 1-argument `.app f a` array-free fast path, unboxed
`USize` spine loop (`inferSpineIOIFast`), and cached literal-support flags. -/
@[specialize mode md r] def inferBodyIOIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  match e with
  | .app f a =>
    match f with
    | .app _ _ => do
      let h := Expr.getAppFn f
      let args := Expr.getAppArgsArr e
      let tf ← r.infer depth h
      inferSpineIOIFast mode r fe depth tf args
    | _ => do
      let tf ← r.infer depth f
      match tf with
      | .forallE dom body mt => do
        unless mode.ioSkip mt.pw do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta dom do
            throw (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        pure (Expr.instantiate1C body a 0)
      | _ => do
        let w ← r.whnf depth tf
        match w with
        | .forallE dom body mt => do
          unless mode.ioSkip mt.pw do
            let ta ← r.infer depth a
            unless ← r.defeq depth ta dom do
              throw (.invalid (Msg.withTerms "application type mismatch"
                [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
          pure (Expr.instantiate1C body a 0)
        | _ => throw (.invalid (Msg.withTerms "function expected"
          [("argument", a), ("function has type", w)]))
  | .const n us => do
    match fe.find? n with
    | none => throw (unknownConstError n)
    | some ci =>
      unless !ci.isTowerEntry do
        throw (.invalid msg!"projection table entry used as a constant {n}")
      let cv := ci.toConstantVal
      unless sameLen us cv.levelParams do
        throw (.invalid msg!"incorrect number of universe levels for {n}")
      constTyAtWithM n cv us
  | .lit (.natVal _) =>
    if natOk then pure (Expr.const natName [])
    else throw (.invalid "Nat literal without the Nat basis declarations")
  | .lit (.strVal _) =>
    if strOk then pure (Expr.const stringName [])
    else throw (.notImplemented
      "string literals before the String support declarations")
  | _ => inferBodyIOI mode r fe depth e

private theorem inferBodyIOIFast_eq (r : CoreFnsI md) (fe : FEnv md)
    (depth : Nat) (e : Expr md) :
    inferBodyIOIFast mode r fe (natLitSupportedF fe) (strLitSupportedF fe) depth e =
      inferBodyIOI mode r fe depth e := by
  cases e with
  | const n us =>
    simp only [inferBodyIOIFast, inferBodyIOI, inferBodyI, pure_bind, sameLen_eq, beq_iff_eq]
  | lit l => cases l <;> rfl
  | app f a =>
    cases f
    case app f' a' =>
      unfold inferBodyIOIFast inferBodyIOI
      dsimp only [Expr.getAppFn]
      refine congrArg _ (funext fun tf => inferSpineIOIFast_eq mode r fe depth tf _)
    all_goals
      unfold inferBodyIOIFast inferBodyIOI
      dsimp only [Expr.getAppFn, Expr.getAppArgsArr, Expr.appSpineLen, Expr.getAppArgsArrGo]
      rw [array_replicate_one_set!]
      refine congrArg _ (funext fun tf => ?_)
      rw [inferSpineIOI_single]; cases tf <;> rfl
  | _ => rfl

/-- `reduceNatI` using the cached `natOk` flag instead of re-querying
`natLitSupportedF fe` on every literal reduction. -/
@[specialize md r] def reduceNatIFast (r : CoreFnsI md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) : (CheckCM md) (Option (Expr md)) := do
  match e with
  | .app f₁ b =>
    match f₁ with
    | .const c us =>
      match us with
      | _ :: _ => pure none
      | [] =>
        match c with
        | .role .natSucc =>
          if natOk then do
            let w ← r.whnf depth b
            match rawNatLitC? w with
            | some n => pure (some (Expr.lit (.natVal (n + 1))))
            | none => pure none
          else pure none
        | _ => pure none
    | .app f₂ a =>
      match f₂ with
      | .const c us =>
        match us with
        | _ :: _ => pure none
        | [] =>
          match NatBinOp.ofKey? c with
          | none => pure none
          | some op =>
            if natOpStoredF fe c then do
              let w₁ ← r.whnf depth a
              match rawNatLitC? w₁ with
              | some n₁ => do
                let w₂ ← r.whnf depth b
                match rawNatLitC? w₂ with
                | some n₂ => pure (op.resultExec n₁ n₂)
                | none => pure none
              | none => pure none
            else if op.isWf && natOk then do
              let w₁ ← r.whnf depth a
              match rawNatLitC? w₁ with
              | some _ => do
                let w₂ ← r.whnf depth b
                match rawNatLitC? w₂ with
                | some _ => throw (.notImplemented
                    msg!"native Nat computation on literals ({c})")
                | none => pure none
              | none => pure none
            else pure none
      | _ => pure none
    | _ => pure none
  | _ => pure none

private theorem reduceNatIFast_eq (r : CoreFnsI md) (fe : FEnv md) :
    reduceNatIFast r fe (natLitSupportedF fe) = reduceNatI r fe := rfl

@[specialize md r] def whnfStepRFast (r : CoreFnsI md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) (litDone : Bool) (e : Expr md) : (CheckCM md) (LoopStep (Expr md)) := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNatIFast r fe natOk depth e₁ with
  | some e₂ => if litDone && e₂.isLit then pure (.done e₂) else pure (.next e₂)
  | none =>
    match ← unfoldDefinitionI fe e₁ with
    | some e₂ => pure (.next e₂)
    | none => pure (.done e₁)

@[specialize md r] def whnfLoopFastN (r : CoreFnsI md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) : Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    match ← whnfStepRFast r fe natOk depth (n != 0) e with
    | .next e' => whnfLoopFastN r fe natOk depth n e'
    | .done x => pure x

private theorem whnfLoopFastN_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) :
    ∀ n e, whnfLoopFastN r fe (natLitSupportedF fe) depth n e =
      whnfLoopI r fe depth n e
  | 0, _ => rfl
  | n + 1, e => by
    rw [whnfLoopFastN, whnfLoopI, whnfStepI_factor]
    have hstep : whnfStepRFast r fe (natLitSupportedF fe) depth (n != 0) e =
        whnfStepR r fe depth (n != 0) e := rfl
    rw [hstep]
    refine congrArg _ (funext fun s => ?_)
    cases s with
    | next e' => exact whnfLoopFastN_eq r fe depth n e'
    | done x => rfl

@[specialize md r] def whnfBodyIFast (r : CoreFnsI md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  whnfLoopFastN r fe natOk depth whnfLoopFuel e

private theorem whnfBodyIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
    whnfBodyIFast r fe (natLitSupportedF fe) depth e = whnfBodyI r fe depth e :=
  whnfLoopFastN_eq r fe depth whnfLoopFuel e

@[specialize mode md r] def lazyDeltaReductionIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (natOk : Bool) (depth : Nat) : Nat → Expr md → Expr md → (CheckCM md) (LazyRes md)
  | 0, _, _ => throw (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b => do
    match ← defeqOffsetI r depth a b with
    | some v => pure (.verdict v)
    | none =>
    let fold := !Expr.hasFvar a && !Expr.hasFvar b
    match ← (if fold then reduceNatIFast r fe natOk depth a else pure none) with
    | some a₂ => do
      let v ← r.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatIFast r fe natOk depth b else pure none) with
    | some b₂ => do
      let v ← r.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStepI mode r fe depth a b with
    | .cont a' b' => lazyDeltaReductionIFast r fe natOk depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

private theorem lazyDeltaReductionIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) :
    ∀ n a b, lazyDeltaReductionIFast mode r fe (natLitSupportedF fe) depth n a b =
      lazyDeltaReductionI mode r fe depth n a b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    unfold lazyDeltaReductionIFast lazyDeltaReductionI
    simp only [pure_bind, reduceNatIFast_eq]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | some _ => rfl
    | none =>
      dsimp only
      refine congrArg _ (funext fun o1 => ?_)
      cases o1 with
      | some _ => rfl
      | none =>
        dsimp only
        refine congrArg _ (funext fun o2 => ?_)
        cases o2 with
        | some _ => rfl
        | none =>
          dsimp only
          refine congrArg _ (funext fun step => ?_)
          cases step with
          | cont a' b' => exact lazyDeltaReductionIFast_eq r fe depth n a' b'
          | eq | diff | unknown => rfl

@[specialize mode md r] def defeqStuckIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (strOk : Bool) (depth : Nat) (a b : Expr md) : (CheckCM md) Bool :=
  match a, b with
  | .lit (.strVal s), .app (.const cO []) _ =>
    if cO == stringOfListName && strOk then
      r.defeq depth (strLitToConstructor s) b
    else stuckIrrelI mode r fe depth a b
  | .app (.const cO []) _, .lit (.strVal s) =>
    if cO == stringOfListName && strOk then
      r.defeq depth a (strLitToConstructor s)
    else stuckIrrelI mode r fe depth a b
  | _, _ => defeqStuckI mode r fe depth a b

private theorem defeqStuckIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (a b : Expr md) :
    defeqStuckIFast mode r fe (strLitSupportedF fe) depth a b =
      defeqStuckI mode r fe depth a b := by
  unfold defeqStuckIFast
  split
  · next s cO x =>
    unfold defeqStuckI
    simp only [pure_bind, true_and]
    by_cases h1 : (cO == stringOfListName) = true <;>
      by_cases h2 : strLitSupportedF fe = true <;> simp [h1, h2]
  · next cO x s =>
    unfold defeqStuckI
    simp only [pure_bind, true_and]
    by_cases h1 : (cO == stringOfListName) = true <;>
      by_cases h2 : strLitSupportedF fe = true <;> simp [h1, h2]
  · rfl

@[specialize mode md r] def defeqBodyIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (a b : Expr md) : (CheckCM md) Bool := do
  if a == b then pure true else
  let bt := Expr.isBoolTrue b
  let af := Expr.hasFvar a
  if ← (if bt && !af then boolTrueShortcutI r depth a
      else pure false) then pure true else
  let a' ← r.whnfCore true depth a
  let b' ← r.whnfCore true depth b
  match ← quickDefEqI mode r depth a' b' with
  | some v => pure v
  | none =>
  if ← propIrrelI r fe depth a' b' then pure true else
  match ← lazyDeltaReductionIFast mode r fe natOk depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairI mode r fe depth a₁ b₁ then pure true else
  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
    defeqStuckIFast mode r fe strOk depth a₁ b₁ else
  let a₂ ← r.whnfCore false depth a₁
  let b₂ ← r.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckIFast mode r fe strOk depth a₁ b₁
  else r.defeq depth a₂ b₂

private theorem defeqBodyIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (a b : Expr md) :
    defeqBodyIFast mode r fe (natLitSupportedF fe) (strLitSupportedF fe) depth a b =
      defeqBodyI mode r fe depth a b := by
  unfold defeqBodyIFast defeqBodyI
  simp only [pure_bind, lazyDeltaReductionIFast_eq, defeqStuckIFast_eq]

/-- `defeqBodyIFast` when `a == b` has already been tested and returned `false`
by `memoDefeqIFast`, eliminating the duplicate `beqGoX` call on every `defeqC` miss. -/
@[specialize mode md r] def defeqBodyNoEqIFast (r : CoreFnsI md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (a b : Expr md) : (CheckCM md) Bool := do
  let bt := Expr.isBoolTrue b
  let af := Expr.hasFvar a
  if ← (if bt && !af then boolTrueShortcutI r depth a
      else pure false) then pure true else
  let a' ← r.whnfCore true depth a
  let b' ← r.whnfCore true depth b
  match ← quickDefEqI mode r depth a' b' with
  | some v => pure v
  | none =>
  if ← propIrrelI r fe depth a' b' then pure true else
  match ← lazyDeltaReductionIFast mode r fe natOk depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairI mode r fe depth a₁ b₁ then pure true else
  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
    defeqStuckIFast mode r fe strOk depth a₁ b₁ else
  let a₂ ← r.whnfCore false depth a₁
  let b₂ ← r.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckIFast mode r fe strOk depth a₁ b₁
  else r.defeq depth a₂ b₂

private theorem defeqBodyNoEqIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    {a b : Expr md} (hne : ¬ (a == b) = true) :
    defeqBodyNoEqIFast mode r fe (natLitSupportedF fe) (strLitSupportedF fe) depth a b =
      defeqBodyI mode r fe depth a b := by
  rw [← defeqBodyIFast_eq]
  unfold defeqBodyIFast defeqBodyNoEqIFast
  rw [ite_eq_right hne]

/-- Out-of-line per-field `CState` store helpers: each emits a single direct
in-place `lean_ctor_set` (with RC=1 `FlatExprMap.insert` / `FlatDefeqMap.insert`)
with ZERO generic `___lam__0` setter closures and ZERO 16-field `CState`
duplication across `fastWhnfCore`/`fastWhnf`/`fastInfer`/`fastDefeq`/
`fastAnnotate`/`fastInferIO`. -/
@[noinline, specialize md] def storeDefeqC (a b : Expr md) (r : Bool) : (CheckCM md) Bool := do
  modify fun st =>
    let mp := st.defeqC
    let st := { st with defeqC := ∅ }
    { st with defeqC := mp.insert a b r }
  pure r

/-- Zero-`Prod`-allocation `defeq` memo wrapper using `getDefeqC` on cache hits
and skipping the redundant second `a == b` check on misses. -/
@[inline] def memoDefeqIFast (f : Nat → Expr md → Expr md → (CheckCM md) Bool) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  fun d a b =>
    if a == b then pure true
    else do
      match ← modifyGet fun st => (getDefeqC st.defeqC a b, st) with
      | 2 => pure true
      | 1 => pure false
      | _ =>
        let r ← f d a b
        storeDefeqC a b r

private theorem memoDefeqIFast_eq (f g : Nat → Expr md → Expr md → (CheckCM md) Bool)
    (d : Nat) (a b : Expr md) (hfg : ¬ (a == b) = true → f d a b = g d a b) :
    memoDefeqIFast f d a b = memoDefeqI g d a b := by
  unfold memoDefeqIFast memoDefeqI memoBI
  by_cases heq : (a == b) = true
  · simp only [heq, ↓reduceIte]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    funext st
    dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      modify, pure, StateT.pure, Except.bind, Except.pure, storeDefeqC]
    rw [← getDefeqC_eq st.defeqC a b]
    generalize getDefeqC st.defeqC a b = hit
    split <;> simp only [hfg heq]

@[noinline, specialize md] def storeWhnfCoreC (e r : Expr md) : (CheckCM md) (Expr md) := do
  modify fun st =>
    let mp := st.whnfCoreC
    let st := { st with whnfCoreC := ∅ }
    { st with whnfCoreC := mp.insert e r }
  pure r

@[noinline, specialize md] def storeWhnfC (e r : Expr md) : (CheckCM md) (Expr md) := do
  modify fun st =>
    let mp := st.whnfC
    let st := { st with whnfC := ∅ }
    { st with whnfC := mp.insert e r }
  pure r

@[noinline, specialize md] def storeInferC (e r : Expr md) : (CheckCM md) (Expr md) := do
  modify fun st =>
    let mp := st.inferC
    let st := { st with inferC := ∅ }
    { st with inferC := mp.insert e r }
  pure r

@[noinline, specialize md] def storeInferIOC (e r : Expr md) : (CheckCM md) (Expr md) := do
  modify fun st =>
    let mp := st.inferIOC
    let st := { st with inferIOC := ∅ }
    { st with inferIOC := mp.insert e r }
  pure r

@[noinline, specialize md] def storeAnnotC (e r : Expr md) : (CheckCM md) (Expr md) := do
  modify fun st =>
    let mp := st.annotC
    let st := { st with annotC := ∅ }
    { st with annotC := mp.insert e r }
  pure r

/-- Concrete per-field borrowed-probe memo wrapper for `st.whnfCoreC`: avoids
the generic `set'` closure (`___lam__0`) and tail-calls `storeWhnfCoreC` on miss. -/
@[inline] def memoWhnfCoreFullFast (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e => do
    match ← modifyGet fun st => (st.whnfCoreC[e]?, st) with
    | some r => pure r
    | none =>
      let r ← f d e
      storeWhnfCoreC e r

@[noinline, specialize md] def memoWhnfCoreFullCold (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  memoWhnfCoreFullFast f

private theorem memoWhnfCoreFullFast_eq (f : Nat → Expr md → (CheckCM md) (Expr md))
    (d : Nat) (e : Expr md) :
    memoWhnfCoreFullFast f d e =
      memoEI (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp }) f d e := by
  funext st; rfl

/-- Concrete per-field borrowed-probe memo wrapper for `st.whnfC`. -/
@[inline] def memoWhnfFast (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e => do
    match ← modifyGet fun st => (st.whnfC[e]?, st) with
    | some r => pure r
    | none =>
      let r ← f d e
      storeWhnfC e r

@[noinline, specialize md] def memoWhnfCold (fe : @& FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    if isWhnfStuck fe e then pure e
    else memoWhnfFast f d e

private theorem memoWhnfFast_eq (f : Nat → Expr md → (CheckCM md) (Expr md))
    (d : Nat) (e : Expr md) :
    memoWhnfFast f d e =
      memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) f d e := by
  funext st; rfl

/-- Out-of-line helper for stuck-but-memoized `whnfC` branches (`e ↦ e`),
keeping `fastWhnf` compact. -/
@[noinline, specialize md] def memoWhnfSelfFast (d : Nat) (e : Expr md) :
    (CheckCM md) (Expr md) :=
  memoWhnfFast (fun _ _ => pure e) d e

private theorem memoWhnfSelfFast_eq (d : Nat) (e : Expr md) :
    memoWhnfSelfFast d e =
      memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) (fun _ _ => pure e) d e :=
  memoWhnfFast_eq _ d e

/-- Concrete per-field borrowed-probe memo wrapper for `st.inferC`. -/
@[inline] def memoInferFast (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .sort u => pure (Expr.sort (.succ u))
    | .fvar idx ty => if idx < d then pure ty else throw (.invalid "free variable out of scope")
    | _ => do
      match ← modifyGet fun st => (st.inferC[e]?, st) with
      | some r => pure r
      | none =>
        let r ← f d e
        storeInferC e r

private theorem memoInferFast_eq (f : Nat → Expr md → (CheckCM md) (Expr md))
    (d : Nat) (e : Expr md) :
    memoInferFast f d e =
      memoInferI (·.inferC) (fun st mp => { st with inferC := mp }) f d e := by
  cases e <;> funext st <;> rfl

/-- Concrete per-field borrowed-probe memo wrapper for `st.inferIOC`. -/
@[inline] def memoInferIOFast (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .sort u => pure (Expr.sort (.succ u))
    | .fvar idx ty => if idx < d then pure ty else throw (.invalid "free variable out of scope")
    | _ => do
      match ← modifyGet fun st => (st.inferIOC[e]?, st) with
      | some r => pure r
      | none =>
        let r ← f d e
        storeInferIOC e r

private theorem memoInferIOFast_eq (f : Nat → Expr md → (CheckCM md) (Expr md))
    (d : Nat) (e : Expr md) :
    memoInferIOFast f d e =
      memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp }) f d e := by
  cases e <;> funext st <;> rfl

/-- Concrete per-field borrowed-probe memo wrapper for `st.annotC` with cached
literal-support flags. -/
@[inline] def memoAnnotFieldFast (natOk strOk : Bool)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .bvar _ | .sort _ | .const .. => pure e
    | .fvar idx _ => if idx < d then pure e else throw (.invalid "free variable out of scope")
    | .lit (.natVal _) =>
      if natOk then pure e
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) =>
      if strOk then pure e
      else throw (.notImplemented
        "string literals before the String support declarations")
    | _ => do
      match ← modifyGet fun st => (st.annotC[e]?, st) with
      | some r => pure r
      | none =>
        let r ← f d e
        storeAnnotC e r

private theorem memoAnnotFieldFast_eq (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoAnnotFieldFast (natLitSupportedF fe) (strLitSupportedF fe) f d e = memoAnnotI fe f d e := by
  unfold memoAnnotFieldFast memoAnnotI
  cases e with
  | lit l => cases l <;> rfl
  | bvar _ | sort _ | const _ _ | fvar _ _ => rfl
  | _ => funext st; rfl

/-- Borrowed-probe `memoEI` (retained for compatibility). -/
@[inline] def memoEIFast (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e => do
    match ← modifyGet fun st => ((get' st)[e]?, st) with
    | some r => pure r
    | none =>
      let r ← f d e
      modify fun st =>
        let mp := get' st
        let st := set' st ∅
        set' st (mp.insert e r)
      pure r

private theorem memoEIFast_eq (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoEIFast get' set' f d e = memoEI get' set' f d e := by
  funext st; rfl

/-- `memoInferI` using borrowed-probe `memoEIFast`. -/
@[inline] def memoInferIFast (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    match e with
    | .sort u => pure (Expr.sort (.succ u))
    | .fvar idx ty => if idx < d then pure ty else throw (.invalid "free variable out of scope")
    | _ => memoEIFast get' set' f d e

/-- `isWhnfStuck` using lockstep `sameLen` instead of two-pass `List.length`. -/
@[inline, specialize md] def isWhnfStuckFast (fe : @& FEnv md) (e : @& Expr md) : Bool :=
  match e with
  | .sort _ | .fvar .. | .forallE .. | .lam .. | .lit _ => true
  | .const c us =>
    match fe.find? c with
    | some (.defnInfo cv _ _) => !sameLen us cv.levelParams
    | _ => true
  | .app f _ =>
    match Expr.getAppFn f with
    | .sort _ | .fvar .. | .forallE .. | .lit _ => true
    | .const c us =>
      match fe.find? c with
      | some (.defnInfo ..) | some (.recInfo ..) => false
      | _ =>
        if !us.isEmpty then true
        else match c with
        | .role .natSucc => false
        | _ => (NatBinOp.ofKey? c).isNone
    | _ => false
  | _ => false

private theorem isWhnfStuckFast_eq (fe : FEnv md) (e : Expr md) :
    isWhnfStuckFast fe e = isWhnfStuck fe e := by
  cases e with
  | const c us =>
    simp only [isWhnfStuckFast, isWhnfStuck]
    cases fe.find? c with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo cv _ _ => simp only [sameLen_eq, bne]
      | _ => rfl
  | _ => simp only [isWhnfStuckFast, isWhnfStuck]

/-- `memoWhnfI` using lockstep `isWhnfStuckFast` and concrete `memoWhnfFast`. -/
@[inline] def memoWhnfIFast (fe : @& FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    if isWhnfStuckFast fe e then pure e
    else memoWhnfFast f d e

private theorem memoWhnfIFast_eq (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoWhnfIFast fe f d e = memoWhnfI fe f d e := by
  unfold memoWhnfIFast memoWhnfI
  rw [isWhnfStuckFast_eq]
  split
  · rfl
  · exact memoWhnfFast_eq f d e

/-- `memoAnnotI` using cached literal-support flags and concrete `memoAnnotFieldFast`. -/
@[inline] def memoAnnotIFast (natOk strOk : Bool)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) :
    Nat → Expr md → (CheckCM md) (Expr md) :=
  memoAnnotFieldFast natOk strOk f

private theorem memoAnnotIFast_eq (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoAnnotIFast (natLitSupportedF fe) (strLitSupportedF fe) f d e = memoAnnotI fe f d e :=
  memoAnnotFieldFast_eq fe f d e

/-- Compute `strLitSupportedF fe` reusing an already-computed `natOk = natLitSupportedF fe`. -/
@[inline, specialize md] def strLitSupportedAfterNat (fe : @& FEnv md) (natOk : Bool) : Bool :=
  natOk &&
    stringTyOk (fe.find? stringName) &&
    stringOfListTyOk (fe.find? stringOfListName) &&
    listTyOk (fe.find? listName) &&
    listNilTyOk (fe.find? listNilName) &&
    listConsTyOk (fe.find? listConsName) &&
    charTyOk (fe.find? charName) &&
    charOfNatTyOk (fe.find? charOfNatName)

/-- Inline slow-path helper for 1-arg β-reduction when `!mode.betaSkip mb.pw`. -/
@[inline] def beta1Slow (r : CoreFnsI md) (fe : @& FEnv md)
    (c : Bool) (d : Nat) (ty body a e : Expr md) : (CheckCM md) (Expr md) := do
  let ta ← r.inferIO d a
  if ← r.defeq d ta ty then
    let e' := Expr.instantiate1C body a 0
    match e' with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => pure e'
    | _ => whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1) e'
  else pure e

/-! ## Single-allocation result types & `FastFns` execution tower

Replaces `CheckCM md := StateT (CState md) (CheckM md)` (2 heap allocations per
return: `Prod.mk` + `Except.ok`; 3 heap allocations for `LoopStep`/`Option`/
`DeltaStep`/`LazyRes`) with flat single-constructor result types across the
internal `fast*R` execution tower behind `coreKnotI_eq_fast`. -/

/-- Single-allocation `CheckCM (Expr md)` result (1 heap object vs 2). -/
inductive ERes (md : Mode) where
  | ok (v : Expr md) (st : CState md)
  | err (e : CheckError md)

/-- Single-allocation `CheckCM Bool` result with unboxed `Bool` scalar (1 heap object vs 2). -/
inductive BRes (md : Mode) where
  | ok (v : Bool) (st : CState md)
  | err (e : CheckError md)

/-- Single-allocation `CheckCM (LoopStep (Expr md))` result (1 heap object vs 3). -/
inductive StepRes (md : Mode) where
  | done (v : Expr md) (st : CState md)
  | next (v : Expr md) (st : CState md)
  | err (e : CheckError md)

/-- Single-allocation `CheckCM (Option (Expr md))` result (1 heap object vs 3). -/
inductive OptERes (md : Mode) where
  | none (st : CState md)
  | some (v : Expr md) (st : CState md)
  | err (e : CheckError md)

/-- Single-allocation `CheckCM (Option Bool)` result with unboxed `Bool` (1 heap object vs 3). -/
inductive OptBRes (md : Mode) where
  | none (st : CState md)
  | some (v : Bool) (st : CState md)
  | err (e : CheckError md)

/-- Single-allocation `CheckCM (DeltaStep md)` result (1 heap object vs 3). -/
inductive DeltaStepR (md : Mode) where
  | cont (a b : Expr md) (st : CState md)
  | eq (st : CState md)
  | diff (st : CState md)
  | unknown (st : CState md)
  | err (e : CheckError md)

/-- Single-allocation `CheckCM (LazyRes md)` result (1 heap object vs 3). -/
inductive LazyResR (md : Mode) where
  | verdict (v : Bool) (st : CState md)
  | unknown (a b : Expr md) (st : CState md)
  | err (e : CheckError md)

@[inline] def ERes.toExcept : ERes md → Except (CheckError md) (Expr md × CState md)
  | .ok v st => .ok (v, st)
  | .err e => .error e

@[inline] def ERes.ofExcept : Except (CheckError md) (Expr md × CState md) → ERes md
  | .ok (v, st) => .ok v st
  | .error e => .err e

private theorem ERes.toExcept_ofExcept (x : Except (CheckError md) (Expr md × CState md)) :
    (ERes.ofExcept x).toExcept = x := by
  cases x with | ok p => cases p; rfl | error _ => rfl

@[inline] def BRes.toExcept : BRes md → Except (CheckError md) (Bool × CState md)
  | .ok v st => .ok (v, st)
  | .err e => .error e

@[inline] def BRes.ofExcept : Except (CheckError md) (Bool × CState md) → BRes md
  | .ok (v, st) => .ok v st
  | .error e => .err e

private theorem BRes.toExcept_ofExcept (x : Except (CheckError md) (Bool × CState md)) :
    (BRes.ofExcept x).toExcept = x := by
  cases x with | ok p => cases p; rfl | error _ => rfl

@[inline] def StepRes.toExcept :
    StepRes md → Except (CheckError md) (LoopStep (Expr md) × CState md)
  | .done v st => .ok (.done v, st)
  | .next v st => .ok (.next v, st)
  | .err e => .error e

@[inline] def StepRes.run (k : Expr md → CState md → ERes md) : StepRes md → ERes md
  | .done v st => .ok v st
  | .next v st => k v st
  | .err e => .err e

private theorem StepRes.run_toExcept (k : Expr md → CState md → ERes md)
    (k' : Expr md → (CheckCM md) (Expr md))
    (hk : ∀ e st, (k e st).toExcept = k' e st)
    (s : StepRes md) :
    (s.run k).toExcept =
      (Except.bind s.toExcept fun p => LoopStep.run k' p.1 p.2) := by
  cases s with
  | done v st => rfl
  | next v st => exact hk v st
  | err e => rfl

@[inline] def OptERes.toExcept :
    OptERes md → Except (CheckError md) (Option (Expr md) × CState md)
  | .none st => .ok (Option.none, st)
  | .some v st => .ok (Option.some v, st)
  | .err e => .error e

@[inline] def OptBRes.toExcept :
    OptBRes md → Except (CheckError md) (Option Bool × CState md)
  | .none st => .ok (Option.none, st)
  | .some v st => .ok (Option.some v, st)
  | .err e => .error e

@[inline] def OptBRes.ofExcept : Except (CheckError md) (Option Bool × CState md) → OptBRes md
  | .ok (Option.none, st) => .none st
  | .ok (Option.some v, st) => .some v st
  | .error e => .err e

private theorem OptBRes.toExcept_ofExcept (x : Except (CheckError md) (Option Bool × CState md)) :
    (OptBRes.ofExcept x).toExcept = x := by
  cases x with
  | ok p =>
    rcases p with ⟨o, st⟩
    cases o <;> rfl
  | error _ => rfl

@[inline] def DeltaStepR.toExcept :
    DeltaStepR md → Except (CheckError md) (DeltaStep md × CState md)
  | .cont a b st => .ok (.cont a b, st)
  | .eq st => .ok (.eq, st)
  | .diff st => .ok (.diff, st)
  | .unknown st => .ok (.unknown, st)
  | .err e => .error e

@[inline] def LazyResR.toExcept :
    LazyResR md → Except (CheckError md) (LazyRes md × CState md)
  | .verdict v st => .ok (.verdict v, st)
  | .unknown a b st => .ok (.unknown a b, st)
  | .err e => .error e

/-- Internal single-allocation twin of `CoreFnsI`. Declared as a `class` so
`@[specialize r]` specializes hot bodies directly to `fastWhnfCoreR`..`fastInferIOR`. -/
class FastFns (md : Mode) where
  whnfCore : Bool → Nat → Expr md → CState md → ERes md
  whnf : Nat → Expr md → CState md → ERes md
  infer : Nat → Expr md → CState md → ERes md
  defeq : Nat → Expr md → Expr md → CState md → BRes md
  annotate : Nat → Expr md → CState md → ERes md
  inferIO : Nat → Expr md → CState md → ERes md

set_option warn.classDefReducibility false in
/-- Out-of-line bridge to `CoreFnsI` used ONLY on cold fallback paths
(`iotaRecStepArrI`, `iotaRecI`, `projCertI`, `stuckIrrelI`, `etaCertI`,
`annotateBodyIFast`) so LCNF does not specialize cold paths through wrapper closures. -/
@[noinline] def FastFns.toCoreFnsI (r : FastFns md) : CoreFnsI md :=
  { whnfCore := fun c d e st => (r.whnfCore c d e st).toExcept
    whnf := fun d e st => (r.whnf d e st).toExcept
    infer := fun d e st => (r.infer d e st).toExcept
    defeq := fun d a b st => (r.defeq d a b st).toExcept
    annotate := fun d e st => (r.annotate d e st).toExcept
    inferIO := fun d e st => (r.inferIO d e st).toExcept }

private theorem toCoreFnsI_whnfCore (r : FastFns md) (c : Bool) (d : Nat) (e : Expr md) (st : CState md) :
    r.toCoreFnsI.whnfCore c d e st = (r.whnfCore c d e st).toExcept := rfl

private theorem toCoreFnsI_whnf (r : FastFns md) (d : Nat) (e : Expr md) (st : CState md) :
    r.toCoreFnsI.whnf d e st = (r.whnf d e st).toExcept := rfl

private theorem toCoreFnsI_infer (r : FastFns md) (d : Nat) (e : Expr md) (st : CState md) :
    r.toCoreFnsI.infer d e st = (r.infer d e st).toExcept := rfl

private theorem toCoreFnsI_defeq (r : FastFns md) (d : Nat) (a b : Expr md) (st : CState md) :
    r.toCoreFnsI.defeq d a b st = (r.defeq d a b st).toExcept := rfl

private theorem toCoreFnsI_inferIO (r : FastFns md) (d : Nat) (e : Expr md) (st : CState md) :
    r.toCoreFnsI.inferIO d e st = (r.inferIO d e st).toExcept := rfl

/-- Display-only binder-chain context on `ERes`: no-op in `.anon`, attaches
`err.underChain d e` on `.err` in `.meta`/`.source`. -/
@[inline] def withChainERes (d : Nat) (e : Expr md) (x : ERes md) : ERes md :=
  match md with
  | .anon => x
  | .meta | .source =>
    match x with
    | .err err => .err (err.underChain d e)
    | r => r

private theorem withChainERes_toExcept (d : Nat) (e : Expr md) (x : ERes md) :
    (withChainERes d e x).toExcept = x.toExcept := by
  cases md <;> cases x <;>
    simp only [withChainERes, ERes.toExcept, CheckError.underChain, CheckError.mapDisplay_eq]

/-- Single-allocation twin of `constTyAtWithM`. -/
@[specialize md] def constTyAtWithMR (n : Key md) (cv : ConstantVal md) (us : List Level)
    (st : CState md) : ERes md :=
  if isIdLevelSubstS cv.levelParams us || !cv.type.hasLP then .ok cv.type st
  else
    match getPairExprC st.constTyAt n us with
    | some i => .ok i st
    | none =>
      let i := Expr.instLevelParams cv.levelParams us cv.type
      let mp := st.constTyAt
      let st := { st with constTyAt := ∅ }
      .ok i { st with constTyAt := mp.insert (n, us) i }

private theorem constTyAtWithMR_toExcept (n : Key md) (cv : ConstantVal md) (us : List Level)
    (st : CState md) :
    (constTyAtWithMR n cv us st).toExcept = constTyAtWithM n cv us st := by
  unfold constTyAtWithMR constTyAtWithM
  split
  · rfl
  · dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure, instLevelParamsM]
    cases getPairExprC st.constTyAt n us <;> rfl

/-- Single-allocation twin of `constValAtWithM`. -/
@[specialize md] def constValAtWithMR (n : Key md) (cv : ConstantVal md) (v : Expr md)
    (us : List Level) (st : CState md) : ERes md :=
  if isIdLevelSubstS cv.levelParams us || !v.hasLP then .ok v st
  else
    match getPairExprC st.constValAt n us with
    | some i => .ok i st
    | none =>
      let i := Expr.instLevelParams cv.levelParams us v
      let mp := st.constValAt
      let st := { st with constValAt := ∅ }
      .ok i { st with constValAt := mp.insert (n, us) i }

private theorem constValAtWithMR_toExcept (n : Key md) (cv : ConstantVal md) (v : Expr md)
    (us : List Level) (st : CState md) :
    (constValAtWithMR n cv v us st).toExcept = constValAtWithM n cv v us st := by
  unfold constValAtWithMR constValAtWithM
  split
  · rfl
  · dsimp only [bind, StateT.bind, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, modify, pure, StateT.pure, Except.bind, Except.pure, instLevelParamsM]
    cases getPairExprC st.constValAt n us <;> rfl

/-- Single-allocation twin of `unfoldWithInfoI`. -/
@[inline, specialize md] def unfoldWithInfoIR (n : Key md) (us : List Level)
    (cv : ConstantVal md) (v : Expr md) (e : Expr md) (st : CState md) : ERes md :=
  match constValAtWithMR n cv v us st with
  | .ok v' st₁ => .ok (Expr.reApplySpine v' e) st₁
  | .err err => .err err

private theorem unfoldWithInfoIR_toExcept (n : Key md) (us : List Level)
    (cv : ConstantVal md) (v : Expr md) (e : Expr md) (st : CState md) :
    (unfoldWithInfoIR n us cv v e st).toExcept = unfoldWithInfoI n us cv v e st := by
  unfold unfoldWithInfoIR unfoldWithInfoI
  dsimp only [bind, StateT.bind, pure, StateT.pure]
  rw [← constValAtWithMR_toExcept]
  cases constValAtWithMR n cv v us st <;> rfl

/-- Fast-path single-allocation twin of `isEquivLM`. -/
@[inline, specialize md] def isEquivLMR (l r : Level) (st : CState md) : OptBRes md :=
  if l == r then .some true st
  else OptBRes.ofExcept (isEquivLM l r st)

private theorem isEquivLMR_toExcept (l r : Level) (st : CState md) :
    (isEquivLMR l r st).toExcept = isEquivLM l r st := by
  unfold isEquivLMR
  by_cases h : (l == r) = true
  · rw [ite_eq_left h]; unfold isEquivLM; rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, OptBRes.toExcept_ofExcept]

/-- Fast-path single-allocation twin of `isEquivListLM` (zero allocation on
empty or element-wise identical level lists). -/
@[specialize md] def isEquivListLMR : List Level → List Level → CState md → OptBRes md
  | [], [], st => .some true st
  | l :: ls, r :: rs, st =>
    if l == r then isEquivListLMR ls rs st
    else
      match OptBRes.ofExcept (isEquivLM l r st) with
      | .err e => .err e
      | .none st₁ => .none st₁
      | .some false st₁ => .some false st₁
      | .some true st₁ => isEquivListLMR ls rs st₁
  | _, _, st => .some false st

private theorem isEquivListLMR_toExcept :
    ∀ (ls rs : List Level) (st : CState md),
      (isEquivListLMR ls rs st).toExcept = isEquivListLM ls rs st
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | l :: ls, r :: rs, st => by
    unfold isEquivListLMR isEquivListLM
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    by_cases h : (l == r) = true
    · rw [ite_eq_left h]
      have hl : isEquivLM l r st = .ok (some true, st) := by
        unfold isEquivLM; rw [ite_eq_left h]; rfl
      rw [hl]
      exact isEquivListLMR_toExcept ls rs st
    · rw [ite_eq_right h, ← OptBRes.toExcept_ofExcept (isEquivLM l r st)]
      cases OptBRes.ofExcept (isEquivLM l r st) with
      | err _ | none _ => rfl
      | some b st₁ =>
        cases b with
        | false => rfl
        | true => exact isEquivListLMR_toExcept ls rs st₁

@[inline] def liftFueledBRes (what : String) : OptBRes md → BRes md
  | .some b st => .ok b st
  | .none _ => .err (.internal msg!"fuel exhausted: {what}")
  | .err e => .err e

private theorem liftFueledBRes_toExcept (what : String) (x : OptBRes md) :
    (liftFueledBRes what x).toExcept =
      (Except.bind x.toExcept fun p => liftFueled (m := CheckCM md) what p.1 p.2) := by
  cases x <;> rfl

/-- Single-allocation twin of `defEqAppArgsI`. -/
@[specialize md r] def defEqAppArgsIR (r : FastFns md) (depth : Nat) :
    Expr md → Expr md → CState md → BRes md
  | .app f₁ x₁, .app f₂ x₂, st =>
    match defEqAppArgsIR r depth f₁ f₂ st with
    | .ok true st₁ => r.defeq depth x₁ x₂ st₁
    | res => res
  | _, _, st => .ok true st

private theorem defEqAppArgsIR_toExcept (r : FastFns md) (depth : Nat) :
    ∀ (a b : Expr md) (st : CState md),
      (defEqAppArgsIR r depth a b st).toExcept = defEqAppArgsI r.toCoreFnsI depth a b st
  | .app f₁ x₁, .app f₂ x₂, st => by
    unfold defEqAppArgsIR defEqAppArgsI
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    rw [← defEqAppArgsIR_toExcept r depth f₁ f₂ st]
    cases defEqAppArgsIR r depth f₁ f₂ st with
    | err _ => rfl
    | ok b st₁ => cases b <;> rfl
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _
  | .lam _ _ _, _, _ | .forallE _ _ _, _, _ | .letE _ _ _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => rfl
  | .app _ _, .bvar _, _ | .app _ _, .fvar _ _, _ | .app _ _, .sort _, _ | .app _ _, .const _ _, _
  | .app _ _, .lam _ _ _, _ | .app _ _, .forallE _ _ _, _ | .app _ _, .letE _ _ _ _, _
  | .app _ _, .lit _, _ | .app _ _, .proj _ _ _, _ => rfl

/-! ### Stage A: Single-allocation `whnfCore` loop -/

@[noinline, specialize md] def projCertColdR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (bg : Bool) (k : Key md) (us : List Level) (args : List (Expr md))
    (st : CState md) : Except (CheckError md) (Bool × CState md) :=
  projCertI r.toCoreFnsI fe depth bg k us args st

/-- Zero-allocation right-to-left argument extraction from an `.app` spine:
`appArgFromRight k e` peels `k` outer `.app` nodes and returns the argument at
that position, avoiding `Expr.getAppArgsC` list allocation in trusted `.proj`
reduction. -/
def appArgFromRight : Nat → Expr md → Expr md
  | 0, .app _ a => a
  | k + 1, .app f _ => appArgFromRight k f
  | _, _ => Expr.mkBvar 0

private theorem getAppArgsAccC_append (e : Expr md) :
    ∀ acc : List (Expr md), Expr.getAppArgsAccC e acc = Expr.getAppArgsC e ++ acc := by
  induction e with
  | app f a ihf _ =>
    intro acc
    simp only [Expr.getAppArgsC, Expr.getAppArgsAccC]
    rw [ihf (a :: acc), ihf [a], List.append_assoc, List.singleton_append]
  | _ => intro acc; simp [Expr.getAppArgsC, Expr.getAppArgsAccC]

private theorem getAppArgsC_eq_getAppArgs (e : Expr md) :
    Expr.getAppArgsC e = Expr.getAppArgs e := by
  induction e with
  | app f a ihf _ =>
    rw [Expr.getAppArgsC, Expr.getAppArgsAccC, getAppArgsAccC_append, ihf]
    rfl
  | _ => rfl

private theorem getAppArgsArr_eq_toArray_getAppArgsC (e : Expr md) :
    Expr.getAppArgsArr e = (Expr.getAppArgsC e).toArray := by
  apply Array.ext'
  rw [getAppArgsArr_toList', getAppArgsC_eq_getAppArgs]

private theorem getAppArgsAccC_getD_eq_appArgFromRight (e : Expr md) :
    ∀ (k : Nat) (acc : List (Expr md)),
      k < Expr.appSpineLen e 0 →
      (Expr.getAppArgsAccC e acc).getD (Expr.appSpineLen e 0 - 1 - k) (Expr.mkBvar (md := md) 0) =
        appArgFromRight k e := by
  induction e with
  | app f a ihf _ =>
    intro k acc hk
    have hlen : Expr.appSpineLen (.app f a) 0 = Expr.appSpineLen f 0 + 1 := by
      simp only [Expr.appSpineLen]
      rw [appSpineLen_add' f 1]
    rw [hlen] at hk ⊢
    cases k with
    | zero =>
      simp only [Expr.getAppArgsAccC, appArgFromRight, Nat.add_sub_cancel, Nat.sub_zero]
      rw [getAppArgsAccC_append f (a :: acc)]
      have hfl : (Expr.getAppArgsC f).length = Expr.appSpineLen f 0 := by
        rw [Expr.getAppArgsC, ← appSpineLen_eq_getAppArgsAccC_len f [], List.length_nil]
      rw [← hfl, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]
      rfl
    | succ k' =>
      have hk' : k' < Expr.appSpineLen f 0 := by omega
      have hidx : Expr.appSpineLen f 0 + 1 - 1 - (k' + 1) = Expr.appSpineLen f 0 - 1 - k' := by omega
      rw [hidx]
      simpa only [Expr.getAppArgsAccC, appArgFromRight] using ihf k' (a :: acc) hk'
  | _ =>
    intro k acc hk
    simp only [Expr.appSpineLen] at hk
    omega

@[specialize mode md r] def reduceProjCoreBodyIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) (e' : Expr md) (st : CState md) : OptERes md :=
  match Expr.getAppFn e' with
  | .const k us =>
    fe.withFind? (projTableName sn) (fun _ => .none st) fun ci =>
      match ci with
      | .projInfo tbl =>
        if decide (i < tbl.numFields) && k == tbl.ctor &&
            Expr.appSpineLen e' 0 == tbl.numParams + tbl.numFields &&
            sameLen us tbl.levelParams &&
            (!(Level.isEquiv tbl.structSort .zero == some true) ||
              (Level.isEquiv (Level.subst tbl.levelParams us (tbl.guards.getD i .zero)) .zero
                == some true)) then
          if mode.verifiedChecks then
            let args := Expr.getAppArgsC e'
            let arg := args.getD (tbl.numParams + i) (Expr.mkBvar (md := md) 0)
            match projCertColdR r fe depth mode.betaGate k us args st with
            | .error err => .err err
            | .ok (true, st₁) => .some arg st₁
            | .ok (false, st₁) => .none st₁
          else
            .some (appArgFromRight (tbl.numFields - 1 - i) e') st
        else .none st
      | _ => .none st
  | _ => .none st

/-- Single-allocation twin of `reduceProjCoreI`. -/
@[specialize mode md r] def reduceProjCoreIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) (c : Expr md) (st : CState md) : OptERes md :=
  match c with
  | .lit (.strVal s) =>
    if strLitSupportedF fe then
      match r.whnf depth (strLitToConstructor s) st with
      | .err err => .err err
      | .ok e' st₁ => reduceProjCoreBodyIR mode r fe depth sn i e' st₁
    else reduceProjCoreBodyIR mode r fe depth sn i c st
  | _ => reduceProjCoreBodyIR mode r fe depth sn i c st

private theorem reduceProjCoreBodyIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) (e' : Expr md) (st : CState md) :
    (reduceProjCoreBodyIR mode r fe depth sn i e' st).toExcept =
      (match fe.findProj? sn i with
      | some entry =>
        match Expr.getAppFn e' with
        | .const k us =>
          let args := Expr.getAppArgsC e'
          if (k == entry.ctor) ∧ i < entry.numFields ∧
              args.length = entry.numParams + entry.numFields ∧
              us.length = entry.levelParams.length ∧
              entry.fireOk us = true then
            let arg := args.getD (entry.numParams + i) (Expr.mkBvar (md := md) 0)
            (projCertAtI r.toCoreFnsI fe depth mode.verifiedChecks mode.betaGate k us args >>=
              fun ok => if ok then pure (some arg) else pure none) st
          else .ok (none, st)
        | _ => .ok (none, st)
      | none => .ok (none, st)) := by
  unfold reduceProjCoreBodyIR
  cases hgf : Expr.getAppFn e' with
  | const k us =>
    dsimp only
    rw [FEnv.withFind?_eq]
    unfold FEnv.findProj?
    cases fe.find? (projTableName sn) with
    | none => rfl
    | some ci =>
      cases ci with
      | projInfo tbl =>
        dsimp only
        by_cases hi : i < tbl.numFields
        · rw [ite_eq_left hi]
          dsimp only
          have hlenEq : (Expr.getAppArgsC e').length = Expr.appSpineLen e' 0 := by
            rw [Expr.getAppArgsC, ← appSpineLen_eq_getAppArgsAccC_len e' [], List.length_nil]
          have hcond :
              (decide (i < tbl.numFields) && k == tbl.ctor &&
                Expr.appSpineLen e' 0 == tbl.numParams + tbl.numFields &&
                sameLen us tbl.levelParams &&
                (!(Level.isEquiv tbl.structSort .zero == some true) ||
                  (Level.isEquiv (Level.subst tbl.levelParams us (tbl.guards.getD i .zero)) .zero
                    == some true))) = true ↔
              ((k == (tbl.entry i).ctor) = true ∧ i < (tbl.entry i).numFields ∧
                (Expr.getAppArgsC e').length = (tbl.entry i).numParams + (tbl.entry i).numFields ∧
                us.length = (tbl.entry i).levelParams.length ∧
                (tbl.entry i).fireOk us = true) := by
            simp only [ProjTable.entry, ProjEntry.fireOk, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq, sameLen_eq, hlenEq]
            exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h2, h1, h3, h4, h5⟩,
              fun ⟨h2, h1, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
          by_cases hc :
              ((k == (tbl.entry i).ctor) = true ∧ i < (tbl.entry i).numFields ∧
                (Expr.getAppArgsC e').length = (tbl.entry i).numParams + (tbl.entry i).numFields ∧
                us.length = (tbl.entry i).levelParams.length ∧
                (tbl.entry i).fireOk us = true)
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
            unfold projCertAtI
            dsimp only [ProjTable.entry]
            cases hv : mode.verifiedChecks with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, OptERes.toExcept, bind, StateT.bind,
                pure, StateT.pure, Except.bind, Except.pure]
              have hsp : Expr.appSpineLen e' 0 = tbl.numParams + tbl.numFields := by
                rw [← hlenEq]; exact hc.2.2.1
              have harg :
                  (Expr.getAppArgsC e').getD (tbl.numParams + i) (Expr.mkBvar (md := md) 0) =
                    appArgFromRight (tbl.numFields - 1 - i) e' := by
                have hk : tbl.numFields - 1 - i < Expr.appSpineLen e' 0 := by omega
                have hidx : Expr.appSpineLen e' 0 - 1 - (tbl.numFields - 1 - i) = tbl.numParams + i := by
                  omega
                rw [Expr.getAppArgsC, ← hidx]
                exact getAppArgsAccC_getD_eq_appArgFromRight e' (tbl.numFields - 1 - i) [] hk
              rw [harg]
            | true =>
              simp only [↓reduceIte]
              dsimp only [projCertColdR, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
              cases projCertI r.toCoreFnsI fe depth mode.betaGate k us (Expr.getAppArgsC e') st with
              | error _ => rfl
              | ok p =>
                rcases p with ⟨ok, st₁⟩
                cases ok <;> rfl
          · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]
            rfl
        · rw [ite_eq_right hi]
          have hdec : decide (i < tbl.numFields) = false := decide_eq_false hi
          simp only [hdec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      | _ => rfl
  | _ => cases fe.findProj? sn i <;> rfl

private theorem reduceProjCoreIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) (c : Expr md) (st : CState md) :
    (reduceProjCoreIR mode r fe depth sn i c st).toExcept =
      reduceProjCoreI mode r.toCoreFnsI fe depth sn i c st := by
  have hbody : ∀ (e' : Expr md) (st' : CState md),
      (reduceProjCoreBodyIR mode r fe depth sn i e' st').toExcept =
        (do
          let snn ← pure sn
          match fe.findProj? snn i with
          | some entry =>
            match Expr.getAppFn e' with
            | .const k us => do
              let args ← pure (Expr.getAppArgsC e')
              if (← pure (k == entry.ctor)) ∧ i < entry.numFields ∧
                  args.length = entry.numParams + entry.numFields ∧
                  us.length = entry.levelParams.length ∧
                  entry.fireOk us = true then do
                let bvar0 ← pure (Expr.mkBvar (md := md) 0)
                let arg := args.getD (entry.numParams + i) bvar0
                if ← projCertAtI r.toCoreFnsI fe depth mode.verifiedChecks mode.betaGate k us args then
                  pure (some arg)
                else pure none
              else pure none
            | _ => pure none
          | none => pure none) st' := by
    intro e' st'
    rw [reduceProjCoreBodyIR_toExcept]
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    cases fe.findProj? sn i with
    | none => rfl
    | some entry =>
      cases Expr.getAppFn e' with
      | const k us =>
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        by_cases hc :
            ((k == entry.ctor) = true ∧ i < entry.numFields ∧
              e'.getAppArgsC.length = entry.numParams + entry.numFields ∧
              us.length = entry.levelParams.length ∧ entry.fireOk us = true)
        · rw [ite_eq_left hc, ite_eq_left hc]
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        · rw [ite_eq_right hc, ite_eq_right hc]; rfl
      | _ => rfl
  unfold reduceProjCoreIR reduceProjCoreI projLitToCtorI
  cases c with
  | lit l =>
    cases l with
    | natVal _ =>
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      exact hbody _ st
    | strVal s =>
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      by_cases hs : strLitSupportedF fe = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_whnf]
        cases r.whnf depth (strLitToConstructor s) st with
        | err _ => rfl
        | ok e' st₁ =>
          dsimp only [ERes.toExcept, Except.bind]
          exact hbody e' st₁
      · rw [ite_eq_right hs, ite_eq_right hs]
        exact hbody _ st
  | _ =>
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    exact hbody _ st

@[noinline, specialize mode md] def iotaRecArrColdR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (c : Key md) (us : List Level) (cv : ConstantVal md) (mI rP : Nat)
    (rules : List (RecRule md)) (fa : Expr md) (st : CState md) :
    Except (CheckError md) (Option (Expr md) × CState md) :=
  let args := Expr.getAppArgsArr fa
  if hmI : mI < args.size then
    iotaRecArrI mode r.toCoreFnsI fe depth c us cv mI rP rules args hmI st
  else .ok (none, st)

/-- Zero-`Option` CPS twin of `headIsRec` (standalone `@[noinline]` to avoid L1i duplication). -/
@[noinline, specialize md] def headIsRecR (fe : @& FEnv md) (e : @& Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const c _ =>
    fe.withFind? c (fun _ => false) fun ci =>
      match ci with
      | .recInfo .. => true
      | _ => false
  | _ => false

private theorem headIsRecR_eq (fe : FEnv md) (e : Expr md) :
    headIsRecR fe e = headIsRec fe e := by
  unfold headIsRecR headIsRec
  cases Expr.getAppFn e with
  | const c _ =>
    dsimp only
    rw [FEnv.withFind?_eq]
    cases fe.find? c with
    | none => rfl
    | some ci => cases ci <;> rfl
  | _ => rfl

@[noinline, specialize mode md] def iotaRecStepArrColdR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (c : Key md) (us : List Level) (cv : ConstantVal md) (mI rP : Nat)
    (rules : List (RecRule md)) (e : Expr md) (args : @& Array (Expr md))
    (hmI : mI < args.size) (st : CState md) :
    Except (CheckError md) (IotaRes md × CState md) :=
  iotaRecStepArrI mode r.toCoreFnsI fe depth c us cv mI rP rules e args hmI st

mutual

/-- Single-allocation twin of `whnfAppR` (`StepRes`: 1 alloc vs 3). -/
@[specialize mode md r] def whnfAppRR (r : FastFns md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (v : Expr md) (args : @& Array (Expr md)) (i : Nat)
    (st : CState md) : StepRes md :=
  if hi : i < args.size then
    let a := args[i]
    match v with
    | .lam ty body mb =>
      if mode.betaSkip mb.pw then
        betaPeelRR r fe cheap depth n body i args (i + 1) st
      else
        match r.inferIO depth a st with
        | .err err => .err err
        | .ok ta st₁ =>
          match r.defeq depth ta ty st₁ with
          | .err err => .err err
          | .ok true st₂ => betaPeelRR r fe cheap depth n body i args (i + 1) st₂
          | .ok false st₂ => .done (Expr.mkAppRange (Expr.app v a) args (i + 1) args.size) st₂
    | _ =>
      match Expr.getAppFn v with
      | .const c us =>
        fe.withFind? c
          (fun _ => .done (Expr.mkAppRange v args i args.size) st)
          (fun ci =>
            match ci with
            | .recInfo cv mI rP rules =>
              let fa := Expr.app v a
              if iotaNumArgs fa 0 == mI + 1 && sameLen us cv.levelParams then
                match iotaRecArrColdR mode r fe depth c us cv mI rP rules fa st with
                | .error err => .err err
                | .ok (some e'', st₁) =>
                  if i + 1 == args.size then .next e'' st₁
                  else
                    match whnfCoreLoopRR r fe cheap depth n e'' st₁ with
                    | .err err => .err err
                    | .ok v' st₂ => whnfAppRR r fe cheap depth n v' args (i + 1) st₂
                | .ok (none, st₁) => whnfAppRR r fe cheap depth n fa args (i + 1) st₁
              else whnfAppRR r fe cheap depth n fa args (i + 1) st
            | _ => .done (Expr.mkAppRange v args i args.size) st)
      | _ =>
        .done (Expr.mkAppRange v args i args.size) st
  else .done v st
termination_by (n, 1, args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- Single-allocation twin of `betaPeelR` (`StepRes`: 1 alloc vs 3). -/
@[specialize mode md r] def betaPeelRR (r : FastFns md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (t : Expr md) (s : Nat) (args : @& Array (Expr md)) (i : Nat)
    (st : CState md) : StepRes md :=
  if hi : i < args.size then
    let a := args[i]
    match t with
    | .lam ty body mb =>
      if mode.betaSkip mb.pw then
        betaPeelRR r fe cheap depth n body s args (i + 1) st
      else
        let ty' := Expr.instantiateRevRange ty args s i
        match r.inferIO depth a st with
        | .err err => .err err
        | .ok ta st₁ =>
          match r.defeq depth ta ty' st₁ with
          | .err err => .err err
          | .ok true st₂ => betaPeelRR r fe cheap depth n body s args (i + 1) st₂
          | .ok false st₂ =>
            let f' := Expr.instantiateRevRange t args s i
            .done (Expr.mkAppRange (Expr.app f' a) args (i + 1) args.size) st₂
    | _ =>
      let e' := Expr.instantiateRevRange t args s i
      match whnfCoreLoopRR r fe cheap depth n e' st with
      | .err err => .err err
      | .ok v st₁ => whnfAppRR r fe cheap depth n v args i st₁
  else
    let e' := Expr.instantiateRevRange t args s i
    .next e' st
termination_by (n, 1, args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- Single-allocation ι-step helper shared by `whnfStuckRR` and `fastWhnfCoreR`. -/
@[specialize mode md r] def whnfStuckRecRR (r : FastFns md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (c : Key md) (us : List Level) (cv : ConstantVal md)
    (mI rP : Nat) (rules : List (RecRule md)) (e : Expr md) (st : CState md) : StepRes md :=
  if sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0 then
    let args := Expr.getAppArgsArr e
    if hmI : mI < args.size then
      match iotaRecStepArrColdR mode r fe depth c us cv mI rP rules e args hmI st with
      | .error err => .err err
      | .ok (.reduced e'', st₁) | .ok (.raw e'', st₁) =>
        if mI + 1 == args.size then .next e'' st₁
        else
          match whnfCoreLoopRR r fe cheap depth n e'' st₁ with
          | .err err => .err err
          | .ok v' st₂ => whnfAppRR r fe cheap depth n v' args (mI + 1) st₂
      | .ok (.app rhs vals, st₁) =>
        if mI + 1 == args.size then whnfAppRR r fe cheap depth n rhs vals 0 st₁
        else
          match (whnfAppRR r fe cheap depth n rhs vals 0 st₁).run
              (whnfCoreLoopRR r fe cheap depth n) with
          | .err err => .err err
          | .ok v' st₂ => whnfAppRR r fe cheap depth n v' args (mI + 1) st₂
      | .ok (.none, st₁) => .done e st₁
    else .done e st
  else .done e st
termination_by (n, 2, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

/-- Single-allocation twin of `whnfCoreLoopFast` with `whnfCoreStepR` and `whnfStuckR` fused in:
atoms, 1-arg β, stuck non-recursor spines, and `.proj` steps run with ZERO
`StepRes` allocations and direct self tail calls. -/
@[specialize mode md r] def whnfCoreLoopRR (r : FastFns md) (fe : @& FEnv md) (cheap : Bool)
    (depth : Nat) : Nat → Expr md → CState md → ERes md
  | 0, _, _ => .err (.internal "fuel exhausted: whnfCore loop")
  | n + 1, e, st =>
    match he : e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e st
    | .app f a =>
      match f with
      | .lam _ _ _ =>
        match r.whnfCore cheap depth f st with
        | .err err => .err err
        | .ok v st₁ =>
          match v with
          | .lam ty' body' mb' =>
            if mode.betaSkip mb'.pw then
              whnfCoreLoopRR r fe cheap depth n (Expr.instantiate1C body' a 0) st₁
            else
              match r.inferIO depth a st₁ with
              | .err err => .err err
              | .ok ta st₂ =>
                match r.defeq depth ta ty' st₂ with
                | .err err => .err err
                | .ok true st₃ =>
                  whnfCoreLoopRR r fe cheap depth n (Expr.instantiate1C body' a 0) st₃
                | .ok false st₃ => .ok (Expr.app v a) st₃
          | _ => (whnfAppRR r fe cheap depth n v #[a] 0 st₁).run (whnfCoreLoopRR r fe cheap depth n)
      | f' =>
        let h := Expr.getAppFn f'
        match h with
        | .sort _ | .fvar .. | .forallE .. | .lit _ => .ok e st
        | .const c us =>
          fe.withFind? c (fun _ => .ok e st) fun ci =>
            match ci with
            | .recInfo cv mI rP rules =>
              (whnfStuckRecRR r fe cheap depth n c us cv mI rP rules e st).run
                (whnfCoreLoopRR r fe cheap depth n)
            | _ => .ok e st
        | _ =>
          match r.whnfCore cheap depth h st with
          | .err err => .err err
          | .ok v st₁ =>
            match v with
            | .lam .. =>
              let args := Expr.getAppArgsArr e
              (whnfAppRR r fe cheap depth n v args 0 st₁).run (whnfCoreLoopRR r fe cheap depth n)
            | _ =>
              if headIsRecR fe v then
                let args := Expr.getAppArgsArr e
                (whnfAppRR r fe cheap depth n v args 0 st₁).run (whnfCoreLoopRR r fe cheap depth n)
              else
                let res :=
                  (Expr.reusePtr1 (y := Expr.reApplySpine v e) h v Expr.ptrDecFast
                    (fun hv => ⟨e, by rw [hv, he]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                    (fun _ => ⟨Expr.reApplySpine v e, rfl⟩)).1
                .ok res st₁
    | .proj sn i pe =>
      match (if cheap then r.whnfCore true depth pe st else r.whnf depth pe st) with
      | .err err => .err err
      | .ok c st₁ =>
        match reduceProjCoreIR mode r fe depth sn i c st₁ with
        | .err err => .err err
        | .some m' st₂ => whnfCoreLoopRR r fe cheap depth n m' st₂
        | .none st₂ => .ok e st₂
    | .letE _ _ _ _ => .err (.internal "whnfCore: `let` in an annotated expression")
    | .bvar _ => .err (.notImplemented "whnf beyond the supported fragment")
termination_by n _ _ => (n, 0, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; omega)

end

mutual

private theorem whnfAppRR_toExcept (r : FastFns md) (fe : FEnv md) (cheap : Bool)
    (depth n : Nat) (v : Expr md) (args : Array (Expr md)) (i : Nat) (st : CState md) :
    (whnfAppRR mode r fe cheap depth n v args i st).toExcept =
      whnfAppR mode r.toCoreFnsI fe cheap depth n v args i st := by
  rw [whnfAppRR, whnfAppR]
  by_cases hi : i < args.size
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    have hnonlam : ∀ (v' : Expr md),
        StepRes.toExcept (match Expr.getAppFn v' with
        | .const c us =>
          fe.withFind? c
            (fun _ => .done (Expr.mkAppRange v' args i args.size) st)
            (fun ci =>
              match ci with
              | .recInfo cv mI rP rules =>
                let fa := Expr.app v' args[i]
                if iotaNumArgs fa 0 == mI + 1 && sameLen us cv.levelParams then
                  match iotaRecArrColdR mode r fe depth c us cv mI rP rules fa st with
                  | .error err => .err err
                  | .ok (some e'', st₁) =>
                    if i + 1 == args.size then .next e'' st₁
                    else
                      match whnfCoreLoopRR mode r fe cheap depth n e'' st₁ with
                      | .err err => .err err
                      | .ok v'' st₂ => whnfAppRR mode r fe cheap depth n v'' args (i + 1) st₂
                  | .ok (none, st₁) => whnfAppRR mode r fe cheap depth n fa args (i + 1) st₁
                else whnfAppRR mode r fe cheap depth n fa args (i + 1) st
              | _ => .done (Expr.mkAppRange v' args i args.size) st)
        | _ => .done (Expr.mkAppRange v' args i args.size) st) =
        (if headIsRec fe v' then do
          let fa := Expr.app v' args[i]
          match ← (if iotaArityOk fe fa then iotaRecI mode r.toCoreFnsI fe depth fa
                   else pure none) with
          | some e'' =>
            if i + 1 == args.size then pure (LoopStep.next e'')
            else do
              let v'' ← whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e''
              whnfAppR mode r.toCoreFnsI fe cheap depth n v'' args (i + 1)
          | none => whnfAppR mode r.toCoreFnsI fe cheap depth n fa args (i + 1)
        else pure (LoopStep.done (Expr.mkAppRange v' args i args.size))) st := by
      intro v'
      have hgfApp : Expr.getAppFn (Expr.app v' args[i]) = Expr.getAppFn v' := rfl
      cases hgf : Expr.getAppFn v' with
      | const c us =>
        dsimp only
        rw [FEnv.withFind?_eq]
        cases hfc : fe.find? c with
        | none =>
          have hhr : headIsRec fe v' = false := by simp only [headIsRec, hgf, hfc]
          rw [hhr, ite_eq_right Bool.false_ne_true]; rfl
        | some ci =>
          cases ci with
          | recInfo cv mI rP rules =>
            have hhr : headIsRec fe v' = true := by simp only [headIsRec, hgf, hfc]
            have hioEq : iotaArityOk fe (Expr.app v' args[i]) =
                (iotaNumArgs (Expr.app v' args[i]) 0 == mI + 1 && sameLen us cv.levelParams) := by
              simp only [iotaArityOk, hgfApp, hgf, hfc]
            rw [hhr, ite_eq_left rfl, hioEq]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            by_cases hio : (iotaNumArgs (Expr.app v' args[i]) 0 == mI + 1 && sameLen us cv.levelParams) = true
            · rw [ite_eq_left hio, ite_eq_left hio]
              have hiotaEq :
                  iotaRecArrColdR mode r fe depth c us cv mI rP rules (Expr.app v' args[i]) st =
                    iotaRecI mode r.toCoreFnsI fe depth (Expr.app v' args[i]) st := by
                have hcond :
                    Expr.appSpineLen (Expr.app v' args[i]) 0 = mI + 1 ∧
                      us.length = cv.levelParams.length := by
                  simp only [Bool.and_eq_true, beq_iff_eq, sameLen_eq, iotaNumArgs] at hio
                  exact hio
                unfold iotaRecArrColdR iotaRecI
                rw [hgfApp, hgf]
                dsimp only
                rw [hfc]
                dsimp only
                rw [ite_eq_left hcond]
                split <;> rfl
              rw [hiotaEq]
              cases iotaRecI mode r.toCoreFnsI fe depth (Expr.app v' args[i]) st with
              | error _ => rfl
              | ok p =>
                rcases p with ⟨o, st₁⟩
                cases o with
                | none => exact whnfAppRR_toExcept r fe cheap depth n _ args (i + 1) st₁
                | some e'' =>
                  dsimp only [Except.bind]
                  by_cases hend : (i + 1 == args.size) = true
                  · rw [ite_eq_left hend, ite_eq_left hend]; rfl
                  · rw [ite_eq_right hend, ite_eq_right hend]
                    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                    rw [← whnfCoreLoopRR_toExcept r fe cheap depth n e'' st₁]
                    cases whnfCoreLoopRR mode r fe cheap depth n e'' st₁ with
                    | err _ => rfl
                    | ok v'' st₂ =>
                      exact whnfAppRR_toExcept r fe cheap depth n v'' args (i + 1) st₂
            · rw [ite_eq_right hio, ite_eq_right hio]
              exact whnfAppRR_toExcept r fe cheap depth n _ args (i + 1) st
          | _ =>
            have hhr : headIsRec fe v' = false := by simp only [headIsRec, hgf, hfc]
            rw [hhr, ite_eq_right Bool.false_ne_true]; rfl
      | _ =>
        have hhr : headIsRec fe v' = false := by simp only [headIsRec, hgf]
        rw [hhr, ite_eq_right Bool.false_ne_true]; rfl
    cases v with
    | lam ty body mb =>
      dsimp only
      by_cases hskip : mode.betaSkip mb.pw = true
      · rw [ite_eq_left hskip, ite_eq_left hskip]
        exact betaPeelRR_toExcept r fe cheap depth n body i args (i + 1) st
      · rw [ite_eq_right hskip, ite_eq_right hskip]
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_inferIO]
        cases r.inferIO depth args[i] st with
        | err _ => rfl
        | ok ta st₁ =>
          dsimp only [ERes.toExcept, Except.bind]
          rw [toCoreFnsI_defeq]
          cases r.defeq depth ta ty st₁ with
          | err _ => rfl
          | ok ok st₂ =>
            dsimp only [BRes.toExcept, Except.bind]
            cases ok with
            | true => exact betaPeelRR_toExcept r fe cheap depth n body i args (i + 1) st₂
            | false => rfl
    | bvar k => exact hnonlam (.bvar k)
    | fvar k t => exact hnonlam (.fvar k t)
    | sort u => exact hnonlam (.sort u)
    | const n us => exact hnonlam (.const n us)
    | app f₁ a₁ => exact hnonlam (.app f₁ a₁)
    | forallE t b m => exact hnonlam (.forallE t b m)
    | letE t v' b l => exact hnonlam (.letE t v' b l)
    | lit l => exact hnonlam (.lit l)
    | proj s k e' => exact hnonlam (.proj s k e')
  · rw [dite_eq_right hi, dite_eq_right hi]; rfl
termination_by (n, 1, args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

private theorem betaPeelRR_toExcept (r : FastFns md) (fe : FEnv md) (cheap : Bool)
    (depth n : Nat) (t : Expr md) (s : Nat) (args : Array (Expr md)) (i : Nat) (st : CState md) :
    (betaPeelRR mode r fe cheap depth n t s args i st).toExcept =
      betaPeelR mode r.toCoreFnsI fe cheap depth n t s args i st := by
  rw [betaPeelRR, betaPeelR]
  by_cases hi : i < args.size
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    cases t
    case lam ty body mb =>
      dsimp only
      by_cases hskip : mode.betaSkip mb.pw = true
      · rw [ite_eq_left hskip, ite_eq_left hskip]
        exact betaPeelRR_toExcept r fe cheap depth n body s args (i + 1) st
      · rw [ite_eq_right hskip, ite_eq_right hskip]
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_inferIO]
        cases r.inferIO depth args[i] st with
        | err _ => rfl
        | ok ta st₁ =>
          dsimp only [ERes.toExcept, Except.bind]
          rw [toCoreFnsI_defeq]
          cases r.defeq depth ta (Expr.instantiateRevRange ty args s i) st₁ with
          | err _ => rfl
          | ok ok st₂ =>
            dsimp only [BRes.toExcept, Except.bind]
            cases ok with
            | true => exact betaPeelRR_toExcept r fe cheap depth n body s args (i + 1) st₂
            | false => rfl
    all_goals
      dsimp only [bind, StateT.bind, pure, StateT.pure]
      rw [← whnfCoreLoopRR_toExcept r fe cheap depth n (Expr.instantiateRevRange _ args s i) st]
      cases whnfCoreLoopRR mode r fe cheap depth n (Expr.instantiateRevRange _ args s i) st with
      | err _ => rfl
      | ok v st₁ =>
        exact whnfAppRR_toExcept r fe cheap depth n v args i st₁
  · rw [dite_eq_right hi, dite_eq_right hi]; rfl
termination_by (n, 1, args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

private theorem whnfStuckRecRR_toExcept (r : FastFns md) (fe : FEnv md) (cheap : Bool)
    (depth n : Nat) (c : Key md) (us : List Level) (cv : ConstantVal md)
    (mI rP : Nat) (rules : List (RecRule md)) (e : Expr md) (st : CState md) :
    (whnfStuckRecRR mode r fe cheap depth n c us cv mI rP rules e st).toExcept =
      ((if sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0 then
        let args := Expr.getAppArgsArr e
        if hmI : mI < args.size then do
          match ← iotaRecStepArrI mode r.toCoreFnsI fe depth c us cv mI rP rules e args hmI with
          | .reduced e'' | .raw e'' =>
            if mI + 1 == args.size then pure (LoopStep.next e'')
            else do
              let v' ← whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e''
              whnfAppR mode r.toCoreFnsI fe cheap depth n v' args (mI + 1)
          | .app rhs vals =>
            if mI + 1 == args.size then whnfAppR mode r.toCoreFnsI fe cheap depth n rhs vals 0
            else do
              let step ← whnfAppR mode r.toCoreFnsI fe cheap depth n rhs vals 0
              let v' ← LoopStep.run (whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n) step
              whnfAppR mode r.toCoreFnsI fe cheap depth n v' args (mI + 1)
          | .none => pure (LoopStep.done e)
        else pure (LoopStep.done e)
      else pure (LoopStep.done e)) st) := by
  rw [whnfStuckRecRR]
  by_cases hlen : (sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0) = true
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    dsimp only
    by_cases hmI : mI < (Expr.getAppArgsArr e).size
    · rw [dite_eq_left hmI, dite_eq_left hmI]
      dsimp only [iotaRecStepArrColdR, bind, StateT.bind, pure, StateT.pure]
      cases iotaRecStepArrI mode r.toCoreFnsI fe depth c us cv mI rP rules e (Expr.getAppArgsArr e) hmI st with
      | error _ => rfl
      | ok p =>
        rcases p with ⟨ir, st₁⟩
        cases ir with
        | none => rfl
        | reduced e'' | raw e'' =>
          dsimp only [Except.bind]
          by_cases hend : (mI + 1 == (Expr.getAppArgsArr e).size) = true
          · rw [ite_eq_left hend, ite_eq_left hend]; rfl
          · rw [ite_eq_right hend, ite_eq_right hend]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [← whnfCoreLoopRR_toExcept r fe cheap depth n e'' st₁]
            cases whnfCoreLoopRR mode r fe cheap depth n e'' st₁ with
            | err _ => rfl
            | ok v' st₂ =>
              exact whnfAppRR_toExcept r fe cheap depth n v' (Expr.getAppArgsArr e) (mI + 1) st₂
        | app rhs vals =>
          dsimp only [Except.bind]
          by_cases hend : (mI + 1 == (Expr.getAppArgsArr e).size) = true
          · rw [ite_eq_left hend, ite_eq_left hend]
            exact whnfAppRR_toExcept r fe cheap depth n rhs vals 0 st₁
          · rw [ite_eq_right hend, ite_eq_right hend]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [← whnfAppRR_toExcept r fe cheap depth n rhs vals 0 st₁]
            cases whnfAppRR mode r fe cheap depth n rhs vals 0 st₁ with
            | err _ => rfl
            | done v' st₂ =>
              dsimp only [StepRes.run, StepRes.toExcept, LoopStep.run, Except.bind, pure, StateT.pure]
              exact whnfAppRR_toExcept r fe cheap depth n v' (Expr.getAppArgsArr e) (mI + 1) st₂
            | next e' st₂ =>
              dsimp only [StepRes.run, StepRes.toExcept, LoopStep.run, Except.bind]
              rw [← whnfCoreLoopRR_toExcept r fe cheap depth n e' st₂]
              cases whnfCoreLoopRR mode r fe cheap depth n e' st₂ with
              | err _ => rfl
              | ok v' st₃ =>
                dsimp only [ERes.toExcept, Except.bind]
                exact whnfAppRR_toExcept r fe cheap depth n v' (Expr.getAppArgsArr e) (mI + 1) st₃
    · rw [dite_eq_right hmI, dite_eq_right hmI]; rfl
  · rw [ite_eq_right hlen, ite_eq_right hlen]; rfl
termination_by (n, 2, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

private theorem whnfCoreLoopRR_toExcept (r : FastFns md) (fe : FEnv md) (cheap : Bool)
    (depth : Nat) :
    ∀ (n : Nat) (e : Expr md) (st : CState md),
      (whnfCoreLoopRR mode r fe cheap depth n e st).toExcept =
        whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e st
  | 0, _, _ => by rw [whnfCoreLoopRR.eq_def, whnfCoreLoopFast]; rfl
  | n + 1, e, st => by
    rw [whnfCoreLoopRR.eq_def, whnfCoreLoopFast, whnfCoreStepR.eq_def]
    cases e with
    | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
    | letE _ _ _ _ | bvar _ => rfl
    | proj sn i pe =>
      dsimp only
      cases cheap with
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_whnfCore]
        cases r.whnfCore true depth pe st with
        | err _ => rfl
        | ok c st₁ =>
          dsimp only [ERes.toExcept, Except.bind]
          rw [← reduceProjCoreIR_toExcept mode r fe depth sn i c st₁]
          cases reduceProjCoreIR mode r fe depth sn i c st₁ with
          | err _ | none _ => rfl
          | some m' st₂ => exact whnfCoreLoopRR_toExcept r fe true depth n m' st₂
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_whnf]
        cases r.whnf depth pe st with
        | err _ => rfl
        | ok c st₁ =>
          dsimp only [ERes.toExcept, Except.bind]
          rw [← reduceProjCoreIR_toExcept mode r fe depth sn i c st₁]
          cases reduceProjCoreIR mode r fe depth sn i c st₁ with
          | err _ | none _ => rfl
          | some m' st₂ => exact whnfCoreLoopRR_toExcept r fe false depth n m' st₂
    | app f a =>
      have hrunApp : ∀ (v : Expr md) (arr : Array (Expr md)) (st₁ : CState md),
          ((whnfAppRR mode r fe cheap depth n v arr 0 st₁).run
            (whnfCoreLoopRR mode r fe cheap depth n)).toExcept =
          (whnfAppR mode r.toCoreFnsI fe cheap depth n v arr 0 >>= fun s =>
            match s with
            | .next e' => whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e'
            | .done x => pure x) st₁ := by
        intro v arr st₁
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [StepRes.run_toExcept _ _ (fun e' st' => whnfCoreLoopRR_toExcept r fe cheap depth n e' st')]
        rw [whnfAppRR_toExcept]
        cases whnfAppR mode r.toCoreFnsI fe cheap depth n v arr 0 st₁ with
        | error _ => rfl
        | ok p => rcases p with ⟨ls, st₂⟩; cases ls <;> rfl
      have hnonlamF : ∀ (f' : Expr md),
          ERes.toExcept (let h := Expr.getAppFn f'
           match h with
           | .sort _ | .fvar .. | .forallE .. | .lit _ => .ok (.app f' a) st
           | .const c us =>
             fe.withFind? c (fun _ => .ok (.app f' a) st) fun ci =>
               match ci with
               | .recInfo cv mI rP rules =>
                 (whnfStuckRecRR mode r fe cheap depth n c us cv mI rP rules (.app f' a) st).run
                   (whnfCoreLoopRR mode r fe cheap depth n)
               | _ => .ok (.app f' a) st
           | _ =>
             match r.whnfCore cheap depth h st with
             | .err err => .err err
             | .ok v st₁ =>
               match v with
               | .lam .. =>
                 (whnfAppRR mode r fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                   (whnfCoreLoopRR mode r fe cheap depth n)
               | _ =>
                 if headIsRecR fe v then
                   (whnfAppRR mode r fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                     (whnfCoreLoopRR mode r fe cheap depth n)
                 else
                   let res :=
                     (Expr.reusePtr1 (y := Expr.reApplySpine v (.app f' a)) h v Expr.ptrDecFast
                       (fun hv => ⟨.app f' a, by rw [hv]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                       (fun _ => ⟨Expr.reApplySpine v (.app f' a), rfl⟩)).1
                   .ok res st₁) =
          ((let h := Expr.getAppFn f'
            if isStuckHeadC h then whnfStuckR mode r.toCoreFnsI fe cheap depth n h (.app f' a)
            else do
              let v ← r.toCoreFnsI.whnfCore cheap depth h
              match v with
              | .lam .. => whnfAppR mode r.toCoreFnsI fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0
              | _ =>
                if headIsRec fe v then
                  whnfAppR mode r.toCoreFnsI fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0
                else
                  let res :=
                    (Expr.reusePtr1 (y := Expr.reApplySpine v (.app f' a)) h v Expr.ptrDecFast
                      (fun hv => ⟨.app f' a, by rw [hv]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                      (fun _ => ⟨Expr.reApplySpine v (.app f' a), rfl⟩)).1
                  pure (.done res)) >>= fun s =>
            match s with
            | .next e' => whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e'
            | .done x => pure x) st := by
        intro f'
        have hdispatch : ∀ (h : Expr md) (hh : Expr.getAppFn f' = h),
            ERes.toExcept (match h with
             | .sort _ | .fvar .. | .forallE .. | .lit _ => .ok (.app f' a) st
             | .const c us =>
               fe.withFind? c (fun _ => .ok (.app f' a) st) fun ci =>
                 match ci with
                 | .recInfo cv mI rP rules =>
                   (whnfStuckRecRR mode r fe cheap depth n c us cv mI rP rules (.app f' a) st).run
                     (whnfCoreLoopRR mode r fe cheap depth n)
                 | _ => .ok (.app f' a) st
             | _ =>
               match r.whnfCore cheap depth h st with
               | .err err => .err err
               | .ok v st₁ =>
                 match v with
                 | .lam .. =>
                   (whnfAppRR mode r fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                     (whnfCoreLoopRR mode r fe cheap depth n)
                 | _ =>
                   if headIsRecR fe v then
                     (whnfAppRR mode r fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                       (whnfCoreLoopRR mode r fe cheap depth n)
                   else
                     let res :=
                       (Expr.reusePtr1 (y := Expr.reApplySpine v (.app f' a)) h v Expr.ptrDecFast
                         (fun hv => ⟨.app f' a, by rw [hv, ← hh]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                         (fun _ => ⟨Expr.reApplySpine v (.app f' a), rfl⟩)).1
                     .ok res st₁) =
            ((if isStuckHeadC h then whnfStuckR mode r.toCoreFnsI fe cheap depth n h (.app f' a)
              else do
                let v ← r.toCoreFnsI.whnfCore cheap depth h
                match v with
                | .lam .. => whnfAppR mode r.toCoreFnsI fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0
                | _ =>
                  if headIsRec fe v then
                    whnfAppR mode r.toCoreFnsI fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0
                  else
                    let res :=
                      (Expr.reusePtr1 (y := Expr.reApplySpine v (.app f' a)) h v Expr.ptrDecFast
                        (fun hv => ⟨.app f' a, by rw [hv, ← hh]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                        (fun _ => ⟨Expr.reApplySpine v (.app f' a), rfl⟩)).1
                    pure (.done res)) >>= fun s =>
              match s with
              | .next e' => whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e'
              | .done x => pure x) st := by
          intro h hh
          have hnonstuck : isStuckHeadC h = false →
              ERes.toExcept (match r.whnfCore cheap depth h st with
               | .err err => .err err
               | .ok v st₁ =>
                 match v with
                 | .lam .. =>
                   (whnfAppRR mode r fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                     (whnfCoreLoopRR mode r fe cheap depth n)
                 | _ =>
                   if headIsRecR fe v then
                     (whnfAppRR mode r fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                       (whnfCoreLoopRR mode r fe cheap depth n)
                   else
                     let res :=
                       (Expr.reusePtr1 (y := Expr.reApplySpine v (.app f' a)) h v Expr.ptrDecFast
                         (fun hv => ⟨.app f' a, by rw [hv, ← hh]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                         (fun _ => ⟨Expr.reApplySpine v (.app f' a), rfl⟩)).1
                     .ok res st₁) =
              ((if isStuckHeadC h then whnfStuckR mode r.toCoreFnsI fe cheap depth n h (.app f' a)
                else do
                  let v ← r.toCoreFnsI.whnfCore cheap depth h
                  match v with
                  | .lam .. => whnfAppR mode r.toCoreFnsI fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0
                  | _ =>
                    if headIsRec fe v then
                      whnfAppR mode r.toCoreFnsI fe cheap depth n v (Expr.getAppArgsArr (.app f' a)) 0
                    else
                      let res :=
                        (Expr.reusePtr1 (y := Expr.reApplySpine v (.app f' a)) h v Expr.ptrDecFast
                          (fun hv => ⟨.app f' a, by rw [hv, ← hh]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                          (fun _ => ⟨Expr.reApplySpine v (.app f' a), rfl⟩)).1
                      pure (.done res)) >>= fun s =>
                match s with
                | .next e' => whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e'
                | .done x => pure x) st := by
            intro hns
            rw [hns, ite_eq_right Bool.false_ne_true]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [toCoreFnsI_whnfCore]
            cases r.whnfCore cheap depth h st with
            | err _ => rfl
            | ok v st₁ =>
              dsimp only [ERes.toExcept, Except.bind]
              have hnonlamV : ∀ (v' : Expr md),
                  ERes.toExcept (if headIsRecR fe v' then
                    (whnfAppRR mode r fe cheap depth n v' (Expr.getAppArgsArr (.app f' a)) 0 st₁).run
                      (whnfCoreLoopRR mode r fe cheap depth n)
                  else
                    let res :=
                      (Expr.reusePtr1 (y := Expr.reApplySpine v' (.app f' a)) h v' Expr.ptrDecFast
                        (fun hv => ⟨.app f' a, by rw [hv, ← hh]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                        (fun _ => ⟨Expr.reApplySpine v' (.app f' a), rfl⟩)).1
                    .ok res st₁) =
                  (((if headIsRec fe v' then
                      whnfAppR mode r.toCoreFnsI fe cheap depth n v' (Expr.getAppArgsArr (.app f' a)) 0
                    else
                      let res :=
                        (Expr.reusePtr1 (y := Expr.reApplySpine v' (.app f' a)) h v' Expr.ptrDecFast
                          (fun hv => ⟨.app f' a, by rw [hv, ← hh]; exact (reApplySpine_getAppFn (.app f' a)).symm⟩)
                          (fun _ => ⟨Expr.reApplySpine v' (.app f' a), rfl⟩)).1
                      pure (.done res)) >>= fun s =>
                    match s with
                    | .next e' => whnfCoreLoopFast mode r.toCoreFnsI fe cheap depth n e'
                    | .done x => pure x) st₁) := by
                intro v'
                rw [headIsRecR_eq]
                by_cases hrec : headIsRec fe v' = true
                · rw [ite_eq_left hrec, ite_eq_left hrec]
                  exact hrunApp v' (Expr.getAppArgsArr (.app f' a)) st₁
                · rw [ite_eq_right hrec, ite_eq_right hrec]; rfl
              dsimp only [ERes.toExcept, bind, StateT.bind, pure, Except.bind] at hnonlamV
              cases v with
              | lam ty' body' mb' => exact hrunApp (.lam ty' body' mb') (Expr.getAppArgsArr (.app f' a)) st₁
              | bvar i => exact hnonlamV (.bvar i)
              | fvar i t => exact hnonlamV (.fvar i t)
              | sort u => exact hnonlamV (.sort u)
              | const n us => exact hnonlamV (.const n us)
              | app f₁ a₁ => exact hnonlamV (.app f₁ a₁)
              | forallE t b m => exact hnonlamV (.forallE t b m)
              | letE t v' b l => exact hnonlamV (.letE t v' b l)
              | lit l => exact hnonlamV (.lit l)
              | proj s i e' => exact hnonlamV (.proj s i e')
          cases h with
          | sort _ | fvar _ _ | forallE _ _ _ | lit _ =>
            simp only [isStuckHeadC, whnfStuckR, ↓reduceIte]; rfl
          | const c us =>
            simp only [isStuckHeadC, whnfStuckR, ↓reduceIte, FEnv.withFind?_eq]
            cases fe.find? c with
            | none => rfl
            | some ci =>
              cases ci with
              | recInfo cv mI rP rules =>
                dsimp only [bind, StateT.bind, pure, StateT.pure]
                rw [StepRes.run_toExcept _ _ (fun e' st' => whnfCoreLoopRR_toExcept r fe cheap depth n e' st')]
                rw [whnfStuckRecRR_toExcept]
                have hbind : ∀ (x : Except (CheckError md) (LoopStep (Expr md) × CState md))
                    (f : Expr md → CState md → Except (CheckError md) (Expr md × CState md)),
                    Except.bind x (fun p => LoopStep.run f p.1 p.2) =
                    Except.bind x (fun p => (match p.1 with | .next e' => f e' | .done v => StateT.pure v) p.2) := by
                  intro x f; cases x with | error _ => rfl | ok p => rcases p with ⟨ls, st₁⟩; cases ls <;> rfl
                exact hbind _ _
              | _ => rfl
          | bvar _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
            exact hnonstuck rfl
        exact hdispatch (Expr.getAppFn f') rfl
      cases f with
      | lam ty body mb =>
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_whnfCore]
        cases r.whnfCore cheap depth (.lam ty body mb) st with
        | err _ => rfl
        | ok v st₁ =>
          dsimp only [ERes.toExcept, Except.bind]
          cases v
          case lam ty' body' mb' =>
            dsimp only
            by_cases hskip : mode.betaSkip mb'.pw = true
            · rw [ite_eq_left hskip, ite_eq_left hskip]
              exact whnfCoreLoopRR_toExcept r fe cheap depth n (Expr.instantiate1C body' a 0) st₁
            · rw [ite_eq_right hskip, ite_eq_right hskip]
              dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
              rw [toCoreFnsI_inferIO]
              cases r.inferIO depth a st₁ with
              | err _ => rfl
              | ok ta st₂ =>
                dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                rw [toCoreFnsI_defeq]
                cases r.defeq depth ta ty' st₂ with
                | err _ => rfl
                | ok ok st₃ =>
                  dsimp only [BRes.toExcept, Except.bind]
                  cases ok with
                  | true =>
                    exact whnfCoreLoopRR_toExcept r fe cheap depth n (Expr.instantiate1C body' a 0) st₃
                  | false => rfl
          all_goals exact hrunApp _ #[a] st₁
      | bvar k => exact hnonlamF (.bvar k)
      | fvar k t => exact hnonlamF (.fvar k t)
      | sort u => exact hnonlamF (.sort u)
      | const n us => exact hnonlamF (.const n us)
      | app f₁ a₁ => exact hnonlamF (.app f₁ a₁)
      | forallE t b m => exact hnonlamF (.forallE t b m)
      | letE t v' b l => exact hnonlamF (.letE t v' b l)
      | lit l => exact hnonlamF (.lit l)
      | proj s k e' => exact hnonlamF (.proj s k e')
termination_by n _ _ => (n, 0, 0, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; omega)

end

/-! ### Stage B: Single-allocation `whnf` loop -/

/-- Single-allocation twin of `reduceNatIFast` (`OptERes`: 1 alloc vs 3). -/
@[specialize md r] def reduceNatIFastR (r : FastFns md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) (st : CState md) : OptERes md :=
  match e with
  | .app f₁ b =>
    match f₁ with
    | .const c us =>
      match us with
      | _ :: _ => .none st
      | [] =>
        match c with
        | .role .natSucc =>
          if natOk then
            match r.whnf depth b st with
            | .err err => .err err
            | .ok w st₁ =>
              match rawNatLitC? w with
              | some n => .some (Expr.lit (.natVal (n + 1))) st₁
              | none => .none st₁
          else .none st
        | _ => .none st
    | .app f₂ a =>
      match f₂ with
      | .const c us =>
        match us with
        | _ :: _ => .none st
        | [] =>
          match NatBinOp.ofKey? c with
          | none => .none st
          | some op =>
            if natOpStoredF fe c then
              match r.whnf depth a st with
              | .err err => .err err
              | .ok w₁ st₁ =>
                match rawNatLitC? w₁ with
                | some n₁ =>
                  match r.whnf depth b st₁ with
                  | .err err => .err err
                  | .ok w₂ st₂ =>
                    match rawNatLitC? w₂ with
                    | some n₂ =>
                      match op.resultExec n₁ n₂ with
                      | some res => .some res st₂
                      | none => .none st₂
                    | none => .none st₂
                | none => .none st₁
            else if op.isWf && natOk then
              match r.whnf depth a st with
              | .err err => .err err
              | .ok w₁ st₁ =>
                match rawNatLitC? w₁ with
                | some _ =>
                  match r.whnf depth b st₁ with
                  | .err err => .err err
                  | .ok w₂ st₂ =>
                    match rawNatLitC? w₂ with
                    | some _ => .err (.notImplemented msg!"native Nat computation on literals ({c})")
                    | none => .none st₂
                | none => .none st₁
            else .none st
      | _ => .none st
    | _ => .none st
  | _ => .none st

private theorem reduceNatIFastR_toExcept (r : FastFns md) (fe : FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) (st : CState md) :
    (reduceNatIFastR r fe natOk depth e st).toExcept =
      reduceNatIFast r.toCoreFnsI fe natOk depth e st := by
  unfold reduceNatIFastR reduceNatIFast
  cases e with
  | app f₁ b =>
    cases f₁ with
    | const c us =>
      cases us with
      | cons _ _ => rfl
      | nil =>
        cases c with
        | role rl =>
          cases rl with
          | natSucc =>
            dsimp only
            by_cases hn : natOk = true
            · rw [ite_eq_left hn, ite_eq_left hn]
              dsimp only [bind, StateT.bind, pure, StateT.pure]
              rw [toCoreFnsI_whnf]
              cases r.whnf depth b st with
              | err _ => rfl
              | ok w st₁ =>
                dsimp only [ERes.toExcept, Except.bind]
                cases rawNatLitC? w <;> rfl
            · rw [ite_eq_right hn, ite_eq_right hn]; rfl
          | _ => rfl
        | id _ | aux _ _ => rfl
    | app f₂ a =>
      cases f₂ with
      | const c us =>
        cases us with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          cases NatBinOp.ofKey? c with
          | none => rfl
          | some op =>
            dsimp only
            by_cases hs : natOpStoredF fe c = true
            · rw [ite_eq_left hs, ite_eq_left hs]
              dsimp only [bind, StateT.bind, pure, StateT.pure]
              rw [toCoreFnsI_whnf]
              cases r.whnf depth a st with
              | err _ => rfl
              | ok w₁ st₁ =>
                dsimp only [ERes.toExcept, Except.bind]
                cases rawNatLitC? w₁ with
                | none => rfl
                | some n₁ =>
                  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                  rw [toCoreFnsI_whnf]
                  cases r.whnf depth b st₁ with
                  | err _ => rfl
                  | ok w₂ st₂ =>
                    dsimp only [ERes.toExcept, Except.bind]
                    cases rawNatLitC? w₂ with
                    | none => rfl
                    | some n₂ =>
                      dsimp only [OptERes.toExcept, StateT.pure, Except.pure]
                      cases op.resultExec n₁ n₂ <;> rfl
            · rw [ite_eq_right hs, ite_eq_right hs]
              by_cases hw : (op.isWf && natOk) = true
              · rw [ite_eq_left hw, ite_eq_left hw]
                dsimp only [bind, StateT.bind, pure, StateT.pure]
                rw [toCoreFnsI_whnf]
                cases r.whnf depth a st with
                | err _ => rfl
                | ok w₁ st₁ =>
                  dsimp only [ERes.toExcept, Except.bind]
                  cases rawNatLitC? w₁ with
                  | none => rfl
                  | some _ =>
                    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                    rw [toCoreFnsI_whnf]
                    cases r.whnf depth b st₁ with
                    | err _ => rfl
                    | ok w₂ st₂ =>
                      dsimp only [ERes.toExcept, Except.bind]
                      cases rawNatLitC? w₂ <;> rfl
              · rw [ite_eq_right hw, ite_eq_right hw]; rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- Single-allocation fused `whnf` loop (twin of `whnfLoopFastN`): eliminates
`StepRes`, `OptERes` (for `unfoldDefinitionI`), `Prod`, and `Except` allocations
on every iteration and tail-calls directly. -/
@[specialize md r] def whnfLoopFastNR (r : FastFns md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) : Nat → Expr md → CState md → ERes md
  | 0, _, _ => .err (.internal "fuel exhausted: whnf loop")
  | n + 1, e, st =>
    match r.whnfCore false depth e st with
    | .err err => .err err
    | .ok e₁ st₁ =>
      let unfoldConst (cn : Key md) (us : List Level) (isApp : Bool) (st' : CState md) : ERes md :=
        fe.withFind? cn (fun _ => .ok e₁ st') fun ci =>
          match ci with
          | .defnInfo cv v _ =>
            if sameLen us cv.levelParams then
              match constValAtWithMR cn cv v us st' with
              | .err err => .err err
              | .ok v' st₂ =>
                let nextE := if isApp then Expr.reApplySpine v' e₁ else v'
                whnfLoopFastNR r fe natOk depth n nextE st₂
            else .ok e₁ st'
          | _ => .ok e₁ st'
      match e₁ with
      | .app .. =>
        match reduceNatIFastR r fe natOk depth e₁ st₁ with
        | .err err => .err err
        | .some e₂ st₂ =>
          if (n != 0) && e₂.isLit then .ok e₂ st₂
          else whnfLoopFastNR r fe natOk depth n e₂ st₂
        | .none st₂ =>
          match Expr.getAppFn e₁ with
          | .const cn us => unfoldConst cn us true st₂
          | _ => .ok e₁ st₂
      | .const cn us => unfoldConst cn us false st₁
      | _ => .ok e₁ st₁

private theorem whnfLoopFastNR_unfold_eq (r : FastFns md) (fe : FEnv md) (natOk : Bool)
    (depth n : Nat) (e₁ : Expr md) (cn : Key md) (us : List Level) (isApp : Bool)
    (st : CState md)
    (hgf : Expr.getAppFn e₁ = .const cn us)
    (hre : ∀ v', (if isApp then Expr.reApplySpine v' e₁ else v') = Expr.reApplySpine v' e₁)
    (ih : ∀ e' st', (whnfLoopFastNR r fe natOk depth n e' st').toExcept =
        whnfLoopFastN r.toCoreFnsI fe natOk depth n e' st') :
    ERes.toExcept (fe.withFind? cn (fun _ => .ok e₁ st) fun ci =>
      match ci with
      | .defnInfo cv v _ =>
        if sameLen us cv.levelParams then
          match constValAtWithMR cn cv v us st with
          | .err err => .err err
          | .ok v' st₂ =>
            let nextE := if isApp then Expr.reApplySpine v' e₁ else v'
            whnfLoopFastNR r fe natOk depth n nextE st₂
        else .ok e₁ st
      | _ => .ok e₁ st) =
    (Except.bind (unfoldDefinitionI fe e₁ st) fun p =>
      match p.1 with
      | some e₂ => whnfLoopFastN r.toCoreFnsI fe natOk depth n e₂ p.2
      | none => .ok (e₁, p.2)) := by
  rw [FEnv.withFind?_eq]
  unfold unfoldDefinitionI unfoldInfoC
  rw [hgf]
  dsimp only
  cases fe.find? cn with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv v hint =>
      dsimp only
      by_cases hlen : sameLen us cv.levelParams = true
      · rw [ite_eq_left hlen, ite_eq_left hlen]
        dsimp only [unfoldWithInfoI, bind, StateT.bind, pure, StateT.pure]
        rw [← constValAtWithMR_toExcept]
        cases constValAtWithMR cn cv v us st with
        | err _ => rfl
        | ok v' st₂ =>
          dsimp only [ERes.toExcept, Except.bind]
          rw [hre v']
          exact ih (Expr.reApplySpine v' e₁) st₂
      · rw [ite_eq_right hlen, ite_eq_right hlen]; rfl
    | _ => rfl

private theorem whnfLoopFastNR_toExcept (r : FastFns md) (fe : FEnv md) (natOk : Bool)
    (depth : Nat) :
    ∀ (n : Nat) (e : Expr md) (st : CState md),
      (whnfLoopFastNR r fe natOk depth n e st).toExcept =
        whnfLoopFastN r.toCoreFnsI fe natOk depth n e st
  | 0, _, _ => rfl
  | n + 1, e, st => by
    unfold whnfLoopFastNR whnfLoopFastN whnfStepRFast
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    rw [toCoreFnsI_whnfCore]
    cases r.whnfCore false depth e st with
    | err _ => rfl
    | ok e₁ st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      have ih := whnfLoopFastNR_toExcept r fe natOk depth n
      cases e₁
      case app f₁ b₁ =>
        dsimp only
        rw [← reduceNatIFastR_toExcept r fe natOk depth (.app f₁ b₁) st₁]
        cases reduceNatIFastR r fe natOk depth (.app f₁ b₁) st₁ with
        | err _ => rfl
        | some e₂ st₂ =>
          dsimp only [OptERes.toExcept, Except.bind]
          by_cases hl : ((n != 0) && e₂.isLit) = true
          · rw [ite_eq_left hl, ite_eq_left hl]; rfl
          · rw [ite_eq_right hl, ite_eq_right hl]; exact ih e₂ st₂
        | none st₂ =>
          dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          cases hgf : Expr.getAppFn (.app f₁ b₁) with
          | const cn us =>
            dsimp only
            refine (whnfLoopFastNR_unfold_eq r fe natOk depth n (.app f₁ b₁) cn us true st₂ hgf (fun _ => rfl) ih).trans ?_
            dsimp only [Except.bind]
            cases unfoldDefinitionI fe (.app f₁ b₁) st₂ with
            | error _ => rfl
            | ok p => rcases p with ⟨o, st₃⟩; cases o <;> rfl
          | _ =>
            unfold unfoldDefinitionI unfoldInfoC
            rw [hgf]; rfl
      case const cn us =>
        dsimp only [reduceNatIFast, pure, StateT.pure, Except.bind, Except.pure, bind, StateT.bind]
        refine (whnfLoopFastNR_unfold_eq r fe natOk depth n (.const cn us) cn us false st₁ rfl (fun _ => rfl) ih).trans ?_
        dsimp only [Except.bind]
        cases unfoldDefinitionI fe (.const cn us) st₁ with
        | error _ => rfl
        | ok p => rcases p with ⟨o, st₃⟩; cases o <;> rfl
      all_goals
        dsimp only [reduceNatIFast, pure, StateT.pure, Except.bind, Except.pure, bind, StateT.bind,
          unfoldDefinitionI, unfoldInfoC, Expr.getAppFn]

@[inline, specialize md r] def whnfBodyIFastR (r : FastFns md) (fe : @& FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) (st : CState md) : ERes md :=
  whnfLoopFastNR r fe natOk depth whnfLoopFuel e st

private theorem whnfBodyIFastR_toExcept (r : FastFns md) (fe : FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) (st : CState md) :
    (whnfBodyIFastR r fe natOk depth e st).toExcept =
      whnfBodyIFast r.toCoreFnsI fe natOk depth e st :=
  whnfLoopFastNR_toExcept r fe natOk depth whnfLoopFuel e st

/-! ### Stage C: Single-allocation `infer` & `inferIO` spines, telescopes, and bodies -/

/-- Single-allocation unboxed-`USize` twin of `inferSpineIFastLoop`. -/
@[specialize md r] def inferSpineIFastLoopR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) (st : CState md) : ERes md :=
  if hi : i < n then
    have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    let a := args.uget i hi'
    let i1 := i + 1
    match ty with
    | .forallE dom body _mt =>
      let dom' := if s == i then dom else instRevRangeSlow dom args s i
      match r.infer depth a st with
      | .err err => .err err
      | .ok ta st₁ =>
        match r.defeq depth ta dom' st₁ with
        | .err err => .err err
        | .ok true st₂ => inferSpineIFastLoopR r fe depth body args n hn hlt s i1 st₂
        | .ok false _ =>
          .err (.invalid (Msg.withTerms "application type mismatch"
            [("argument", a), ("argument has type", ta), ("but is expected to have type", dom')]))
    | _ =>
      let ty' := if s == i then ty else instRevRangeSlow ty args s i
      match r.whnf depth ty' st with
      | .err err => .err err
      | .ok w st₁ =>
        match w with
        | .forallE dom body _mt =>
          match r.infer depth a st₁ with
          | .err err => .err err
          | .ok ta st₂ =>
            match r.defeq depth ta dom st₂ with
            | .err err => .err err
            | .ok true st₃ => inferSpineIFastLoopR r fe depth body args n hn hlt i i1 st₃
            | .ok false _ =>
              .err (.invalid (Msg.withTerms "application type mismatch"
                [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        | _ =>
          .err (.invalid (Msg.withTerms "function expected"
            [("argument", a), ("function has type", w)]))
  else
    .ok (if s == i then ty else instRevRangeSlow ty args s i) st
termination_by args.size - i.toNat
decreasing_by
  all_goals
    have hlt' := hlt
    simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem inferSpineIFastLoopR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) (st : CState md) :
    (inferSpineIFastLoopR r fe depth ty args n hn hlt s i st).toExcept =
      inferSpineIFastLoop r.toCoreFnsI fe depth ty args n hn hlt s i st := by
  rw [inferSpineIFastLoopR, inferSpineIFastLoop]
  by_cases hi : i < n
  · have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    have hlt' := hlt; simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    have hnonpi : ∀ (ty' : Expr md),
        ERes.toExcept (let ty'' := if s == i then ty' else instRevRangeSlow ty' args s i
         match r.whnf depth ty'' st with
         | .err err => .err err
         | .ok w st₁ =>
           match w with
           | .forallE dom body _mt =>
             match r.infer depth (args.uget i hi') st₁ with
             | .err err => .err err
             | .ok ta st₂ =>
               match r.defeq depth ta dom st₂ with
               | .err err => .err err
               | .ok true st₃ => inferSpineIFastLoopR r fe depth body args n hn hlt i (i + 1) st₃
               | .ok false _ =>
                 .err (.invalid (Msg.withTerms "application type mismatch"
                   [("argument", args.uget i hi'), ("argument has type", ta), ("but is expected to have type", dom)]))
           | _ =>
             .err (.invalid (Msg.withTerms "function expected"
               [("argument", args.uget i hi'), ("function has type", w)]))) =
        (do
          let ty'' := if s == i then ty' else instRevRangeSlow ty' args s i
          let w ← r.toCoreFnsI.whnf depth ty''
          match w with
          | .forallE dom body _mt => do
            let ta ← r.toCoreFnsI.infer depth (args.uget i hi')
            unless ← r.toCoreFnsI.defeq depth ta dom do
              throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                [("argument", args.uget i hi'), ("argument has type", ta), ("but is expected to have type", dom)]))
            inferSpineIFastLoop r.toCoreFnsI fe depth body args n hn hlt i (i + 1)
          | _ => throw (CheckError.invalid (Msg.withTerms "function expected"
            [("argument", args.uget i hi'), ("function has type", w)]))) st := by
      intro ty'
      dsimp only [bind, StateT.bind, pure, StateT.pure]
      rw [toCoreFnsI_whnf]
      cases r.whnf depth (if s == i then ty' else instRevRangeSlow ty' args s i) st with
      | err _ => rfl
      | ok w st₁ =>
        dsimp only [ERes.toExcept, Except.bind]
        cases w
        case forallE dom body mt =>
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
          rw [toCoreFnsI_infer]
          cases r.infer depth (args.uget i hi') st₁ with
          | err _ => rfl
          | ok ta st₂ =>
            dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            rw [toCoreFnsI_defeq]
            cases r.defeq depth ta dom st₂ with
            | err _ => rfl
            | ok ok st₃ =>
              dsimp only [BRes.toExcept, Except.bind]
              cases ok with
              | false => rfl
              | true =>
                exact inferSpineIFastLoopR_toExcept r fe depth body args n hn hlt i (i + 1) st₃
        all_goals rfl
    cases ty
    case forallE dom body mt =>
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      rw [toCoreFnsI_infer]
      cases r.infer depth (args.uget i hi') st with
      | err _ => rfl
      | ok ta st₁ =>
        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_defeq]
        cases r.defeq depth ta (if s == i then dom else instRevRangeSlow dom args s i) st₁ with
        | err _ => rfl
        | ok ok st₂ =>
          dsimp only [BRes.toExcept, Except.bind]
          cases ok with
          | false => rfl
          | true =>
            exact inferSpineIFastLoopR_toExcept r fe depth body args n hn hlt s (i + 1) st₂
    all_goals exact hnonpi _
  · rw [dite_eq_right hi, dite_eq_right hi]; rfl
termination_by args.size - i.toNat
decreasing_by
  all_goals omega

@[noinline, specialize md] def inferSpineOverflowR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md)) (st : CState md) : ERes md :=
  ERes.ofExcept (inferSpineI r.toCoreFnsI fe depth ty args 0 0 st)

@[inline, specialize md r] def inferSpineIFastR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md)) (st : CState md) : ERes md :=
  if hlt : args.size < USize.size then
    have hn : args.size.toUSize.toNat = args.size := by
      have hlt' := hlt; simp only [USize.size] at hlt'
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hlt']
    inferSpineIFastLoopR r fe depth ty args args.size.toUSize hn hlt 0 0 st
  else
    inferSpineOverflowR r fe depth ty args st

private theorem inferSpineIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md)) (st : CState md) :
    (inferSpineIFastR r fe depth ty args st).toExcept =
      inferSpineIFast r.toCoreFnsI fe depth ty args st := by
  unfold inferSpineIFastR inferSpineIFast
  split
  · exact inferSpineIFastLoopR_toExcept r fe depth ty args _ _ _ 0 0 st
  · exact ERes.toExcept_ofExcept _

/-- Single-allocation unboxed-`USize` twin of `inferSpineIOIFastLoop`. -/
@[specialize mode md r] def inferSpineIOIFastLoopR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) (st : CState md) : ERes md :=
  if hi : i < n then
    have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    let a := args.uget i hi'
    let i1 := i + 1
    match ty with
    | .forallE dom body mt =>
      if mode.ioSkip mt.pw then
        inferSpineIOIFastLoopR r fe depth body args n hn hlt s i1 st
      else
        let dom' := if s == i then dom else instRevRangeSlow dom args s i
        match r.infer depth a st with
        | .err err => .err err
        | .ok ta st₁ =>
          match r.defeq depth ta dom' st₁ with
          | .err err => .err err
          | .ok true st₂ => inferSpineIOIFastLoopR r fe depth body args n hn hlt s i1 st₂
          | .ok false _ =>
            .err (.invalid (Msg.withTerms "application type mismatch"
              [("argument", a), ("argument has type", ta), ("but is expected to have type", dom')]))
    | _ =>
      let ty' := if s == i then ty else instRevRangeSlow ty args s i
      match r.whnf depth ty' st with
      | .err err => .err err
      | .ok w st₁ =>
        match w with
        | .forallE dom body mt =>
          if mode.ioSkip mt.pw then
            inferSpineIOIFastLoopR r fe depth body args n hn hlt i i1 st₁
          else
            match r.infer depth a st₁ with
            | .err err => .err err
            | .ok ta st₂ =>
              match r.defeq depth ta dom st₂ with
              | .err err => .err err
              | .ok true st₃ => inferSpineIOIFastLoopR r fe depth body args n hn hlt i i1 st₃
              | .ok false _ =>
                .err (.invalid (Msg.withTerms "application type mismatch"
                  [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        | _ =>
          .err (.invalid (Msg.withTerms "function expected"
            [("argument", a), ("function has type", w)]))
  else
    .ok (if s == i then ty else instRevRangeSlow ty args s i) st
termination_by args.size - i.toNat
decreasing_by
  all_goals
    have hlt' := hlt
    simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem inferSpineIOIFastLoopR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md))
    (n : USize) (hn : n.toNat = args.size) (hlt : args.size < USize.size)
    (s i : USize) (st : CState md) :
    (inferSpineIOIFastLoopR mode r fe depth ty args n hn hlt s i st).toExcept =
      inferSpineIOIFastLoop mode r.toCoreFnsI fe depth ty args n hn hlt s i st := by
  rw [inferSpineIOIFastLoopR, inferSpineIOIFastLoop]
  by_cases hi : i < n
  · have hi' : i.toNat < args.size := by rw [← hn]; exact USize.lt_iff_toNat_lt.mp hi
    have hlt' := hlt; simp only [USize.size] at hlt'
    have hinc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    have hnonpi : ∀ (ty' : Expr md),
        ERes.toExcept (let ty'' := if s == i then ty' else instRevRangeSlow ty' args s i
         match r.whnf depth ty'' st with
         | .err err => .err err
         | .ok w st₁ =>
           match w with
           | .forallE dom body mt =>
             if mode.ioSkip mt.pw then
               inferSpineIOIFastLoopR mode r fe depth body args n hn hlt i (i + 1) st₁
             else
               match r.infer depth (args.uget i hi') st₁ with
               | .err err => .err err
               | .ok ta st₂ =>
                 match r.defeq depth ta dom st₂ with
                 | .err err => .err err
                 | .ok true st₃ => inferSpineIOIFastLoopR mode r fe depth body args n hn hlt i (i + 1) st₃
                 | .ok false _ =>
                   .err (.invalid (Msg.withTerms "application type mismatch"
                     [("argument", args.uget i hi'), ("argument has type", ta), ("but is expected to have type", dom)]))
           | _ =>
             .err (.invalid (Msg.withTerms "function expected"
               [("argument", args.uget i hi'), ("function has type", w)]))) =
        (do
          let ty'' := if s == i then ty' else instRevRangeSlow ty' args s i
          let w ← r.toCoreFnsI.whnf depth ty''
          match w with
          | .forallE dom body mt => do
            unless mode.ioSkip mt.pw do
              let ta ← r.toCoreFnsI.infer depth (args.uget i hi')
              unless ← r.toCoreFnsI.defeq depth ta dom do
                throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                  [("argument", args.uget i hi'), ("argument has type", ta), ("but is expected to have type", dom)]))
            inferSpineIOIFastLoop mode r.toCoreFnsI fe depth body args n hn hlt i (i + 1)
          | _ => throw (CheckError.invalid (Msg.withTerms "function expected"
            [("argument", args.uget i hi'), ("function has type", w)]))) st := by
      intro ty'
      dsimp only [bind, StateT.bind, pure, StateT.pure]
      rw [toCoreFnsI_whnf]
      cases r.whnf depth (if s == i then ty' else instRevRangeSlow ty' args s i) st with
      | err _ => rfl
      | ok w st₁ =>
        dsimp only [ERes.toExcept, Except.bind]
        cases w
        case forallE dom body mt =>
          dsimp only
          cases hskip : mode.ioSkip mt.pw with
          | true =>
            simp only [↓reduceIte]
            exact inferSpineIOIFastLoopR_toExcept r fe depth body args n hn hlt i (i + 1) st₁
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [toCoreFnsI_infer]
            cases r.infer depth (args.uget i hi') st₁ with
            | err _ => rfl
            | ok ta st₂ =>
              dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
              rw [toCoreFnsI_defeq]
              cases r.defeq depth ta dom st₂ with
              | err _ => rfl
              | ok ok st₃ =>
                dsimp only [BRes.toExcept, Except.bind]
                cases ok with
                | false => rfl
                | true =>
                  exact inferSpineIOIFastLoopR_toExcept r fe depth body args n hn hlt i (i + 1) st₃
        all_goals rfl
    cases ty
    case forallE dom body mt =>
      dsimp only
      cases hskip : mode.ioSkip mt.pw with
      | true =>
        simp only [↓reduceIte]
        exact inferSpineIOIFastLoopR_toExcept r fe depth body args n hn hlt s (i + 1) st
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_infer]
        cases r.infer depth (args.uget i hi') st with
        | err _ => rfl
        | ok ta st₁ =>
          dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          rw [toCoreFnsI_defeq]
          cases r.defeq depth ta (if s == i then dom else instRevRangeSlow dom args s i) st₁ with
          | err _ => rfl
          | ok ok st₂ =>
            dsimp only [BRes.toExcept, Except.bind]
            cases ok with
            | false => rfl
            | true =>
              exact inferSpineIOIFastLoopR_toExcept r fe depth body args n hn hlt s (i + 1) st₂
    all_goals exact hnonpi _
  · rw [dite_eq_right hi, dite_eq_right hi]; rfl
termination_by args.size - i.toNat
decreasing_by
  all_goals omega

@[noinline, specialize mode md] def inferSpineIOOverflowR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md)) (st : CState md) : ERes md :=
  ERes.ofExcept (inferSpineIOI mode r.toCoreFnsI fe depth ty args 0 0 st)

@[inline, specialize mode md r] def inferSpineIOIFastR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (ty : Expr md) (args : @& Array (Expr md)) (st : CState md) : ERes md :=
  if hlt : args.size < USize.size then
    have hn : args.size.toUSize.toNat = args.size := by
      have hlt' := hlt; simp only [USize.size] at hlt'
      rw [USize.toNat_ofNat', Nat.mod_eq_of_lt hlt']
    inferSpineIOIFastLoopR mode r fe depth ty args args.size.toUSize hn hlt 0 0 st
  else
    inferSpineIOOverflowR mode r fe depth ty args st

private theorem inferSpineIOIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (ty : Expr md) (args : Array (Expr md)) (st : CState md) :
    (inferSpineIOIFastR mode r fe depth ty args st).toExcept =
      inferSpineIOIFast mode r.toCoreFnsI fe depth ty args st := by
  unfold inferSpineIOIFastR inferSpineIOIFast
  split
  · exact inferSpineIOIFastLoopR_toExcept mode r fe depth ty args _ _ _ 0 0 st
  · exact ERes.toExcept_ofExcept _

/-- Zero-intermediate-allocation tail-recursive twin of `inferLamsOutI`. -/
@[specialize mode md] def inferLamsOutIR (d : Nat) :
    List (InferLamEntry md) → Nat → Expr md → PropWhen → CState md → ERes md
  | [], _j, cur, _prevPw, st => .ok cur st
  | (tyo, mb) :: rest, j, cur, prevPw, st =>
    if mode.verifiedChecks && !(mb.pw == prevPw) then
      .err (.notImplemented "sort-annotation mismatch (lam-cod-chain)")
    else
      let tyAbs := Expr.abstractRangeC tyo d j
      let node := Expr.forallE tyAbs cur mb
      inferLamsOutIR d rest (j - 1) node mb.pw st

private theorem inferLamsOutIR_toExcept (d : Nat) :
    ∀ (stk : List (InferLamEntry md)) (j : Nat) (cur : Expr md) (prevPw : PropWhen) (st : CState md),
      (inferLamsOutIR mode d stk j cur prevPw st).toExcept =
        inferLamsOutI mode d stk j cur prevPw st
  | [], _, _, _, _ => rfl
  | (tyo, mb) :: rest, j, cur, prevPw, st => by
    unfold inferLamsOutIR inferLamsOutI
    by_cases h : (mode.verifiedChecks && !(mb.pw == prevPw)) = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
      exact inferLamsOutIR_toExcept d rest (j - 1) _ mb.pw st

/-- Single-allocation twin of `inferLamsLeafI`. -/
@[specialize mode md r] def inferLamsLeafIR (r : FastFns md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (InferLamEntry md)) (st : CState md) : ERes md :=
  let ob := Expr.instantiateRev t fvs
  match r.infer (d + k) ob st with
  | .err err => .err err
  | .ok bt st₁ =>
    let finish (st' : CState md) : ERes md :=
      let cur := Expr.abstractRangeC bt d k
      let prevPw :=
        match t with
        | .lam _ _ mbT => mbT.pw
        | _ =>
          match stk with
          | (_, mb₀) :: _ => mb₀.pw
          | [] => .never
      inferLamsOutIR mode d stk (k - 1) cur prevPw st'
    match t with
    | .lam .. => finish st₁
    | _ =>
      if mode.verifiedChecks then
        match r.inferIO (d + k) bt st₁ with
        | .err err => .err err
        | .ok btt st₂ =>
          match r.whnf (d + k) btt st₂ with
          | .err err => .err err
          | .ok (.sort vb) st₃ =>
            match stk with
            | (_, mb₀) :: _ =>
              if Level.zeronessOf vb == mb₀.pw then finish st₃
              else .err (.notImplemented "sort-annotation mismatch (lam-cod-leaf)")
            | [] => finish st₃
          | .ok wbtt _ =>
            .err (.invalid (Msg.withTerms "expected a sort" [("got", wbtt)]))
      else finish st₁

private theorem inferLamsLeafIR_toExcept (r : FastFns md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (InferLamEntry md)) (st : CState md) :
    (inferLamsLeafIR mode r d t k fvs stk st).toExcept =
      inferLamsLeafI mode r.toCoreFnsI d t k fvs stk st := by
  unfold inferLamsLeafIR inferLamsLeafI
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, instListRevM, abstractRangeM]
  rw [toCoreFnsI_infer]
  cases r.infer (d + k) (Expr.instantiateRev t fvs) st with
  | err _ => rfl
  | ok bt st₁ =>
    dsimp only [ERes.toExcept, Except.bind]
    let finish : CState md → ERes md := fun st' =>
      inferLamsOutIR mode d stk (k - 1) (Expr.abstractRangeC bt d k)
        (match stk with | (_, mb₀) :: _ => mb₀.pw | [] => .never) st'
    have hnonlam :
        ERes.toExcept (if mode.verifiedChecks then
            match r.inferIO (d + k) bt st₁ with
            | .err err => .err err
            | .ok btt st₂ =>
              match r.whnf (d + k) btt st₂ with
              | .err err => .err err
              | .ok (.sort vb) st₃ =>
                match stk with
                | (_, mb₀) :: _ =>
                  if Level.zeronessOf vb == mb₀.pw then finish st₃
                  else .err (.notImplemented "sort-annotation mismatch (lam-cod-leaf)")
                | [] => finish st₃
              | .ok wbtt _ =>
                .err (.invalid (Msg.withTerms "expected a sort" [("got", wbtt)]))
          else finish st₁) =
        ((if mode.verifiedChecks then
            StateT.bind (r.toCoreFnsI.inferIO (d + k) bt) fun btt =>
              StateT.bind (r.toCoreFnsI.whnf (d + k) btt) fun wbtt =>
                match wbtt with
                | .sort vb =>
                  match stk with
                  | (_, mb₀) :: _ =>
                    (StateT.pure (Level.zeronessOf vb)).bind fun pv =>
                      if pv == mb₀.pw then
                        (StateT.pure (Expr.abstractRangeC bt d k)).bind fun cur =>
                          (StateT.pure (match stk with | (_, mb₀) :: _ => mb₀.pw | [] => .never)).bind
                            fun prevPw => inferLamsOutI mode d stk (k - 1) cur prevPw
                      else
                        StateT.bind (throw (CheckError.notImplemented "sort-annotation mismatch (lam-cod-leaf)"))
                          fun (_ : PUnit) =>
                            (StateT.pure (Expr.abstractRangeC bt d k)).bind fun cur =>
                              (StateT.pure (match stk with | (_, mb₀) :: _ => mb₀.pw | [] => .never)).bind
                                fun prevPw => inferLamsOutI mode d stk (k - 1) cur prevPw
                  | [] =>
                    (StateT.pure (Expr.abstractRangeC bt d k)).bind fun cur =>
                      (StateT.pure (match stk with | (_, mb₀) :: _ => mb₀.pw | [] => .never)).bind
                        fun prevPw => inferLamsOutI mode d stk (k - 1) cur prevPw
                | _ =>
                  StateT.bind (throw (CheckError.invalid (Msg.withTerms "expected a sort" [("got", wbtt)])))
                    fun (_ : PUnit) =>
                      (StateT.pure (Expr.abstractRangeC bt d k)).bind fun cur =>
                        (StateT.pure (match stk with | (_, mb₀) :: _ => mb₀.pw | [] => .never)).bind
                          fun prevPw => inferLamsOutI mode d stk (k - 1) cur prevPw
          else
            (StateT.pure (Expr.abstractRangeC bt d k)).bind fun cur =>
              (StateT.pure (match stk with | (_, mb₀) :: _ => mb₀.pw | [] => .never)).bind
                fun prevPw => inferLamsOutI mode d stk (k - 1) cur prevPw) st₁) := by
      by_cases hv : mode.verifiedChecks = true
      · rw [ite_eq_left hv, ite_eq_left hv]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_inferIO]
        cases r.inferIO (d + k) bt st₁ with
        | err _ => rfl
        | ok btt st₂ =>
          dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          rw [toCoreFnsI_whnf]
          cases r.whnf (d + k) btt st₂ with
          | err _ => rfl
          | ok wbtt st₃ =>
            dsimp only [ERes.toExcept, Except.bind]
            cases wbtt with
            | sort vb =>
              cases stk with
              | nil => exact inferLamsOutIR_toExcept mode d [] (k - 1) _ .never st₃
              | cons hd tl =>
                rcases hd with ⟨ty₀, mb₀⟩
                dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                by_cases hp : (Level.zeronessOf vb == mb₀.pw) = true
                · rw [ite_eq_left hp, ite_eq_left hp]
                  exact inferLamsOutIR_toExcept mode d ((ty₀, mb₀) :: tl) (k - 1) _ mb₀.pw st₃
                · rw [ite_eq_right hp, ite_eq_right hp]; rfl
            | _ => rfl
      · rw [ite_eq_right hv, ite_eq_right hv]
        exact inferLamsOutIR_toExcept mode d stk (k - 1) _ _ st₁
    dsimp only [ERes.toExcept] at hnonlam
    cases t
    case lam ty body mbT =>
      dsimp only
      exact inferLamsOutIR_toExcept mode d stk (k - 1) _ mbT.pw st₁
    all_goals dsimp only; exact hnonlam

/-- Single-allocation twin of `inferLamsI`. -/
@[specialize mode md r] def inferLamsIR (r : FastFns md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → List (InferLamEntry md) → CState md → ERes md
  | fuel + 1, t, k, fvs, stk, st =>
    match t with
    | .lam ty body mb =>
      let tyo := Expr.instantiateRev ty fvs
      match r.infer (d + k) tyo st with
      | .err err => .err err
      | .ok tty st₁ =>
        match r.whnf (d + k) tty st₁ with
        | .err err => .err err
        | .ok (.sort _) st₂ =>
          let fv := Expr.fvar (d + k) tyo
          inferLamsIR r d fuel body (k + 1) (fvs.push fv) ((tyo, mb) :: stk) st₂
        | .ok wtty _ =>
          .err (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | _ => inferLamsLeafIR mode r d t k fvs stk st
  | 0, t, k, fvs, stk, st => inferLamsLeafIR mode r d t k fvs stk st

private theorem inferLamsIR_toExcept (r : FastFns md) (d : Nat) :
    ∀ (fuel : Nat) (t : Expr md) (k : Nat) (fvs : Array (Expr md))
      (stk : List (InferLamEntry md)) (st : CState md),
      (inferLamsIR mode r d fuel t k fvs stk st).toExcept =
        inferLamsI mode r.toCoreFnsI d fuel t k fvs stk st
  | 0, t, k, fvs, stk, st => inferLamsLeafIR_toExcept mode r d t k fvs stk st
  | fuel + 1, t, k, fvs, stk, st => by
    unfold inferLamsIR inferLamsI
    cases t
    case lam ty body mb =>
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, instListRevM]
      rw [toCoreFnsI_infer]
      cases r.infer (d + k) (Expr.instantiateRev ty fvs) st with
      | err _ => rfl
      | ok tty st₁ =>
        dsimp only [ERes.toExcept, Except.bind]
        rw [toCoreFnsI_whnf]
        cases r.whnf (d + k) tty st₁ with
        | err _ => rfl
        | ok wtty st₂ =>
          dsimp only [ERes.toExcept, Except.bind]
          cases wtty with
          | sort _ =>
            exact inferLamsIR_toExcept r d fuel body (k + 1) _ _ st₂
          | _ => rfl
    all_goals
      exact inferLamsLeafIR_toExcept mode r d _ k fvs stk st

/-- Zero-intermediate-allocation tail-recursive twin of `inferPisOutI` + `Expr.sort`. -/
@[specialize mode md] def inferPisOutIR :
    List (Level × PropWhen) → Level → PropWhen → CState md → ERes md
  | [], v, _pv, st => .ok (Expr.sort v) st
  | (u, pw) :: rest, v, pv, st =>
    if mode.verifiedChecks && !(pv == pw) then
      .err (.notImplemented "sort-annotation mismatch (forall-cod)")
    else
      let l := Level.imax u v
      match st.lvlIntern[l]? with
      | some l' =>
        let v' := if l' == l then l' else l
        inferPisOutIR rest v' pv st
      | none =>
        let mp := st.lvlIntern
        let st := { st with lvlIntern := {} }
        inferPisOutIR rest l pv { st with lvlIntern := mp.insert l l }

private theorem inferPisOutIR_toExcept :
    ∀ (stk : List (Level × PropWhen)) (v : Level) (pv : PropWhen) (st : CState md),
      (inferPisOutIR mode stk v pv st).toExcept =
        (inferPisOutI mode stk v pv >>= fun iv => pure (Expr.sort iv)) st
  | [], _, _, _ => rfl
  | (u, pw) :: rest, v, pv, st => by
    unfold inferPisOutIR inferPisOutI
    by_cases h : (mode.verifiedChecks && !(pv == pw)) = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
      dsimp only [bind, StateT.bind, pure, StateT.pure, internLM, modifyGet,
        MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind, Except.pure]
      cases st.lvlIntern[Level.imax u v]? with
      | none => exact inferPisOutIR_toExcept rest (Level.imax u v) pv _
      | some l' =>
        dsimp only
        by_cases hll : (l' == Level.imax u v) = true
        · rw [ite_eq_left hll, ite_eq_left hll]; exact inferPisOutIR_toExcept rest l' pv st
        · rw [ite_eq_right hll, ite_eq_right hll]; exact inferPisOutIR_toExcept rest (Level.imax u v) pv st

/-- Single-allocation twin of `inferPisLeafI`. -/
@[specialize mode md r] def inferPisLeafIR (r : FastFns md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (Level × PropWhen)) (st : CState md) : ERes md :=
  let ob := Expr.instantiateRev t fvs
  match r.infer (d + k) ob st with
  | .err err => .err err
  | .ok bt st₁ =>
    match r.whnf (d + k) bt st₁ with
    | .err err => .err err
    | .ok (.sort v) st₂ => inferPisOutIR mode stk v (Level.zeronessOf v) st₂
    | .ok wbt _ => .err (.invalid (Msg.withTerms "expected a sort" [("got", wbt)]))

private theorem inferPisLeafIR_toExcept (r : FastFns md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (Level × PropWhen)) (st : CState md) :
    (inferPisLeafIR mode r d t k fvs stk st).toExcept =
      inferPisLeafI mode r.toCoreFnsI d t k fvs stk st := by
  unfold inferPisLeafIR inferPisLeafI
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, instListRevM]
  rw [toCoreFnsI_infer]
  cases r.infer (d + k) (Expr.instantiateRev t fvs) st with
  | err _ => rfl
  | ok bt st₁ =>
    dsimp only [ERes.toExcept, Except.bind]
    rw [toCoreFnsI_whnf]
    cases r.whnf (d + k) bt st₁ with
    | err _ => rfl
    | ok wbt st₂ =>
      dsimp only [ERes.toExcept, Except.bind]
      cases wbt with
      | sort v => exact inferPisOutIR_toExcept mode stk v (Level.zeronessOf v) st₂
      | _ => rfl

/-- Single-allocation twin of `inferPisI`. -/
@[specialize mode md r] def inferPisIR (r : FastFns md) (d : Nat) :
    Nat → Expr md → Nat → Array (Expr md) → List (Level × PropWhen) → CState md → ERes md
  | fuel + 1, t, k, fvs, stk, st =>
    match t with
    | .forallE ty body mb =>
      let tyo := Expr.instantiateRev ty fvs
      match r.infer (d + k) tyo st with
      | .err err => .err err
      | .ok tty st₁ =>
        match r.whnf (d + k) tty st₁ with
        | .err err => .err err
        | .ok (.sort u) st₂ =>
          let fv := Expr.fvar (d + k) tyo
          inferPisIR r d fuel body (k + 1) (fvs.push fv) ((u, mb.pw) :: stk) st₂
        | .ok wtty _ =>
          .err (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
    | _ => inferPisLeafIR mode r d t k fvs stk st
  | 0, t, k, fvs, stk, st => inferPisLeafIR mode r d t k fvs stk st

private theorem inferPisIR_toExcept (r : FastFns md) (d : Nat) :
    ∀ (fuel : Nat) (t : Expr md) (k : Nat) (fvs : Array (Expr md))
      (stk : List (Level × PropWhen)) (st : CState md),
      (inferPisIR mode r d fuel t k fvs stk st).toExcept =
        inferPisI mode r.toCoreFnsI d fuel t k fvs stk st
  | 0, t, k, fvs, stk, st => inferPisLeafIR_toExcept mode r d t k fvs stk st
  | fuel + 1, t, k, fvs, stk, st => by
    unfold inferPisIR inferPisI
    cases t
    case forallE ty body mb =>
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, instListRevM]
      rw [toCoreFnsI_infer]
      cases r.infer (d + k) (Expr.instantiateRev ty fvs) st with
      | err _ => rfl
      | ok tty st₁ =>
        dsimp only [ERes.toExcept, Except.bind]
        rw [toCoreFnsI_whnf]
        cases r.whnf (d + k) tty st₁ with
        | err _ => rfl
        | ok wtty st₂ =>
          dsimp only [ERes.toExcept, Except.bind]
          cases wtty with
          | sort u => exact inferPisIR_toExcept r d fuel body (k + 1) _ _ st₂
          | _ => rfl
    all_goals exact inferPisLeafIR_toExcept mode r d _ k fvs stk st

/-- Single-allocation `.proj` inference helper shared by `inferBodyIFastR` and
`inferBodyIOIFastR` (zero-`Option` CPS `FEnv.withFind?`, zero `ProjEntry` alloc,
direct `Expr.getAppArgsArr`). -/
@[specialize md r] def inferProjIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) (pe : Expr md) (st : CState md) : ERes md :=
  match r.infer depth pe st with
  | .err err => .err err
  | .ok tpe st₁ =>
    match r.whnf depth tpe st₁ with
    | .err err => .err err
    | .ok te st₂ =>
      match Expr.getAppFn te with
      | .const T us =>
        if T == sn then
          fe.withFind? (projTableName T)
            (fun _ => .err (.notImplemented "projection without a native entry"))
            (fun ci =>
              match ci with
              | .projInfo tbl =>
                if decide (i < tbl.numFields) && Expr.appSpineLen te 0 == tbl.numParams &&
                    sameLen us tbl.levelParams then
                  if Level.isZero tbl.structSort &&
                      !Level.isZero (Level.subst tbl.levelParams us (tbl.guards.getD i .zero)) then
                    .err (.invalid "projection from a propositional structure must be a proposition")
                  else
                    .ok (Expr.instantiateRev
                      (Expr.instLevelParams tbl.levelParams us (tbl.bodies.getD i default))
                      ((Expr.getAppArgsArr te).push pe) 0) st₂
                else .err (.notImplemented "projection without a native entry")
              | _ => .err (.notImplemented "projection without a native entry"))
        else .err (.notImplemented "projection without a native entry")
      | _ => .err (.notImplemented "projection without a native entry")

private theorem inferProjIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) (pe : Expr md) (st : CState md) :
    (inferProjIR r fe depth sn i pe st).toExcept =
      inferBodyI mode r.toCoreFnsI fe depth (.proj sn i pe) st := by
  unfold inferProjIR inferBodyI
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  rw [toCoreFnsI_infer]
  cases r.infer depth pe st with
  | err _ => rfl
  | ok tpe st₁ =>
    dsimp only [ERes.toExcept, Except.bind]
    rw [toCoreFnsI_whnf]
    cases r.whnf depth tpe st₁ with
    | err _ => rfl
    | ok te st₂ =>
      dsimp only [ERes.toExcept, Except.bind]
      cases Expr.getAppFn te with
      | const T us =>
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        by_cases hT : (T == sn) = true
        · rw [ite_eq_left hT, FEnv.withFind?_eq]
          have hTeq : T = sn := beq_iff_eq.mp hT
          unfold FEnv.findProj?
          cases fe.find? (projTableName T) with
          | none => rfl
          | some ci =>
            cases ci with
            | projInfo tbl =>
              dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
              by_cases hi : i < tbl.numFields
              · rw [ite_eq_left hi]
                dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
                  ProjTable.entry, ProjEntry.typeAtI]
                have hlenEq : (Expr.getAppArgsC te).length = Expr.appSpineLen te 0 := by
                  rw [Expr.getAppArgsC, ← appSpineLen_eq_getAppArgsAccC_len te [], List.length_nil]
                have hcond :
                    (decide (i < tbl.numFields) && Expr.appSpineLen te 0 == tbl.numParams &&
                      sameLen us tbl.levelParams) = true ↔
                    (T = sn ∧ (Expr.getAppArgsC te).length = tbl.numParams ∧
                      us.length = tbl.levelParams.length) := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, sameLen_eq, hlenEq,
                    hi, hTeq, true_and]
                by_cases hc :
                    (T = sn ∧ (Expr.getAppArgsC te).length = tbl.numParams ∧
                      us.length = tbl.levelParams.length)
                · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
                  cases hz1 : Level.isZero tbl.structSort with
                  | false =>
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                      getAppArgsArr_eq_toArray_getAppArgsC]; rfl
                  | true =>
                    cases hz2 : Level.isZero (Level.subst tbl.levelParams us (tbl.guards.getD i .zero)) with
                    | true =>
                      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                        getAppArgsArr_eq_toArray_getAppArgsC]; rfl
                    | false =>
                      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]; rfl
                · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]; rfl
              · rw [ite_eq_right hi]
                have hdec : decide (i < tbl.numFields) = false := decide_eq_false hi
                simp only [hdec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
            | _ => rfl
        · rw [ite_eq_right hT]
          have hTne : T ≠ sn := fun h => hT (beq_iff_eq.mpr h)
          cases fe.findProj? T i with
          | none => rfl
          | some entry =>
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [ite_eq_right (fun h => hTne h.1)]; rfl
      | _ => rfl

/-- Single-allocation twin of `inferBodyIFast` (ZERO `r.toCoreFnsI` calls!). -/
@[specialize mode md r] def inferBodyIFastR (r : FastFns md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) (st : CState md) : ERes md :=
  match e with
  | .const n us =>
    fe.withFind? n (fun _ => .err (unknownConstError n)) fun ci =>
      if ci.isTowerEntry then
        .err (.invalid msg!"projection table entry used as a constant {n}")
      else
        let cv := ci.toConstantVal
        if sameLen us cv.levelParams then
          constTyAtWithMR n cv us st
        else
          .err (.invalid msg!"incorrect number of universe levels for {n}")
  | .lit (.natVal _) =>
    if natOk then .ok (Expr.const natName []) st
    else .err (.invalid "Nat literal without the Nat basis declarations")
  | .lit (.strVal _) =>
    if strOk then .ok (Expr.const stringName []) st
    else .err (.notImplemented "string literals before the String support declarations")
  | .app f a =>
    match f with
    | .app _ _ =>
      let h := Expr.getAppFn f
      let args := Expr.getAppArgsArr e
      match r.infer depth h st with
      | .err err => .err err
      | .ok tf st₁ => inferSpineIFastR r fe depth tf args st₁
    | _ =>
      match r.infer depth f st with
      | .err err => .err err
      | .ok tf st₁ =>
        match tf with
        | .forallE dom body _ =>
          match r.infer depth a st₁ with
          | .err err => .err err
          | .ok ta st₂ =>
            match r.defeq depth ta dom st₂ with
            | .err err => .err err
            | .ok true st₃ => .ok (Expr.instantiate1C body a 0) st₃
            | .ok false _ =>
              .err (.invalid (Msg.withTerms "application type mismatch"
                [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        | _ =>
          match r.whnf depth tf st₁ with
          | .err err => .err err
          | .ok w st₂ =>
            match w with
            | .forallE dom body _ =>
              match r.infer depth a st₂ with
              | .err err => .err err
              | .ok ta st₃ =>
                match r.defeq depth ta dom st₃ with
                | .err err => .err err
                | .ok true st₄ => .ok (Expr.instantiate1C body a 0) st₄
                | .ok false _ =>
                  .err (.invalid (Msg.withTerms "application type mismatch"
                    [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
            | _ =>
              .err (.invalid (Msg.withTerms "function expected"
                [("argument", a), ("function has type", w)]))
  | .sort u => .ok (Expr.sort (.succ u)) st
  | .fvar idx ty =>
    if idx < depth then .ok ty st
    else .err (.invalid "free variable out of scope")
  | .forallE ty body mb =>
    withChainERes depth e <|
      match r.infer depth ty st with
      | .err err => .err err
      | .ok tty st₁ =>
        match r.whnf depth tty st₁ with
        | .err err => .err err
        | .ok (.sort u) st₂ =>
          let fv := Expr.fvar depth ty
          let fuel := peelFuelTo true st₂.inferC peelFuel body 0
          inferPisIR mode r depth fuel body 1 #[fv] [(u, mb.pw)] st₂
        | .ok wtty _ =>
          .err (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
  | .lam ty body mb =>
    withChainERes depth e <|
      match r.infer depth ty st with
      | .err err => .err err
      | .ok tty st₁ =>
        match r.whnf depth tty st₁ with
        | .err err => .err err
        | .ok (.sort _) st₂ =>
          let fv := Expr.fvar depth ty
          let fuel := peelFuelTo false st₂.inferC peelFuel body 0
          inferLamsIR mode r depth fuel body 1 #[fv] [(ty, mb)] st₂
        | .ok wtty _ =>
          .err (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
  | .proj sn i pe => inferProjIR r fe depth sn i pe st
  | .letE _ _ _ _ => .err (.internal "inferType: `let` in an annotated expression")
  | .bvar _ => .err (.notImplemented "inferType beyond the supported fragment")

private theorem inferBodyIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) (st : CState md) :
    (inferBodyIFastR mode r fe natOk strOk depth e st).toExcept =
      inferBodyIFast mode r.toCoreFnsI fe natOk strOk depth e st := by
  cases e with
  | const n us =>
    unfold inferBodyIFastR inferBodyIFast
    dsimp only
    rw [FEnv.withFind?_eq]
    cases fe.find? n with
    | none => rfl
    | some ci =>
      dsimp only
      cases ci.isTowerEntry with
      | true => rfl
      | false =>
        cases sameLen us ci.toConstantVal.levelParams with
        | false => rfl
        | true => exact constTyAtWithMR_toExcept n ci.toConstantVal us st
  | lit l =>
    cases l <;> (unfold inferBodyIFastR inferBodyIFast; dsimp only; split <;> rfl)
  | sort u => rfl
  | fvar idx ty =>
    unfold inferBodyIFastR inferBodyIFast inferBodyI
    dsimp only
    split <;> rfl
  | letE _ _ _ _ | bvar _ => rfl
  | proj sn i pe =>
    unfold inferBodyIFastR inferBodyIFast
    exact inferProjIR_toExcept mode r fe depth sn i pe st
  | forallE ty body mb =>
    unfold inferBodyIFastR inferBodyIFast inferBodyI
    rw [withChainERes_toExcept]
    dsimp only [withChain, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
      peelFuelToM, get, getThe, MonadState.get, MonadStateOf.get, StateT.get]
    rw [toCoreFnsI_infer]
    cases r.infer depth ty st with
    | err _ => rfl
    | ok tty st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      rw [toCoreFnsI_whnf]
      cases r.whnf depth tty st₁ with
      | err _ => rfl
      | ok wtty st₂ =>
        dsimp only [ERes.toExcept, Except.bind]
        cases wtty with
        | sort u =>
          exact inferPisIR_toExcept mode r depth (peelFuelTo true st₂.inferC peelFuel body 0)
            body 1 #[Expr.fvar depth ty] [(u, mb.pw)] st₂
        | _ => rfl
  | lam ty body mb =>
    unfold inferBodyIFastR inferBodyIFast inferBodyI
    rw [withChainERes_toExcept]
    dsimp only [withChain, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
      peelFuelToM, get, getThe, MonadState.get, MonadStateOf.get, StateT.get]
    rw [toCoreFnsI_infer]
    cases r.infer depth ty st with
    | err _ => rfl
    | ok tty st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      rw [toCoreFnsI_whnf]
      cases r.whnf depth tty st₁ with
      | err _ => rfl
      | ok wtty st₂ =>
        dsimp only [ERes.toExcept, Except.bind]
        cases wtty with
        | sort _ =>
          exact inferLamsIR_toExcept mode r depth (peelFuelTo false st₂.inferC peelFuel body 0)
            body 1 #[Expr.fvar depth ty] [(ty, mb)] st₂
        | _ => rfl
  | app f a =>
    have h1arg : ∀ (f' : Expr md),
        ERes.toExcept (match r.infer depth f' st with
        | .err err => .err err
        | .ok tf st₁ =>
          match tf with
          | .forallE dom body _ =>
            match r.infer depth a st₁ with
            | .err err => .err err
            | .ok ta st₂ =>
              match r.defeq depth ta dom st₂ with
              | .err err => .err err
              | .ok true st₃ => .ok (Expr.instantiate1C body a 0) st₃
              | .ok false _ =>
                .err (.invalid (Msg.withTerms "application type mismatch"
                  [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
          | _ =>
            match r.whnf depth tf st₁ with
            | .err err => .err err
            | .ok w st₂ =>
              match w with
              | .forallE dom body _ =>
                match r.infer depth a st₂ with
                | .err err => .err err
                | .ok ta st₃ =>
                  match r.defeq depth ta dom st₃ with
                  | .err err => .err err
                  | .ok true st₄ => .ok (Expr.instantiate1C body a 0) st₄
                  | .ok false _ =>
                    .err (.invalid (Msg.withTerms "application type mismatch"
                      [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
              | _ =>
                .err (.invalid (Msg.withTerms "function expected"
                  [("argument", a), ("function has type", w)]))) =
        (do
          let tf ← r.toCoreFnsI.infer depth f'
          match tf with
          | .forallE dom body _ => do
            let ta ← r.toCoreFnsI.infer depth a
            unless ← r.toCoreFnsI.defeq depth ta dom do
              throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
            pure (Expr.instantiate1C body a 0)
          | _ => do
            let w ← r.toCoreFnsI.whnf depth tf
            match w with
            | .forallE dom body _ => do
              let ta ← r.toCoreFnsI.infer depth a
              unless ← r.toCoreFnsI.defeq depth ta dom do
                throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                  [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
              pure (Expr.instantiate1C body a 0)
            | _ => throw (CheckError.invalid (Msg.withTerms "function expected"
              [("argument", a), ("function has type", w)]))) st := by
      intro f'
      dsimp only [bind, StateT.bind, pure, StateT.pure]
      rw [toCoreFnsI_infer]
      cases r.infer depth f' st with
      | err _ => rfl
      | ok tf st₁ =>
        dsimp only [ERes.toExcept, Except.bind]
        have hnonpi : ∀ (tf' : Expr md),
            ERes.toExcept (match r.whnf depth tf' st₁ with
            | .err err => .err err
            | .ok w st₂ =>
              match w with
              | .forallE dom body _ =>
                match r.infer depth a st₂ with
                | .err err => .err err
                | .ok ta st₃ =>
                  match r.defeq depth ta dom st₃ with
                  | .err err => .err err
                  | .ok true st₄ => .ok (Expr.instantiate1C body a 0) st₄
                  | .ok false _ =>
                    .err (.invalid (Msg.withTerms "application type mismatch"
                      [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
              | _ =>
                .err (.invalid (Msg.withTerms "function expected"
                  [("argument", a), ("function has type", w)]))) =
            (do
              let w ← r.toCoreFnsI.whnf depth tf'
              match w with
              | .forallE dom body _ => do
                let ta ← r.toCoreFnsI.infer depth a
                unless ← r.toCoreFnsI.defeq depth ta dom do
                  throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                    [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
                pure (Expr.instantiate1C body a 0)
              | _ => throw (CheckError.invalid (Msg.withTerms "function expected"
                [("argument", a), ("function has type", w)]))) st₁ := by
          intro tf'
          dsimp only [bind, StateT.bind, pure, StateT.pure]
          rw [toCoreFnsI_whnf]
          cases r.whnf depth tf' st₁ with
          | err _ => rfl
          | ok w st₂ =>
            dsimp only [ERes.toExcept, Except.bind]
            cases w
            case forallE dom body mt =>
              dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
              rw [toCoreFnsI_infer]
              cases r.infer depth a st₂ with
              | err _ => rfl
              | ok ta st₃ =>
                dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                rw [toCoreFnsI_defeq]
                cases r.defeq depth ta dom st₃ with
                | err _ => rfl
                | ok ok st₄ => cases ok <;> rfl
            all_goals rfl
        cases tf
        case forallE dom body mt =>
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
          rw [toCoreFnsI_infer]
          cases r.infer depth a st₁ with
          | err _ => rfl
          | ok ta st₂ =>
            dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            rw [toCoreFnsI_defeq]
            cases r.defeq depth ta dom st₂ with
            | err _ => rfl
            | ok ok st₃ => cases ok <;> rfl
        all_goals exact hnonpi _
    cases f
    case app f' a' =>
      unfold inferBodyIFastR inferBodyIFast
      dsimp only [bind, StateT.bind]
      rw [toCoreFnsI_infer]
      cases r.infer depth (Expr.getAppFn (.app f' a')) st with
      | err _ => rfl
      | ok tf st₁ =>
        exact inferSpineIFastR_toExcept r fe depth tf _ st₁
    all_goals exact h1arg _

/-- Single-allocation twin of `inferBodyIOIFast` (ZERO `r.toCoreFnsI` calls!). -/
@[specialize mode md r] def inferBodyIOIFastR (r : FastFns md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) (st : CState md) : ERes md :=
  match e with
  | .app f a =>
    match f with
    | .app _ _ =>
      let h := Expr.getAppFn f
      let args := Expr.getAppArgsArr e
      match r.infer depth h st with
      | .err err => .err err
      | .ok tf st₁ => inferSpineIOIFastR mode r fe depth tf args st₁
    | _ =>
      match r.infer depth f st with
      | .err err => .err err
      | .ok tf st₁ =>
        match tf with
        | .forallE dom body mt =>
          if mode.ioSkip mt.pw then .ok (Expr.instantiate1C body a 0) st₁
          else
            match r.infer depth a st₁ with
            | .err err => .err err
            | .ok ta st₂ =>
              match r.defeq depth ta dom st₂ with
              | .err err => .err err
              | .ok true st₃ => .ok (Expr.instantiate1C body a 0) st₃
              | .ok false _ =>
                .err (.invalid (Msg.withTerms "application type mismatch"
                  [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
        | _ =>
          match r.whnf depth tf st₁ with
          | .err err => .err err
          | .ok w st₂ =>
            match w with
            | .forallE dom body mt =>
              if mode.ioSkip mt.pw then .ok (Expr.instantiate1C body a 0) st₂
              else
                match r.infer depth a st₂ with
                | .err err => .err err
                | .ok ta st₃ =>
                  match r.defeq depth ta dom st₃ with
                  | .err err => .err err
                  | .ok true st₄ => .ok (Expr.instantiate1C body a 0) st₄
                  | .ok false _ =>
                    .err (.invalid (Msg.withTerms "application type mismatch"
                      [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
            | _ =>
              .err (.invalid (Msg.withTerms "function expected"
                [("argument", a), ("function has type", w)]))
  | .const n us =>
    fe.withFind? n (fun _ => .err (unknownConstError n)) fun ci =>
      if ci.isTowerEntry then
        .err (.invalid msg!"projection table entry used as a constant {n}")
      else
        let cv := ci.toConstantVal
        if sameLen us cv.levelParams then
          constTyAtWithMR n cv us st
        else
          .err (.invalid msg!"incorrect number of universe levels for {n}")
  | .lit (.natVal _) =>
    if natOk then .ok (Expr.const natName []) st
    else .err (.invalid "Nat literal without the Nat basis declarations")
  | .lit (.strVal _) =>
    if strOk then .ok (Expr.const stringName []) st
    else .err (.notImplemented "string literals before the String support declarations")
  | .forallE ty body mb =>
    withChainERes depth e <|
      match r.infer depth ty st with
      | .err err => .err err
      | .ok tty st₁ =>
        match r.whnf depth tty st₁ with
        | .err err => .err err
        | .ok (.sort u) st₂ =>
          let fv := Expr.fvar depth ty
          let ob := Expr.instantiate1C body fv 0
          match r.infer (depth + 1) ob st₂ with
          | .err err => .err err
          | .ok bt st₃ =>
            match r.whnf (depth + 1) bt st₃ with
            | .err err => .err err
            | .ok (.sort v) st₄ =>
              if mode.verifiedChecks && !(Level.zeronessOf v == mb.pw) then
                .err (.notImplemented "sort-annotation mismatch (forall-cod)")
              else
                let l := Level.imax u v
                match st₄.lvlIntern[l]? with
                | some l' =>
                  let iu := if l' == l then l' else l
                  .ok (Expr.sort iu) st₄
                | none =>
                  let mp := st₄.lvlIntern
                  let st₄ := { st₄ with lvlIntern := {} }
                  .ok (Expr.sort l) { st₄ with lvlIntern := mp.insert l l }
            | .ok wbt _ =>
              .err (.invalid (Msg.withTerms "expected a sort" [("got", wbt)]))
        | .ok wtty _ =>
          .err (.invalid (Msg.withTerms "expected a sort" [("got", wtty)]))
  | .lam ty body mb =>
    withChainERes depth e <|
      let fv := Expr.fvar depth ty
      let ob := Expr.instantiate1C body fv 0
      match r.infer (depth + 1) ob st with
      | .err err => .err err
      | .ok bt st₁ =>
        if mode.verifiedChecks then
          match body.lamPw with
          | some pwI =>
            if mb.pw == pwI then
              .ok (Expr.forallE ty (Expr.abstract1C bt depth) mb) st₁
            else .err (.notImplemented "sort-annotation mismatch (lam-cod-chain)")
          | none =>
            match r.infer (depth + 1) bt st₁ with
            | .err err => .err err
            | .ok btt st₂ =>
              match r.whnf (depth + 1) btt st₂ with
              | .err err => .err err
              | .ok (.sort vb) st₃ =>
                if Level.zeronessOf vb == mb.pw then
                  .ok (Expr.forallE ty (Expr.abstract1C bt depth) mb) st₃
                else .err (.notImplemented "sort-annotation mismatch (lam-cod-leaf)")
              | .ok wbtt _ =>
                .err (.invalid (Msg.withTerms "expected a sort" [("got", wbtt)]))
        else .ok (Expr.forallE ty (Expr.abstract1C bt depth) mb) st₁
  | .sort u => .ok (Expr.sort (.succ u)) st
  | .fvar idx ty =>
    if idx < depth then .ok ty st
    else .err (.invalid "free variable out of scope")
  | .proj sn i pe => inferProjIR r fe depth sn i pe st
  | .letE _ _ _ _ => .err (.internal "inferType: `let` in an annotated expression")
  | .bvar _ => .err (.notImplemented "inferType beyond the supported fragment")

private theorem inferBodyIOIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) (st : CState md) :
    (inferBodyIOIFastR mode r fe natOk strOk depth e st).toExcept =
      inferBodyIOIFast mode r.toCoreFnsI fe natOk strOk depth e st := by
  cases e with
  | const n us =>
    unfold inferBodyIOIFastR inferBodyIOIFast
    dsimp only
    rw [FEnv.withFind?_eq]
    cases fe.find? n with
    | none => rfl
    | some ci =>
      dsimp only
      cases ci.isTowerEntry with
      | true => rfl
      | false =>
        cases sameLen us ci.toConstantVal.levelParams with
        | false => rfl
        | true => exact constTyAtWithMR_toExcept n ci.toConstantVal us st
  | lit l =>
    cases l <;> (unfold inferBodyIOIFastR inferBodyIOIFast; dsimp only; split <;> rfl)
  | sort u => rfl
  | fvar idx ty =>
    unfold inferBodyIOIFastR inferBodyIOIFast inferBodyIOI inferBodyI
    dsimp only
    split <;> rfl
  | letE _ _ _ _ | bvar _ => rfl
  | proj sn i pe =>
    unfold inferBodyIOIFastR inferBodyIOIFast inferBodyIOI
    exact inferProjIR_toExcept mode r fe depth sn i pe st
  | forallE ty body mb =>
    unfold inferBodyIOIFastR inferBodyIOIFast inferBodyIOI
    rw [withChainERes_toExcept]
    dsimp only [withChain, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
      inst1M, ensureSortI, internLM, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet]
    rw [toCoreFnsI_infer]
    cases r.infer depth ty st with
    | err _ => rfl
    | ok tty st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      rw [toCoreFnsI_whnf]
      cases r.whnf depth tty st₁ with
      | err _ => rfl
      | ok wtty st₂ =>
        dsimp only [ERes.toExcept, Except.bind]
        cases wtty with
        | sort u =>
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, inst1M, ensureSortI]
          rw [toCoreFnsI_infer]
          cases r.infer (depth + 1) (Expr.instantiate1C body (Expr.fvar depth ty) 0) st₂ with
          | err _ => rfl
          | ok bt st₃ =>
            dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure, ensureSortI]
            rw [toCoreFnsI_whnf]
            cases r.whnf (depth + 1) bt st₃ with
            | err _ => rfl
            | ok wbt st₄ =>
              dsimp only [ERes.toExcept, Except.bind]
              cases wbt with
              | sort v =>
                dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
                  internLM, modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
                cases hv : mode.verifiedChecks with
                | false =>
                  dsimp only [Bool.and]
                  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
                  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
                    StateT.modifyGet]
                  cases st₄.lvlIntern[Level.imax u v]? with
                  | none => rfl
                  | some l' =>
                    dsimp only
                    by_cases hll : (l' == Level.imax u v) = true
                    · rw [ite_eq_left hll, ite_eq_left hll]
                    · rw [ite_eq_right hll, ite_eq_right hll]
                | true =>
                  cases hp : (Level.zeronessOf v == mb.pw) with
                  | false =>
                    dsimp only [Bool.not, Bool.and]
                    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; rfl
                  | true =>
                    dsimp only [Bool.not, Bool.and]
                    rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ite_eq_left rfl]
                    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
                      StateT.modifyGet]
                    cases st₄.lvlIntern[Level.imax u v]? with
                    | none => rfl
                    | some l' =>
                      dsimp only
                      by_cases hll : (l' == Level.imax u v) = true
                      · rw [ite_eq_left hll, ite_eq_left hll]
                      · rw [ite_eq_right hll, ite_eq_right hll]
              | _ => rfl
        | _ => rfl
  | lam ty body mb =>
    unfold inferBodyIOIFastR inferBodyIOIFast inferBodyIOI
    rw [withChainERes_toExcept]
    dsimp only [withChain, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
      inst1M, ensureSortI, abstract1M]
    rw [toCoreFnsI_infer]
    cases r.infer (depth + 1) (Expr.instantiate1C body (Expr.fvar depth ty) 0) st with
    | err _ => rfl
    | ok bt st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      cases hv : mode.verifiedChecks with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl]
        cases body.lamPw with
        | some pwI =>
          dsimp only
          by_cases hp : (mb.pw == pwI) = true
          · rw [ite_eq_left hp, ite_eq_left hp]; rfl
          · rw [ite_eq_right hp, ite_eq_right hp]; rfl
        | none =>
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
          rw [toCoreFnsI_infer]
          cases r.infer (depth + 1) bt st₁ with
          | err _ => rfl
          | ok btt st₂ =>
            dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            rw [toCoreFnsI_whnf]
            cases r.whnf (depth + 1) btt st₂ with
            | err _ => rfl
            | ok wbtt st₃ =>
              dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure, Except.pure]
              cases wbtt with
              | sort vb =>
                dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                by_cases hp : (Level.zeronessOf vb == mb.pw) = true
                · rw [ite_eq_left hp, ite_eq_left hp]; rfl
                · rw [ite_eq_right hp, ite_eq_right hp]; rfl
              | _ => rfl
  | app f a =>
    have h1arg : ∀ (f' : Expr md),
        ERes.toExcept (match r.infer depth f' st with
        | .err err => .err err
        | .ok tf st₁ =>
          match tf with
          | .forallE dom body mt =>
            if mode.ioSkip mt.pw then .ok (Expr.instantiate1C body a 0) st₁
            else
              match r.infer depth a st₁ with
              | .err err => .err err
              | .ok ta st₂ =>
                match r.defeq depth ta dom st₂ with
                | .err err => .err err
                | .ok true st₃ => .ok (Expr.instantiate1C body a 0) st₃
                | .ok false _ =>
                  .err (.invalid (Msg.withTerms "application type mismatch"
                    [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
          | _ =>
            match r.whnf depth tf st₁ with
            | .err err => .err err
            | .ok w st₂ =>
              match w with
              | .forallE dom body mt =>
                if mode.ioSkip mt.pw then .ok (Expr.instantiate1C body a 0) st₂
                else
                  match r.infer depth a st₂ with
                  | .err err => .err err
                  | .ok ta st₃ =>
                    match r.defeq depth ta dom st₃ with
                    | .err err => .err err
                    | .ok true st₄ => .ok (Expr.instantiate1C body a 0) st₄
                    | .ok false _ =>
                      .err (.invalid (Msg.withTerms "application type mismatch"
                        [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
              | _ =>
                .err (.invalid (Msg.withTerms "function expected"
                  [("argument", a), ("function has type", w)]))) =
        (do
          let tf ← r.toCoreFnsI.infer depth f'
          match tf with
          | .forallE dom body mt => do
            unless mode.ioSkip mt.pw do
              let ta ← r.toCoreFnsI.infer depth a
              unless ← r.toCoreFnsI.defeq depth ta dom do
                throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                  [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
            pure (Expr.instantiate1C body a 0)
          | _ => do
            let w ← r.toCoreFnsI.whnf depth tf
            match w with
            | .forallE dom body mt => do
              unless mode.ioSkip mt.pw do
                let ta ← r.toCoreFnsI.infer depth a
                unless ← r.toCoreFnsI.defeq depth ta dom do
                  throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                    [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
              pure (Expr.instantiate1C body a 0)
            | _ => throw (CheckError.invalid (Msg.withTerms "function expected"
              [("argument", a), ("function has type", w)]))) st := by
      intro f'
      dsimp only [bind, StateT.bind, pure, StateT.pure]
      rw [toCoreFnsI_infer]
      cases r.infer depth f' st with
      | err _ => rfl
      | ok tf st₁ =>
        dsimp only [ERes.toExcept, Except.bind]
        have hnonpi : ∀ (tf' : Expr md),
            ERes.toExcept (match r.whnf depth tf' st₁ with
            | .err err => .err err
            | .ok w st₂ =>
              match w with
              | .forallE dom body mt =>
                if mode.ioSkip mt.pw then .ok (Expr.instantiate1C body a 0) st₂
                else
                  match r.infer depth a st₂ with
                  | .err err => .err err
                  | .ok ta st₃ =>
                    match r.defeq depth ta dom st₃ with
                    | .err err => .err err
                    | .ok true st₄ => .ok (Expr.instantiate1C body a 0) st₄
                    | .ok false _ =>
                      .err (.invalid (Msg.withTerms "application type mismatch"
                        [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
              | _ =>
                .err (.invalid (Msg.withTerms "function expected"
                  [("argument", a), ("function has type", w)]))) =
            (do
              let w ← r.toCoreFnsI.whnf depth tf'
              match w with
              | .forallE dom body mt => do
                unless mode.ioSkip mt.pw do
                  let ta ← r.toCoreFnsI.infer depth a
                  unless ← r.toCoreFnsI.defeq depth ta dom do
                    throw (CheckError.invalid (Msg.withTerms "application type mismatch"
                      [("argument", a), ("argument has type", ta), ("but is expected to have type", dom)]))
                pure (Expr.instantiate1C body a 0)
              | _ => throw (CheckError.invalid (Msg.withTerms "function expected"
                [("argument", a), ("function has type", w)]))) st₁ := by
          intro tf'
          dsimp only [bind, StateT.bind, pure, StateT.pure]
          rw [toCoreFnsI_whnf]
          cases r.whnf depth tf' st₁ with
          | err _ => rfl
          | ok w st₂ =>
            dsimp only [ERes.toExcept, Except.bind]
            cases w
            case forallE dom body mt =>
              dsimp only
              cases hskip : mode.ioSkip mt.pw with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                rw [toCoreFnsI_infer]
                cases r.infer depth a st₂ with
                | err _ => rfl
                | ok ta st₃ =>
                  dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                  rw [toCoreFnsI_defeq]
                  cases r.defeq depth ta dom st₃ with
                  | err _ => rfl
                  | ok ok st₄ => cases ok <;> rfl
            all_goals rfl
        cases tf
        case forallE dom body mt =>
          dsimp only
          cases hskip : mode.ioSkip mt.pw with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [toCoreFnsI_infer]
            cases r.infer depth a st₁ with
            | err _ => rfl
            | ok ta st₂ =>
              dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
              rw [toCoreFnsI_defeq]
              cases r.defeq depth ta dom st₂ with
              | err _ => rfl
              | ok ok st₃ => cases ok <;> rfl
        all_goals exact hnonpi _
    cases f
    case app f' a' =>
      unfold inferBodyIOIFastR inferBodyIOIFast
      dsimp only [bind, StateT.bind]
      rw [toCoreFnsI_infer]
      cases r.infer depth (Expr.getAppFn (.app f' a')) st with
      | err _ => rfl
      | ok tf st₁ =>
        exact inferSpineIOIFastR_toExcept mode r fe depth tf _ st₁
    all_goals exact h1arg _

/-! ### Stage D: Single-allocation `defeq` hot path -/

/-- Single-allocation twin of `defeqBindersI`. -/
@[specialize mode md r] def defeqBindersIR (r : FastFns md) (lam : Bool) :
    Nat → Nat → Array (Expr md) → Bool →
    Expr md → Expr md → BinderMeta → Expr md → Expr md → BinderMeta →
    CState md → BRes md
  | fuel, depth, fvs, pwOk, ty₁, body₁, m₁, ty₂, body₂, m₂, st =>
    let dom₂ := Expr.instantiateRev ty₂ fvs
    let afterDom (st₁ : CState md) : BRes md :=
      let pwOk' := pwOk && (m₁.pw == m₂.pw)
      let fvs' := fvs.push (Expr.fvar depth dom₂)
      match fuel, binderPair? lam body₁ body₂ with
      | fuel + 1, some (ty₁', body₁', m₁', ty₂', body₂', m₂') =>
        defeqBindersIR r lam fuel (depth + 1) fvs' pwOk' ty₁' body₁' m₁' ty₂' body₂' m₂' st₁
      | _, _ =>
        let b₁ := Expr.instantiateRev body₁ fvs'
        let b₂ := Expr.instantiateRev body₂ fvs'
        match r.defeq (depth + 1) b₁ b₂ st₁ with
        | .err err => .err err
        | .ok false st₂ => .ok false st₂
        | .ok true st₂ =>
          if mode.verifiedChecks && !pwOk' then
            .err (.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
              else "sort-annotation mismatch (defeq-forall)"))
          else .ok true st₂
    if ty₁ == ty₂ then afterDom st
    else
      match r.defeq depth (Expr.instantiateRev ty₁ fvs) dom₂ st with
      | .err err => .err err
      | .ok false st₁ => .ok false st₁
      | .ok true st₁ => afterDom st₁

private theorem defeqBindersIR_toExcept (r : FastFns md) (lam : Bool) :
    ∀ (fuel depth : Nat) (fvs : Array (Expr md)) (pwOk : Bool)
      (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (ty₂ body₂ : Expr md) (m₂ : BinderMeta)
      (st : CState md),
      (defeqBindersIR mode r lam fuel depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ st).toExcept =
        defeqBindersI mode r.toCoreFnsI lam fuel depth fvs pwOk ty₁ body₁ m₁ ty₂ body₂ m₂ st
  | fuel, depth, fvs, pwOk, ty₁, body₁, m₁, ty₂, body₂, m₂, st => by
    have hcont : ∀ (st₁ : CState md),
        BRes.toExcept (match fuel, binderPair? lam body₁ body₂ with
        | fuel + 1, some (ty₁', body₁', m₁', ty₂', body₂', m₂') =>
          defeqBindersIR mode r lam fuel (depth + 1)
            (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))
            (pwOk && (m₁.pw == m₂.pw)) ty₁' body₁' m₁' ty₂' body₂' m₂' st₁
        | _, _ =>
          let fvs' := fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))
          match r.defeq (depth + 1) (Expr.instantiateRev body₁ fvs')
              (Expr.instantiateRev body₂ fvs') st₁ with
          | .err err => .err err
          | .ok false st₂ => .ok false st₂
          | .ok true st₂ =>
            if mode.verifiedChecks && !(pwOk && (m₁.pw == m₂.pw)) then
              .err (.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
                else "sort-annotation mismatch (defeq-forall)"))
            else .ok true st₂) =
        (match fuel, binderPair? lam body₁ body₂ with
        | fuel + 1, some (ty₁', body₁', m₁', ty₂', body₂', m₂') =>
          defeqBindersI mode r.toCoreFnsI lam fuel (depth + 1)
            (fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs)))
            (pwOk && (m₁.pw == m₂.pw)) ty₁' body₁' m₁' ty₂' body₂' m₂'
        | _, _ =>
          let fvs' := fvs.push (Expr.fvar depth (Expr.instantiateRev ty₂ fvs))
          do
            unless ← r.toCoreFnsI.defeq (depth + 1) (Expr.instantiateRev body₁ fvs')
                (Expr.instantiateRev body₂ fvs') do return false
            if mode.verifiedChecks && !(pwOk && (m₁.pw == m₂.pw)) then
              throw (CheckError.notImplemented (if lam then "sort-annotation mismatch (defeq-lam)"
                else "sort-annotation mismatch (defeq-forall)"))
            pure true) st₁ := by
      intro st₁
      cases fuel with
      | zero =>
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_defeq]
        cases r.defeq (depth + 1) _ _ st₁ with
        | err _ => rfl
        | ok ok st₂ =>
          cases ok with
          | false => rfl
          | true =>
            dsimp only [BRes.toExcept, Except.bind]
            simp only [↓reduceIte]
            by_cases hpw : (mode.verifiedChecks && !(pwOk && (m₁.pw == m₂.pw))) = true
            · rw [ite_eq_left hpw, ite_eq_left hpw]; rfl
            · rw [ite_eq_right hpw, ite_eq_right hpw]; rfl
      | succ fuel' =>
        cases binderPair? lam body₁ body₂ with
        | none =>
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
          rw [toCoreFnsI_defeq]
          cases r.defeq (depth + 1) _ _ st₁ with
          | err _ => rfl
          | ok ok st₂ =>
            cases ok with
            | false => rfl
            | true =>
              dsimp only [BRes.toExcept, Except.bind]
              simp only [↓reduceIte]
              by_cases hpw : (mode.verifiedChecks && !(pwOk && (m₁.pw == m₂.pw))) = true
              · rw [ite_eq_left hpw, ite_eq_left hpw]; rfl
              · rw [ite_eq_right hpw, ite_eq_right hpw]; rfl
        | some p =>
          rcases p with ⟨ty₁', body₁', m₁', ty₂', body₂', m₂'⟩
          exact defeqBindersIR_toExcept r lam fuel' (depth + 1) _ _ ty₁' body₁' m₁' ty₂' body₂' m₂' st₁
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hcont
    unfold defeqBindersIR defeqBindersI
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    by_cases heq : (ty₁ == ty₂) = true
    · rw [ite_eq_left heq, ite_eq_left heq]
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      simp only [↓reduceIte]
      exact hcont st
    · rw [ite_eq_right heq, ite_eq_right heq]
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      rw [toCoreFnsI_defeq]
      cases r.defeq depth (Expr.instantiateRev ty₁ fvs) (Expr.instantiateRev ty₂ fvs) st with
      | err _ => rfl
      | ok ok st₁ =>
        dsimp only [BRes.toExcept, Except.bind]
        cases ok with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          dsimp only [BRes.toExcept] at hcont
          exact hcont st₁

/-- Single-allocation twin of `quickDefEqI`. -/
@[specialize mode md r] def quickDefEqIR (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) : OptBRes md :=
  if a == b then .some true st
  else
    match a, b with
    | .sort u, .sort v =>
      match liftFueledBRes "level comparison" (isEquivLMR u v st) with
      | .ok ok st₁ => .some ok st₁
      | .err err => .err err
    | .lit l₁, .lit l₂ => .some (l₁ == l₂) st
    | .forallE ty₁ body₁ m₁, .forallE ty₂ body₂ m₂ =>
      match defeqBindersIR mode r false defeqBindersFuel depth #[] true ty₁ body₁ m₁ ty₂ body₂ m₂ st with
      | .ok ok st₁ => .some ok st₁
      | .err err => .err err
    | .lam ty₁ body₁ m₁, .lam ty₂ body₂ m₂ =>
      match defeqBindersIR mode r true defeqBindersFuel depth #[] true ty₁ body₁ m₁ ty₂ body₂ m₂ st with
      | .ok ok st₁ => .some ok st₁
      | .err err => .err err
    | _, _ => .none st

private theorem quickDefEqIR_toExcept (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) :
    (quickDefEqIR mode r depth a b st).toExcept =
      quickDefEqI mode r.toCoreFnsI depth a b st := by
  unfold quickDefEqIR quickDefEqI
  by_cases heq : (a == b) = true
  · rw [ite_eq_left heq, ite_eq_left heq]; rfl
  · rw [ite_eq_right heq, ite_eq_right heq]
    cases a with
    | bvar _ | fvar _ _ | const _ _ | app _ _ | letE _ _ _ _ | proj _ _ _ => rfl
    | sort u =>
      cases b with
      | sort v =>
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [← isEquivLMR_toExcept]
        cases isEquivLMR u v st <;> rfl
      | _ => rfl
    | lit l₁ =>
      cases b with
      | lit l₂ => rfl
      | _ => rfl
    | lam ty₁ body₁ m₁ =>
      cases b with
      | lam ty₂ body₂ m₂ =>
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [← defeqBindersIR_toExcept]
        cases defeqBindersIR mode r true defeqBindersFuel depth #[] true ty₁ body₁ m₁ ty₂ body₂ m₂ st <;> rfl
      | _ => rfl
    | forallE ty₁ body₁ m₁ =>
      cases b with
      | forallE ty₂ body₂ m₂ =>
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [← defeqBindersIR_toExcept]
        cases defeqBindersIR mode r false defeqBindersFuel depth #[] true ty₁ body₁ m₁ ty₂ body₂ m₂ st <;> rfl
      | _ => rfl

/-- Inlined single-allocation twin of `defeqOffsetI`. -/
@[inline, specialize md r] def defeqOffsetIR (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) : OptBRes md :=
  if a.isNatZero && b.isNatZero then .some true st
  else if a.isLit && b.isLit then .none st
  else
    match a.natPred?, b.natPred? with
    | some x, some y =>
      match r.defeq depth x y st with
      | .ok ok st₁ => .some ok st₁
      | .err err => .err err
    | _, _ => .none st

private theorem defeqOffsetIR_toExcept (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) :
    (defeqOffsetIR r depth a b st).toExcept = defeqOffsetI r.toCoreFnsI depth a b st := by
  unfold defeqOffsetIR defeqOffsetI
  by_cases h0 : (a.isNatZero && b.isNatZero) = true
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hl : (a.isLit && b.isLit) = true
    · rw [ite_eq_left hl, ite_eq_left hl]; rfl
    · rw [ite_eq_right hl, ite_eq_right hl]
      cases a.natPred? <;> cases b.natPred? <;> try rfl
      dsimp only [bind, StateT.bind, pure, StateT.pure]
      rw [toCoreFnsI_defeq]
      cases r.defeq depth _ _ st <;> rfl

/-- Inlined single-allocation twin of `tryUnfoldProjAppI`. -/
@[inline, specialize md r] def tryUnfoldProjAppIR (r : FastFns md) (depth : Nat)
    (e : Expr md) (st : CState md) : OptERes md :=
  if Expr.headIsProj e then
    match r.whnfCore false depth e st with
    | .err err => .err err
    | .ok e' st₁ => if e' == e then .none st₁ else .some e' st₁
  else .none st

private theorem tryUnfoldProjAppIR_toExcept (r : FastFns md) (depth : Nat)
    (e : Expr md) (st : CState md) :
    (tryUnfoldProjAppIR r depth e st).toExcept =
      tryUnfoldProjAppI r.toCoreFnsI depth e st := by
  unfold tryUnfoldProjAppIR tryUnfoldProjAppI
  by_cases hp : Expr.headIsProj e = true
  · rw [ite_eq_left hp, ite_eq_left hp]
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    rw [toCoreFnsI_whnfCore]
    cases r.whnfCore false depth e st with
    | err _ => rfl
    | ok e' st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      cases (e' == e) <;> rfl
  · rw [ite_eq_right hp, ite_eq_right hp]; rfl

/-- Single-allocation twin of `deltaQuickI`. -/
@[specialize mode md r] def deltaQuickIR (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) : DeltaStepR md :=
  match quickDefEqIR mode r depth a b st with
  | .some true st₁ => .eq st₁
  | .some false st₁ => .diff st₁
  | .none st₁ => .cont a b st₁
  | .err err => .err err

private theorem deltaQuickIR_toExcept (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) :
    (deltaQuickIR mode r depth a b st).toExcept =
      deltaQuickI mode r.toCoreFnsI depth a b st := by
  unfold deltaQuickIR deltaQuickI
  dsimp only [bind, StateT.bind, pure, StateT.pure]
  rw [← quickDefEqIR_toExcept]
  cases quickDefEqIR mode r depth a b st with
  | err _ | none _ => rfl
  | some b _ => cases b <;> rfl

/-- Out-of-line slow fallback of `propIrrelIR` when `proofPWF` is inconclusive. -/
@[noinline, specialize md r] def propIrrelSlowIR (r : FastFns md) (depth : Nat)
    (a b : Expr md) (st : CState md) : BRes md :=
  match r.inferIO depth a st with
  | .err err => .err err
  | .ok ta st₁ =>
    match r.inferIO depth ta st₁ with
    | .err err => .err err
    | .ok tta st₂ =>
      match r.whnf depth tta st₂ with
      | .err err => .err err
      | .ok (.sort uT) st₃ =>
        match liftFueledBRes "level comparison" (isEquivLMR uT .zero st₃) with
        | .err err => .err err
        | .ok okA st₄ =>
          match r.inferIO depth b st₄ with
          | .err err => .err err
          | .ok tb st₅ =>
            match r.inferIO depth tb st₅ with
            | .err err => .err err
            | .ok ttb st₆ =>
              match r.whnf depth ttb st₆ with
              | .err err => .err err
              | .ok (.sort vT) st₇ =>
                match liftFueledBRes "level comparison" (isEquivLMR vT .zero st₇) with
                | .err err => .err err
                | .ok okB st₈ => .ok (okA && okB) st₈
              | .ok _ st₇ => .ok false st₇
      | .ok _ st₃ => .ok false st₃

/-- Inlined fast-path single-allocation twin of `propIrrelIFast` (0 allocations
on the 90%+ `proofPWF` fast path!). -/
@[inline, specialize md r] def propIrrelIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  let pa := proofPWF fe a
  if (match pa with | some pw => !pw.isProp | none => false) then
    .ok false st
  else
  let pb := proofPWF fe b
  if (match pb with | some pw => !pw.isProp | none => false) then
    .ok false st
  else if (match pa with | some pw => pw.isProp | none => false) &&
          (match pb with | some pw => pw.isProp | none => false) then
    .ok true st
  else
    propIrrelSlowIR r depth a b st

private theorem propIrrelIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) :
    (propIrrelIR r fe depth a b st).toExcept =
      propIrrelI r.toCoreFnsI fe depth a b st := by
  rw [propIrrelI_eq_fast]
  unfold propIrrelIR propIrrelIFast
  dsimp only
  by_cases h1 : (match proofPWF fe a with | some pw => !pw.isProp | none => false) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (match proofPWF fe b with | some pw => !pw.isProp | none => false) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : ((match proofPWF fe a with | some pw => pw.isProp | none => false) &&
          (match proofPWF fe b with | some pw => pw.isProp | none => false)) = true
      · rw [ite_eq_left h3, ite_eq_left h3]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]
        unfold propIrrelSlowIR
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_inferIO]
        cases r.inferIO depth a st with
        | err _ => rfl
        | ok ta st₁ =>
          dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          rw [toCoreFnsI_inferIO]
          cases r.inferIO depth ta st₁ with
          | err _ => rfl
          | ok tta st₂ =>
            dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            rw [toCoreFnsI_whnf]
            cases r.whnf depth tta st₂ with
            | err _ => rfl
            | ok wtta st₃ =>
              dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
              cases wtta with
              | sort uT =>
                dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                rw [← isEquivLMR_toExcept]
                cases isEquivLMR uT .zero st₃ with
                | err _ | none _ => rfl
                | some okA st₄ =>
                  dsimp only [liftFueledBRes, OptBRes.toExcept, Except.bind, Except.pure, liftFueled,
                    bind, StateT.bind, pure, StateT.pure]
                  rw [toCoreFnsI_inferIO]
                  cases r.inferIO depth b st₄ with
                  | err _ => rfl
                  | ok tb st₅ =>
                    dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                    rw [toCoreFnsI_inferIO]
                    cases r.inferIO depth tb st₅ with
                    | err _ => rfl
                    | ok ttb st₆ =>
                      dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                      rw [toCoreFnsI_whnf]
                      cases r.whnf depth ttb st₆ with
                      | err _ => rfl
                      | ok wttb st₇ =>
                        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                        cases wttb with
                        | sort vT =>
                          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                          rw [← isEquivLMR_toExcept]
                          cases isEquivLMR vT .zero st₇ <;> rfl
                        | _ => rfl
              | _ => rfl

/-- Single-allocation zero-`Option` CPS twin of `lazyDeltaStepI`: eliminates both
`unfoldInfoC` 5-tuples and `Option.some ci` allocations via `FEnv.withFind?`, and
deduplicates `fe.find?` to a single lookup whenever `a` and `b` share the same head
constant (`na == nb`, across `none`, non-`defnInfo`, and `defnInfo` outcomes). -/
@[specialize mode md r] def lazyDeltaStepIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) : DeltaStepR md :=
  let unfoldOnlyA (na : Key md) (usa : List Level) (cva : ConstantVal md) (va : Expr md) :
      DeltaStepR md :=
    match tryUnfoldProjAppIR r depth b st with
    | .err err => .err err
    | .some b₂ st₁ => deltaQuickIR mode r depth a b₂ st₁
    | .none st₁ =>
      match unfoldWithInfoIR na usa cva va a st₁ with
      | .err err => .err err
      | .ok a₂ st₂ =>
        match r.whnfCore true depth a₂ st₂ with
        | .err err => .err err
        | .ok a₃ st₃ => deltaQuickIR mode r depth a₃ b st₃
  let unfoldOnlyB (nb : Key md) (usb : List Level) (cvb : ConstantVal md) (vb : Expr md) :
      DeltaStepR md :=
    match tryUnfoldProjAppIR r depth a st with
    | .err err => .err err
    | .some a₂ st₁ => deltaQuickIR mode r depth a₂ b st₁
    | .none st₁ =>
      match unfoldWithInfoIR nb usb cvb vb b st₁ with
      | .err err => .err err
      | .ok b₂ st₂ =>
        match r.whnfCore true depth b₂ st₂ with
        | .err err => .err err
        | .ok b₃ st₃ => deltaQuickIR mode r depth a b₃ st₃
  let unfoldBoth (na : Key md) (usa : List Level) (cva : ConstantVal md) (va : Expr md)
      (nb : Key md) (usb : List Level) (cvb : ConstantVal md) (vb : Expr md)
      (st' : CState md) : DeltaStepR md :=
    match unfoldWithInfoIR na usa cva va a st' with
    | .err err => .err err
    | .ok a₂ st₁ =>
      match unfoldWithInfoIR nb usb cvb vb b st₁ with
      | .err err => .err err
      | .ok b₂ st₂ =>
        match r.whnfCore true depth a₂ st₂ with
        | .err err => .err err
        | .ok a₃ st₃ =>
          match r.whnfCore true depth b₂ st₃ with
          | .err err => .err err
          | .ok b₃ st₄ => deltaQuickIR mode r depth a₃ b₃ st₄
  let onlyB (nb : Key md) (usb : List Level) : DeltaStepR md :=
    fe.withFind? nb (fun _ => .unknown st) fun cib =>
      match cib with
      | .defnInfo cvb vb _ =>
        if sameLen usb cvb.levelParams then unfoldOnlyB nb usb cvb vb
        else .unknown st
      | _ => .unknown st
  let fallbackB (na : Key md) : DeltaStepR md :=
    match Expr.getAppFn b with
    | .const nb usb => if na == nb then .unknown st else onlyB nb usb
    | _ => .unknown st
  match Expr.getAppFn a with
  | .const na usa =>
    fe.withFind? na
      (fun _ => fallbackB na)
      (fun cia =>
        match cia with
        | .defnInfo cva va ha =>
          if sameLen usa cva.levelParams then
            match Expr.getAppFn b with
            | .const nb usb =>
              if na == nb then
                if sameLen usb cva.levelParams then
                  if (match ha with | .regular _ => true | _ => false) &&
                      (a matches .app ..) && (b matches .app ..) then
                    if Expr.appSpineLen a 0 == Expr.appSpineLen b 0 then
                      match isEquivListLMR usa usb st with
                      | .err err => .err err
                      | .some true st₁ =>
                        match defEqAppArgsIR r depth a b st₁ with
                        | .err err => .err err
                        | .ok true st₂ => .eq st₂
                        | .ok false st₂ => unfoldBoth na usa cva va nb usb cva va st₂
                      | .some false st₁ | .none st₁ => unfoldBoth na usa cva va nb usb cva va st₁
                    else unfoldBoth na usa cva va nb usb cva va st
                  else unfoldBoth na usa cva va nb usb cva va st
                else unfoldOnlyA na usa cva va
              else
                fe.withFind? nb (fun _ => unfoldOnlyA na usa cva va) fun cib =>
                  match cib with
                  | .defnInfo cvb vb hb =>
                    if sameLen usb cvb.levelParams then
                      if ReducibilityHint.lt hb ha then
                        match unfoldWithInfoIR na usa cva va a st with
                        | .err err => .err err
                        | .ok a₂ st₁ =>
                          match r.whnfCore true depth a₂ st₁ with
                          | .err err => .err err
                          | .ok a₃ st₂ => deltaQuickIR mode r depth a₃ b st₂
                      else if ReducibilityHint.lt ha hb then
                        match unfoldWithInfoIR nb usb cvb vb b st with
                        | .err err => .err err
                        | .ok b₂ st₁ =>
                          match r.whnfCore true depth b₂ st₁ with
                          | .err err => .err err
                          | .ok b₃ st₂ => deltaQuickIR mode r depth a b₃ st₂
                      else unfoldBoth na usa cva va nb usb cvb vb st
                    else unfoldOnlyA na usa cva va
                  | _ => unfoldOnlyA na usa cva va
            | _ => unfoldOnlyA na usa cva va
          else
            match Expr.getAppFn b with
            | .const nb usb =>
              if na == nb then
                if sameLen usb cva.levelParams then unfoldOnlyB nb usb cva va
                else .unknown st
              else onlyB nb usb
            | _ => .unknown st
        | _ => fallbackB na)
  | _ =>
    match Expr.getAppFn b with
    | .const nb usb => onlyB nb usb
    | _ => .unknown st

private theorem reducibilityHint_lt_self (h : ReducibilityHint) : h.lt h = false := by
  cases h <;> simp [ReducibilityHint.lt]

private theorem lazyDeltaStepIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) :
    (lazyDeltaStepIR mode r fe depth a b st).toExcept =
      lazyDeltaStepI mode r.toCoreFnsI fe depth a b st := by
  have hunfoldOnlyA : ∀ (na : Key md) (usa : List Level) (cva : ConstantVal md) (va : Expr md),
      DeltaStepR.toExcept (match tryUnfoldProjAppIR r depth b st with
      | .err err => .err err
      | .some b₂ st₁ => deltaQuickIR mode r depth a b₂ st₁
      | .none st₁ =>
        match unfoldWithInfoIR na usa cva va a st₁ with
        | .err err => .err err
        | .ok a₂ st₂ =>
          match r.whnfCore true depth a₂ st₂ with
          | .err err => .err err
          | .ok a₃ st₃ => deltaQuickIR mode r depth a₃ b st₃) =
      ((do
        match ← tryUnfoldProjAppI r.toCoreFnsI depth b with
        | some b₂ => deltaQuickI mode r.toCoreFnsI depth a b₂
        | none =>
          let a₂ ← unfoldWithInfoI na usa cva va a
          let a₃ ← r.toCoreFnsI.whnfCore true depth a₂
          deltaQuickI mode r.toCoreFnsI depth a₃ b) st) := by
    intro na usa cva va
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rw [← tryUnfoldProjAppIR_toExcept]
    cases tryUnfoldProjAppIR r depth b st with
    | err _ => rfl
    | some b₂ st₁ => exact deltaQuickIR_toExcept mode r depth a b₂ st₁
    | none st₁ =>
      dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
      rw [← unfoldWithInfoIR_toExcept]
      cases unfoldWithInfoIR na usa cva va a st₁ with
      | err _ => rfl
      | ok a₂ st₂ =>
        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_whnfCore]
        cases r.whnfCore true depth a₂ st₂ with
        | err _ => rfl
        | ok a₃ st₃ => exact deltaQuickIR_toExcept mode r depth a₃ b st₃
  have hunfoldOnlyB : ∀ (nb : Key md) (usb : List Level) (cvb : ConstantVal md) (vb : Expr md),
      DeltaStepR.toExcept (match tryUnfoldProjAppIR r depth a st with
      | .err err => .err err
      | .some a₂ st₁ => deltaQuickIR mode r depth a₂ b st₁
      | .none st₁ =>
        match unfoldWithInfoIR nb usb cvb vb b st₁ with
        | .err err => .err err
        | .ok b₂ st₂ =>
          match r.whnfCore true depth b₂ st₂ with
          | .err err => .err err
          | .ok b₃ st₃ => deltaQuickIR mode r depth a b₃ st₃) =
      ((do
        match ← tryUnfoldProjAppI r.toCoreFnsI depth a with
        | some a₂ => deltaQuickI mode r.toCoreFnsI depth a₂ b
        | none =>
          let b₂ ← unfoldWithInfoI nb usb cvb vb b
          let b₃ ← r.toCoreFnsI.whnfCore true depth b₂
          deltaQuickI mode r.toCoreFnsI depth a b₃) st) := by
    intro nb usb cvb vb
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rw [← tryUnfoldProjAppIR_toExcept]
    cases tryUnfoldProjAppIR r depth a st with
    | err _ => rfl
    | some a₂ st₁ => exact deltaQuickIR_toExcept mode r depth a₂ b st₁
    | none st₁ =>
      dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
      rw [← unfoldWithInfoIR_toExcept]
      cases unfoldWithInfoIR nb usb cvb vb b st₁ with
      | err _ => rfl
      | ok b₂ st₂ =>
        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_whnfCore]
        cases r.whnfCore true depth b₂ st₂ with
        | err _ => rfl
        | ok b₃ st₃ => exact deltaQuickIR_toExcept mode r depth a b₃ st₃
  have hunfoldBoth : ∀ (na : Key md) (usa : List Level) (cva : ConstantVal md) (va : Expr md)
      (nb : Key md) (usb : List Level) (cvb : ConstantVal md) (vb : Expr md) (st' : CState md),
      DeltaStepR.toExcept (match unfoldWithInfoIR na usa cva va a st' with
      | .err err => .err err
      | .ok a₂ st₁ =>
        match unfoldWithInfoIR nb usb cvb vb b st₁ with
        | .err err => .err err
        | .ok b₂ st₂ =>
          match r.whnfCore true depth a₂ st₂ with
          | .err err => .err err
          | .ok a₃ st₃ =>
            match r.whnfCore true depth b₂ st₃ with
            | .err err => .err err
            | .ok b₃ st₄ => deltaQuickIR mode r depth a₃ b₃ st₄) =
      ((do
        let a₂ ← unfoldWithInfoI na usa cva va a
        let b₂ ← unfoldWithInfoI nb usb cvb vb b
        let a₃ ← r.toCoreFnsI.whnfCore true depth a₂
        let b₃ ← r.toCoreFnsI.whnfCore true depth b₂
        deltaQuickI mode r.toCoreFnsI depth a₃ b₃) st') := by
    intro na usa cva va nb usb cvb vb st'
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rw [← unfoldWithInfoIR_toExcept]
    cases unfoldWithInfoIR na usa cva va a st' with
    | err _ => rfl
    | ok a₂ st₁ =>
      dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
      rw [← unfoldWithInfoIR_toExcept]
      cases unfoldWithInfoIR nb usb cvb vb b st₁ with
      | err _ => rfl
      | ok b₂ st₂ =>
        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
        rw [toCoreFnsI_whnfCore]
        cases r.whnfCore true depth a₂ st₂ with
        | err _ => rfl
        | ok a₃ st₃ =>
          dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          rw [toCoreFnsI_whnfCore]
          cases r.whnfCore true depth b₂ st₃ with
          | err _ => rfl
          | ok b₃ st₄ => exact deltaQuickIR_toExcept mode r depth a₃ b₃ st₄
  have honlyB : ∀ (nb : Key md) (usb : List Level),
      Expr.getAppFn b = .const nb usb →
      unfoldInfoC fe a = none →
      DeltaStepR.toExcept (fe.withFind? nb (fun _ => .unknown st) fun cib =>
        match cib with
        | .defnInfo cvb vb _ =>
          if sameLen usb cvb.levelParams then
            match tryUnfoldProjAppIR r depth a st with
            | .err err => .err err
            | .some a₂ st₁ => deltaQuickIR mode r depth a₂ b st₁
            | .none st₁ =>
              match unfoldWithInfoIR nb usb cvb vb b st₁ with
              | .err err => .err err
              | .ok b₂ st₂ =>
                match r.whnfCore true depth b₂ st₂ with
                | .err err => .err err
                | .ok b₃ st₃ => deltaQuickIR mode r depth a b₃ st₃
          else .unknown st
        | _ => .unknown st) =
      lazyDeltaStepI mode r.toCoreFnsI fe depth a b st := by
    intro nb usb hgb hua
    rw [FEnv.withFind?_eq]
    unfold lazyDeltaStepI
    rw [hua]
    unfold unfoldInfoC
    rw [hgb]
    dsimp only
    cases fe.find? nb with
    | none => rfl
    | some cib =>
      cases cib with
      | defnInfo cvb vb hb =>
        dsimp only
        by_cases hlb : sameLen usb cvb.levelParams = true
        · rw [ite_eq_left hlb, ite_eq_left hlb]
          exact hunfoldOnlyB nb usb cvb vb
        · rw [ite_eq_right hlb, ite_eq_right hlb]; rfl
      | _ => rfl
  have hnoneB : ∀ (hua : unfoldInfoC fe a = none) (hub : unfoldInfoC fe b = none),
      (DeltaStepR.unknown st).toExcept = lazyDeltaStepI mode r.toCoreFnsI fe depth a b st := by
    intro hua hub; unfold lazyDeltaStepI; rw [hua, hub]; rfl
  unfold lazyDeltaStepIR
  cases hga : Expr.getAppFn a with
  | const na usa =>
    dsimp only
    rw [FEnv.withFind?_eq]
    cases hfa : fe.find? na with
    | none =>
      have hua : unfoldInfoC fe a = none := by simp only [unfoldInfoC, hga, hfa]
      cases hgb : Expr.getAppFn b with
      | const nb usb =>
        dsimp only
        by_cases heq : (na == nb) = true
        · rw [ite_eq_left heq]
          have hnm : na = nb := beq_iff_eq.mp heq
          have hub : unfoldInfoC fe b = none := by simp only [unfoldInfoC, hgb, ← hnm, hfa]
          exact hnoneB hua hub
        · rw [ite_eq_right heq]
          exact honlyB nb usb hgb hua
      | _ =>
        exact hnoneB hua (by simp only [unfoldInfoC, hgb])
    | some cia =>
      cases cia with
      | defnInfo cva va ha =>
        dsimp only
        by_cases hla : sameLen usa cva.levelParams = true
        · rw [ite_eq_left hla]
          have hua : unfoldInfoC fe a = some (na, usa, cva, va, ha) := by
            simp only [unfoldInfoC, hga, hfa, hla, ↓reduceIte]
          cases hgb : Expr.getAppFn b with
          | const nb usb =>
            dsimp only
            by_cases heq : (na == nb) = true
            · rw [ite_eq_left heq]
              have hnm : na = nb := beq_iff_eq.mp heq
              subst hnm
              by_cases hlb : sameLen usb cva.levelParams = true
              · rw [ite_eq_left hlb]
                have hub : unfoldInfoC fe b = some (na, usb, cva, va, ha) := by
                  simp only [unfoldInfoC, hgb, hfa, hlb, ↓reduceIte]
                unfold lazyDeltaStepI
                rw [hua, hub]
                dsimp only
                rw [reducibilityHint_lt_self ha, ite_eq_right Bool.false_ne_true,
                  ite_eq_right Bool.false_ne_true]
                cases ha with
                | «opaque» | «abbrev» =>
                  simp only [ReducibilityHint.sameRegular, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                  exact hunfoldBoth na usa cva va na usb cva va st
                | regular ht =>
                  simp only [ReducibilityHint.sameRegular, beq_self_eq_true, Bool.true_and, Bool.and_true]
                  cases a
                  case app fa xa =>
                    cases b
                    case app fb xb =>
                      simp only [Bool.true_and, ↓reduceIte]
                      cases hsl : (Expr.appSpineLen (.app fa xa) 0 == Expr.appSpineLen (.app fb xb) 0) with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                        exact hunfoldBoth na usa cva va na usb cva va st
                      | true =>
                        simp only [↓reduceIte, bind, StateT.bind, pure, Except.bind]
                        rw [← isEquivListLMR_toExcept]
                        cases isEquivListLMR usa usb st with
                        | err _ => rfl
                        | none st₁ =>
                          simp only [OptBRes.toExcept, Except.pure, pure, StateT.pure, Bool.false_eq_true, ↓reduceIte]
                          exact hunfoldBoth na usa cva va na usb cva va st₁
                        | some ok st₁ =>
                          cases ok with
                          | false =>
                            simp only [OptBRes.toExcept, Except.pure, pure, StateT.pure, Bool.false_eq_true, ↓reduceIte]
                            exact hunfoldBoth na usa cva va na usb cva va st₁
                          | true =>
                            dsimp only [OptBRes.toExcept, Except.bind]
                            rw [← defEqAppArgsIR_toExcept]
                            cases defEqAppArgsIR r depth (.app fa xa) (.app fb xb) st₁ with
                            | err _ => rfl
                            | ok eqv st₂ =>
                              dsimp only [BRes.toExcept, Except.bind]
                              cases eqv with
                              | true => rfl
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                exact hunfoldBoth na usa cva va na usb cva va st₂
                    all_goals
                      simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                        bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                      exact hunfoldBoth na usa cva va na usb cva va st
                  all_goals
                    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                      bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                    exact hunfoldBoth na usa cva va na usb cva va st
              · rw [ite_eq_right hlb]
                have hub : unfoldInfoC fe b = none := by
                  simp only [unfoldInfoC, hgb, hfa, hlb]; rfl
                unfold lazyDeltaStepI; rw [hua, hub]
                exact hunfoldOnlyA na usa cva va
            · rw [ite_eq_right heq, FEnv.withFind?_eq]
              cases hfb : fe.find? nb with
              | none =>
                have hub : unfoldInfoC fe b = none := by simp only [unfoldInfoC, hgb, hfb]
                unfold lazyDeltaStepI; rw [hua, hub]
                exact hunfoldOnlyA na usa cva va
              | some cib =>
                cases cib with
                | defnInfo cvb vb hb =>
                  dsimp only
                  by_cases hlb : sameLen usb cvb.levelParams = true
                  · rw [ite_eq_left hlb]
                    have hub : unfoldInfoC fe b = some (nb, usb, cvb, vb, hb) := by
                      simp only [unfoldInfoC, hgb, hfb, hlb, ↓reduceIte]
                    unfold lazyDeltaStepI; rw [hua, hub]
                    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                    by_cases h1 : ReducibilityHint.lt hb ha = true
                    · rw [ite_eq_left h1, ite_eq_left h1]
                      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                      rw [← unfoldWithInfoIR_toExcept]
                      cases unfoldWithInfoIR na usa cva va a st with
                      | err _ => rfl
                      | ok a₂ st₁ =>
                        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                        rw [toCoreFnsI_whnfCore]
                        cases r.whnfCore true depth a₂ st₁ with
                        | err _ => rfl
                        | ok a₃ st₂ => exact deltaQuickIR_toExcept mode r depth a₃ b st₂
                    · rw [ite_eq_right h1, ite_eq_right h1]
                      by_cases h2 : ReducibilityHint.lt ha hb = true
                      · rw [ite_eq_left h2, ite_eq_left h2]
                        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                        rw [← unfoldWithInfoIR_toExcept]
                        cases unfoldWithInfoIR nb usb cvb vb b st with
                        | err _ => rfl
                        | ok b₂ st₁ =>
                          dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                          rw [toCoreFnsI_whnfCore]
                          cases r.whnfCore true depth b₂ st₁ with
                          | err _ => rfl
                          | ok b₃ st₂ => exact deltaQuickIR_toExcept mode r depth a b₃ st₂
                      · rw [ite_eq_right h2, ite_eq_right h2]
                        have hneq : (na == nb) = false := Bool.eq_false_iff.mpr heq
                        rw [hneq, Bool.and_false]
                        rw [ite_eq_right Bool.false_ne_true]
                        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                        rw [ite_eq_right Bool.false_ne_true]
                        exact hunfoldBoth na usa cva va nb usb cvb vb st
                  · rw [ite_eq_right hlb]
                    have hub : unfoldInfoC fe b = none := by
                      simp only [unfoldInfoC, hgb, hfb, hlb]; rfl
                    unfold lazyDeltaStepI; rw [hua, hub]
                    exact hunfoldOnlyA na usa cva va
                | _ =>
                  have hub : unfoldInfoC fe b = none := by simp only [unfoldInfoC, hgb, hfb]
                  unfold lazyDeltaStepI; rw [hua, hub]
                  exact hunfoldOnlyA na usa cva va
          | _ =>
            have hub : unfoldInfoC fe b = none := by simp only [unfoldInfoC, hgb]
            unfold lazyDeltaStepI; rw [hua, hub]
            exact hunfoldOnlyA na usa cva va
        · rw [ite_eq_right hla]
          have hua : unfoldInfoC fe a = none := by
            simp only [unfoldInfoC, hga, hfa, hla]; rfl
          cases hgb : Expr.getAppFn b with
          | const nb usb =>
            dsimp only
            by_cases heq : (na == nb) = true
            · rw [ite_eq_left heq]
              have hnm : na = nb := beq_iff_eq.mp heq
              subst hnm
              by_cases hlb : sameLen usb cva.levelParams = true
              · rw [ite_eq_left hlb]
                have hub : unfoldInfoC fe b = some (na, usb, cva, va, ha) := by
                  simp only [unfoldInfoC, hgb, hfa, hlb, ↓reduceIte]
                unfold lazyDeltaStepI; rw [hua, hub]
                exact hunfoldOnlyB na usb cva va
              · rw [ite_eq_right hlb]
                have hub : unfoldInfoC fe b = none := by
                  simp only [unfoldInfoC, hgb, hfa, hlb]; rfl
                exact hnoneB hua hub
            · rw [ite_eq_right heq]
              exact honlyB nb usb hgb hua
          | _ =>
            exact hnoneB hua (by simp only [unfoldInfoC, hgb])
      | _ =>
        have hua : unfoldInfoC fe a = none := by simp only [unfoldInfoC, hga, hfa]
        cases hgb : Expr.getAppFn b with
        | const nb usb =>
          dsimp only
          by_cases heq : (na == nb) = true
          · rw [ite_eq_left heq]
            have hnm : na = nb := beq_iff_eq.mp heq
            have hub : unfoldInfoC fe b = none := by simp only [unfoldInfoC, hgb, ← hnm, hfa]
            exact hnoneB hua hub
          · rw [ite_eq_right heq]
            exact honlyB nb usb hgb hua
        | _ =>
          exact hnoneB hua (by simp only [unfoldInfoC, hgb])
  | _ =>
    have hua : unfoldInfoC fe a = none := by simp only [unfoldInfoC, hga]
    cases hgb : Expr.getAppFn b with
    | const nb usb => exact honlyB nb usb hgb hua
    | _ => exact hnoneB hua (by simp only [unfoldInfoC, hgb])

/-- Single-allocation twin of `lazyDeltaReductionIFast` (`LazyResR`: 1 alloc vs 3). -/
@[specialize mode md r] def lazyDeltaReductionIFastR (r : FastFns md) (fe : @& FEnv md)
    (natOk : Bool) (depth : Nat) : Nat → Expr md → Expr md → CState md → LazyResR md
  | 0, _, _, _ => .err (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b, st =>
    match defeqOffsetIR r depth a b st with
    | .err err => .err err
    | .some v st₁ => .verdict v st₁
    | .none st₁ =>
      let afterNat (st₂ : CState md) : LazyResR md :=
        match lazyDeltaStepIR mode r fe depth a b st₂ with
        | .err err => .err err
        | .cont a' b' st₃ => lazyDeltaReductionIFastR r fe natOk depth n a' b' st₃
        | .eq st₃ => .verdict true st₃
        | .diff st₃ => .verdict false st₃
        | .unknown st₃ => .unknown a b st₃
      let afterNatA (st₂ : CState md) : LazyResR md :=
        match b with
        | .app .. =>
          match reduceNatIFastR r fe natOk depth b st₂ with
          | .err err => .err err
          | .some b₂ st₃ =>
            match r.defeq depth a b₂ st₃ with
            | .err err => .err err
            | .ok v st₄ => .verdict v st₄
          | .none st₃ => afterNat st₃
        | _ => afterNat st₂
      if !Expr.hasFvar a && !Expr.hasFvar b then
        match a with
        | .app .. =>
          match reduceNatIFastR r fe natOk depth a st₁ with
          | .err err => .err err
          | .some a₂ st₂ =>
            match r.defeq depth a₂ b st₂ with
            | .err err => .err err
            | .ok v st₃ => .verdict v st₃
          | .none st₂ => afterNatA st₂
        | _ => afterNatA st₁
      else afterNat st₁

private theorem lazyDeltaReductionIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (natOk : Bool) (depth : Nat) :
    ∀ (n : Nat) (a b : Expr md) (st : CState md),
      (lazyDeltaReductionIFastR mode r fe natOk depth n a b st).toExcept =
        lazyDeltaReductionIFast mode r.toCoreFnsI fe natOk depth n a b st
  | 0, _, _, _ => rfl
  | n + 1, a, b, st => by
    unfold lazyDeltaReductionIFastR lazyDeltaReductionIFast
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    rw [← defeqOffsetIR_toExcept]
    cases defeqOffsetIR r depth a b st with
    | err _ | some _ _ => rfl
    | none st₁ =>
      dsimp only [OptBRes.toExcept, Except.bind]
      have hafterNat : ∀ (st₂ : CState md),
          LazyResR.toExcept (match lazyDeltaStepIR mode r fe depth a b st₂ with
          | .err err => .err err
          | .cont a' b' st₃ => lazyDeltaReductionIFastR mode r fe natOk depth n a' b' st₃
          | .eq st₃ => .verdict true st₃
          | .diff st₃ => .verdict false st₃
          | .unknown st₃ => .unknown a b st₃) =
          ((do
            match ← lazyDeltaStepI mode r.toCoreFnsI fe depth a b with
            | .cont a' b' => lazyDeltaReductionIFast mode r.toCoreFnsI fe natOk depth n a' b'
            | .eq => pure (LazyRes.verdict true)
            | .diff => pure (LazyRes.verdict false)
            | .unknown => pure (LazyRes.unknown a b)) st₂) := by
        intro st₂
        dsimp only [bind, StateT.bind, pure, StateT.pure]
        rw [← lazyDeltaStepIR_toExcept]
        cases lazyDeltaStepIR mode r fe depth a b st₂ with
        | err _ | eq _ | diff _ | unknown _ => rfl
        | cont a' b' st₃ => exact lazyDeltaReductionIFastR_toExcept r fe natOk depth n a' b' st₃
      by_cases hf : (!Expr.hasFvar a && !Expr.hasFvar b) = true
      · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left hf]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        have hafterNatA : ∀ (st₂ : CState md),
            LazyResR.toExcept (match b with
            | .app .. =>
              match reduceNatIFastR r fe natOk depth b st₂ with
              | .err err => .err err
              | .some b₂ st₃ =>
                match r.defeq depth a b₂ st₃ with
                | .err err => .err err
                | .ok v st₄ => .verdict v st₄
              | .none st₃ =>
                match lazyDeltaStepIR mode r fe depth a b st₃ with
                | .err err => .err err
                | .cont a' b' st₄ => lazyDeltaReductionIFastR mode r fe natOk depth n a' b' st₄
                | .eq st₄ => .verdict true st₄
                | .diff st₄ => .verdict false st₄
                | .unknown st₄ => .unknown a b st₄
            | _ =>
              match lazyDeltaStepIR mode r fe depth a b st₂ with
              | .err err => .err err
              | .cont a' b' st₃ => lazyDeltaReductionIFastR mode r fe natOk depth n a' b' st₃
              | .eq st₃ => .verdict true st₃
              | .diff st₃ => .verdict false st₃
              | .unknown st₃ => .unknown a b st₃) =
            ((do
              match ← reduceNatIFast r.toCoreFnsI fe natOk depth b with
              | some b₂ => let v ← r.toCoreFnsI.defeq depth a b₂; pure (LazyRes.verdict v)
              | none =>
                match ← lazyDeltaStepI mode r.toCoreFnsI fe depth a b with
                | .cont a' b' => lazyDeltaReductionIFast mode r.toCoreFnsI fe natOk depth n a' b'
                | .eq => pure (LazyRes.verdict true)
                | .diff => pure (LazyRes.verdict false)
                | .unknown => pure (LazyRes.unknown a b)) st₂) := by
          intro st₂
          dsimp only [bind, StateT.bind, pure, StateT.pure]
          cases b
          case app fb xb =>
            rw [← reduceNatIFastR_toExcept]
            cases reduceNatIFastR r fe natOk depth (.app fb xb) st₂ with
            | err _ => rfl
            | some b₂ st₃ =>
              dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
              rw [toCoreFnsI_defeq]
              cases r.defeq depth a b₂ st₃ <;> rfl
            | none st₃ =>
              dsimp only [OptERes.toExcept, Except.bind]
              exact hafterNat st₃
          all_goals
            dsimp only [reduceNatIFast, pure, StateT.pure, Except.bind, Except.pure]
            exact hafterNat st₂
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hafterNatA
        cases a
        case app fa xa =>
          dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
          rw [← reduceNatIFastR_toExcept]
          cases reduceNatIFastR r fe natOk depth (.app fa xa) st₁ with
          | err _ => rfl
          | some a₂ st₂ =>
            dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            rw [toCoreFnsI_defeq]
            cases r.defeq depth a₂ b st₂ <;> rfl
          | none st₂ =>
            dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            exact hafterNatA st₂
        all_goals
          dsimp only [reduceNatIFast, pure, StateT.pure, Except.bind, Except.pure, bind, StateT.bind]
          exact hafterNatA st₁
      · rw [ite_eq_right hf, ite_eq_right hf, ite_eq_right hf]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hafterNat ⊢
        exact hafterNat st₁

/-- Single-allocation twin of `lazyDeltaProjReductionI`. -/
@[specialize mode md r] def lazyDeltaProjReductionIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) : Nat → Expr md → Expr md → CState md → BRes md
  | 0, _, _, _ => .err (.internal "fuel exhausted: lazy delta projection loop")
  | n + 1, a, b, st =>
    match lazyDeltaStepIR mode r fe depth a b st with
    | .err err => .err err
    | .cont a' b' st₁ => lazyDeltaProjReductionIR r fe depth sn i n a' b' st₁
    | .eq st₁ => .ok true st₁
    | .diff st₁ | .unknown st₁ =>
      match reduceProjCoreIR mode r fe depth sn i a st₁ with
      | .err err => .err err
      | .some x st₂ =>
        match reduceProjCoreIR mode r fe depth sn i b st₂ with
        | .err err => .err err
        | .some y st₃ => r.defeq depth x y st₃
        | .none st₃ => r.defeq depth a b st₃
      | .none st₂ => r.defeq depth a b st₂

private theorem lazyDeltaProjReductionIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (sn : Key md) (i : Nat) :
    ∀ (n : Nat) (a b : Expr md) (st : CState md),
      (lazyDeltaProjReductionIR mode r fe depth sn i n a b st).toExcept =
        lazyDeltaProjReductionI mode r.toCoreFnsI fe depth sn i n a b st
  | 0, _, _, _ => rfl
  | n + 1, a, b, st => by
    unfold lazyDeltaProjReductionIR lazyDeltaProjReductionI
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    rw [← lazyDeltaStepIR_toExcept]
    cases lazyDeltaStepIR mode r fe depth a b st with
    | err _ | eq _ => rfl
    | cont a' b' st₁ => exact lazyDeltaProjReductionIR_toExcept r fe depth sn i n a' b' st₁
    | diff st₁ | unknown st₁ =>
      dsimp only [DeltaStepR.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
      rw [← reduceProjCoreIR_toExcept]
      cases reduceProjCoreIR mode r fe depth sn i a st₁ with
      | err _ | none _ => rfl
      | some x st₂ =>
        dsimp only [OptERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
        rw [← reduceProjCoreIR_toExcept]
        cases reduceProjCoreIR mode r fe depth sn i b st₂ <;> rfl

/-- Inlined single-allocation twin of `defeqProjPairI` (0 allocations when not
both `.proj`!). -/
@[inline, specialize mode md r] def defeqProjPairIR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionIR mode r fe depth s₁ i₁ defeqLoopFuel e₁ e₂ st
    else .ok false st
  | _, _ => .ok false st

private theorem defeqProjPairIR_toExcept (r : FastFns md) (fe : FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) :
    (defeqProjPairIR mode r fe depth a b st).toExcept =
      defeqProjPairI mode r.toCoreFnsI fe depth a b st := by
  unfold defeqProjPairIR defeqProjPairI
  cases a with
  | proj s₁ i₁ e₁ =>
    cases b with
    | proj s₂ i₂ e₂ =>
      dsimp only
      split
      · exact lazyDeltaProjReductionIR_toExcept mode r fe depth s₁ i₁ defeqLoopFuel e₁ e₂ st
      · rfl
    | _ => rfl
  | _ => rfl

/-- Single-allocation twin of `defeqStuckIFast`: `.lit`/`.fvar`/`.const`/`.app`
run directly on `FastFns` (`BRes`: 1 alloc vs 2); cold `stuckIrrelI`/`etaCertI`
fall back via `r.toCoreFnsI`. -/
@[noinline, specialize mode md] def stuckIrrelColdR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  BRes.ofExcept (stuckIrrelI mode r.toCoreFnsI fe depth a b st)

@[noinline, specialize mode md] def defeqStuckColdR (r : FastFns md) (fe : @& FEnv md)
    (depth : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  BRes.ofExcept (defeqStuckI mode r.toCoreFnsI fe depth a b st)

@[specialize mode md r] def defeqStuckIFastR (r : FastFns md) (fe : @& FEnv md)
    (strOk : Bool) (depth : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  match a, b with
  | .app _ _, .app _ _ =>
    if Expr.appSpineLen a 0 == Expr.appSpineLen b 0 then
      match r.defeq depth (Expr.getAppFn a) (Expr.getAppFn b) st with
      | .err err => .err err
      | .ok true st₁ =>
        match defEqAppArgsIR r depth a b st₁ with
        | .err err => .err err
        | .ok true st₂ => .ok true st₂
        | .ok false st₂ => stuckIrrelColdR mode r fe depth a b st₂
      | .ok false st₁ => stuckIrrelColdR mode r fe depth a b st₁
    else stuckIrrelColdR mode r fe depth a b st
  | .const n us, .const n' us' =>
    if n == n' then
      match liftFueledBRes "level comparison" (isEquivListLMR us us' st) with
      | .err err => .err err
      | .ok true st₁ => .ok true st₁
      | .ok false st₁ => stuckIrrelColdR mode r fe depth a b st₁
    else stuckIrrelColdR mode r fe depth a b st
  | .fvar i _, .fvar j _ =>
    if i == j then .ok true st
    else stuckIrrelColdR mode r fe depth a b st
  | .lit (.strVal s), .app (.const cO []) _ =>
    if cO == stringOfListName && strOk then
      r.defeq depth (strLitToConstructor s) b st
    else stuckIrrelColdR mode r fe depth a b st
  | .app (.const cO []) _, .lit (.strVal s) =>
    if cO == stringOfListName && strOk then
      r.defeq depth a (strLitToConstructor s) st
    else stuckIrrelColdR mode r fe depth a b st
  | _, _ => defeqStuckColdR mode r fe depth a b st

private theorem defeqStuckIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (strOk : Bool) (depth : Nat) (a b : Expr md) (st : CState md) :
    (defeqStuckIFastR mode r fe strOk depth a b st).toExcept =
      defeqStuckIFast mode r.toCoreFnsI fe strOk depth a b st := by
  cases a with
  | lit l =>
    cases l with
    | strVal s =>
      cases b with
      | app fO x =>
        cases fO with
        | const cO usO =>
          cases usO with
          | nil =>
            unfold defeqStuckIFastR defeqStuckIFast
            dsimp only
            by_cases hc : (cO == stringOfListName && strOk) = true
            · rw [ite_eq_left hc, ite_eq_left hc]; rfl
            · rw [ite_eq_right hc, ite_eq_right hc]; exact BRes.toExcept_ofExcept _
          | cons _ _ => exact BRes.toExcept_ofExcept _
        | _ => exact BRes.toExcept_ofExcept _
      | _ => exact BRes.toExcept_ofExcept _
    | natVal _ => exact BRes.toExcept_ofExcept _
  | fvar i _ =>
    cases b with
    | fvar j _ =>
      unfold defeqStuckIFastR defeqStuckIFast defeqStuckI
      dsimp only
      by_cases hij : (i == j) = true
      · rw [ite_eq_left hij, ite_eq_left hij]; rfl
      · rw [ite_eq_right hij, ite_eq_right hij]; exact BRes.toExcept_ofExcept _
    | _ => exact BRes.toExcept_ofExcept _
  | const n us =>
    cases b with
    | const n' us' =>
      unfold defeqStuckIFastR defeqStuckIFast defeqStuckI
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      by_cases hnn : n = n'
      · rw [ite_eq_left (beq_iff_eq.mpr hnn), ite_eq_left hnn]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [← isEquivListLMR_toExcept]
        cases isEquivListLMR us us' st with
        | err _ | none _ => rfl
        | some ok st₁ =>
          dsimp only [liftFueledBRes, OptBRes.toExcept, Except.bind, liftFueled,
            pure, StateT.pure]
          cases ok with
          | true => rfl
          | false => exact BRes.toExcept_ofExcept _
      · rw [ite_eq_right (fun h => hnn (beq_iff_eq.mp h)), ite_eq_right hnn]
        exact BRes.toExcept_ofExcept _
    | _ => exact BRes.toExcept_ofExcept _
  | app f₁ x₁ =>
    cases b with
    | lit l =>
      cases l with
      | strVal s =>
        cases f₁ with
        | const cO usO =>
          cases usO with
          | nil =>
            unfold defeqStuckIFastR defeqStuckIFast
            dsimp only
            by_cases hc : (cO == stringOfListName && strOk) = true
            · rw [ite_eq_left hc, ite_eq_left hc]; rfl
            · rw [ite_eq_right hc, ite_eq_right hc]; exact BRes.toExcept_ofExcept _
          | cons _ _ => exact BRes.toExcept_ofExcept _
        | _ => exact BRes.toExcept_ofExcept _
      | natVal _ =>
        cases f₁ with
        | const cO usO => cases usO <;> exact BRes.toExcept_ofExcept _
        | _ => exact BRes.toExcept_ofExcept _
    | app f₂ x₂ =>
      have hfast : defeqStuckIFast mode r.toCoreFnsI fe strOk depth (.app f₁ x₁) (.app f₂ x₂) st =
          defeqStuckI mode r.toCoreFnsI fe depth (.app f₁ x₁) (.app f₂ x₂) st := by
        cases f₁ with
        | const cO usO => cases usO <;> rfl
        | _ => rfl
      rw [hfast]
      unfold defeqStuckIFastR defeqStuckI
      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
      by_cases hlen : (Expr.appSpineLen (.app f₁ x₁) 0 == Expr.appSpineLen (.app f₂ x₂) 0) = true
      · rw [ite_eq_left hlen, ite_eq_left hlen]
        dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
        rw [toCoreFnsI_defeq]
        cases r.defeq depth (Expr.getAppFn (.app f₁ x₁)) (Expr.getAppFn (.app f₂ x₂)) st with
        | err _ => rfl
        | ok ok st₁ =>
          dsimp only [BRes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          cases ok with
          | false => exact BRes.toExcept_ofExcept _
          | true =>
            rw [ite_eq_left rfl]
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
            rw [← defEqAppArgsIR_toExcept]
            cases defEqAppArgsIR r depth (.app f₁ x₁) (.app f₂ x₂) st₁ with
            | err _ => rfl
            | ok eqv st₂ =>
              dsimp only [BRes.toExcept, Except.bind]
              cases eqv with
              | true => rfl
              | false => exact BRes.toExcept_ofExcept _
      · rw [ite_eq_right hlen, ite_eq_right hlen]
        exact BRes.toExcept_ofExcept _
    | _ =>
      cases f₁ with
      | const cO usO => cases usO <;> exact BRes.toExcept_ofExcept _
      | _ => exact BRes.toExcept_ofExcept _
  | _ => exact BRes.toExcept_ofExcept _

/-- Single-allocation twin of `defeqBodyNoEqIFast`: fuses `boolTrueShortcutI`,
inlines `quickDefEqIR`/`propIrrelIR`/`defeqProjPairIR` fast paths, and runs
`lazyDeltaReductionIFastR`/`defeqStuckIFastR` with 1 alloc vs 2–3! -/
@[specialize mode md r] def defeqBodyNoEqIFastR (r : FastFns md) (fe : @& FEnv md)
    (natOk strOk : Bool) (depth : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  let cont (st₀ : CState md) : BRes md :=
    match r.whnfCore true depth a st₀ with
    | .err err => .err err
    | .ok a' st₁ =>
      match r.whnfCore true depth b st₁ with
      | .err err => .err err
      | .ok b' st₂ =>
        match quickDefEqIR mode r depth a' b' st₂ with
        | .err err => .err err
        | .some v st₃ => .ok v st₃
        | .none st₃ =>
          match propIrrelIR r fe depth a' b' st₃ with
          | .err err => .err err
          | .ok true st₄ => .ok true st₄
          | .ok false st₄ =>
            match lazyDeltaReductionIFastR mode r fe natOk depth defeqLoopFuel a' b' st₄ with
            | .err err => .err err
            | .verdict v st₅ => .ok v st₅
            | .unknown a₁ b₁ st₅ =>
              match defeqProjPairIR mode r fe depth a₁ b₁ st₅ with
              | .err err => .err err
              | .ok true st₆ => .ok true st₆
              | .ok false st₆ =>
                if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
                  defeqStuckIFastR mode r fe strOk depth a₁ b₁ st₆
                else
                  match r.whnfCore false depth a₁ st₆ with
                  | .err err => .err err
                  | .ok a₂ st₇ =>
                    match r.whnfCore false depth b₁ st₇ with
                    | .err err => .err err
                    | .ok b₂ st₈ =>
                      if a₂ == a₁ && b₂ == b₁ then
                        defeqStuckIFastR mode r fe strOk depth a₁ b₁ st₈
                      else r.defeq depth a₂ b₂ st₈
  if Expr.isBoolTrue b && !Expr.hasFvar a then
    match r.whnf depth a st with
    | .err err => .err err
    | .ok w st₁ =>
      if Expr.isBoolTrue w then .ok true st₁
      else cont st₁
  else cont st

private theorem defeqBodyNoEqIFastR_toExcept (r : FastFns md) (fe : FEnv md)
    (natOk strOk : Bool) (depth : Nat) (a b : Expr md) (st : CState md) :
    (defeqBodyNoEqIFastR mode r fe natOk strOk depth a b st).toExcept =
      defeqBodyNoEqIFast mode r.toCoreFnsI fe natOk strOk depth a b st := by
  have hcont : ∀ (st₀ : CState md),
      BRes.toExcept (match r.whnfCore true depth a st₀ with
      | .err err => .err err
      | .ok a' st₁ =>
        match r.whnfCore true depth b st₁ with
        | .err err => .err err
        | .ok b' st₂ =>
          match quickDefEqIR mode r depth a' b' st₂ with
          | .err err => .err err
          | .some v st₃ => .ok v st₃
          | .none st₃ =>
            match propIrrelIR r fe depth a' b' st₃ with
            | .err err => .err err
            | .ok true st₄ => .ok true st₄
            | .ok false st₄ =>
              match lazyDeltaReductionIFastR mode r fe natOk depth defeqLoopFuel a' b' st₄ with
              | .err err => .err err
              | .verdict v st₅ => .ok v st₅
              | .unknown a₁ b₁ st₅ =>
                match defeqProjPairIR mode r fe depth a₁ b₁ st₅ with
                | .err err => .err err
                | .ok true st₆ => .ok true st₆
                | .ok false st₆ =>
                  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
                    defeqStuckIFastR mode r fe strOk depth a₁ b₁ st₆
                  else
                    match r.whnfCore false depth a₁ st₆ with
                    | .err err => .err err
                    | .ok a₂ st₇ =>
                      match r.whnfCore false depth b₁ st₇ with
                      | .err err => .err err
                      | .ok b₂ st₈ =>
                        if a₂ == a₁ && b₂ == b₁ then
                          defeqStuckIFastR mode r fe strOk depth a₁ b₁ st₈
                        else r.defeq depth a₂ b₂ st₈) =
      (do
        let a' ← r.toCoreFnsI.whnfCore true depth a
        let b' ← r.toCoreFnsI.whnfCore true depth b
        match ← quickDefEqI mode r.toCoreFnsI depth a' b' with
        | some v => pure v
        | none =>
        if ← propIrrelI r.toCoreFnsI fe depth a' b' then pure true else
        match ← lazyDeltaReductionIFast mode r.toCoreFnsI fe natOk depth defeqLoopFuel a' b' with
        | .verdict v => pure v
        | .unknown a₁ b₁ =>
        if ← defeqProjPairI mode r.toCoreFnsI fe depth a₁ b₁ then pure true else
        if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
          defeqStuckIFast mode r.toCoreFnsI fe strOk depth a₁ b₁ else
        let a₂ ← r.toCoreFnsI.whnfCore false depth a₁
        let b₂ ← r.toCoreFnsI.whnfCore false depth b₁
        if a₂ == a₁ && b₂ == b₁ then defeqStuckIFast mode r.toCoreFnsI fe strOk depth a₁ b₁
        else r.toCoreFnsI.defeq depth a₂ b₂) st₀ := by
    intro st₀
    dsimp only [bind, StateT.bind, pure, StateT.pure]
    rw [toCoreFnsI_whnfCore]
    cases r.whnfCore true depth a st₀ with
    | err _ => rfl
    | ok a' st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      rw [toCoreFnsI_whnfCore]
      cases r.whnfCore true depth b st₁ with
      | err _ => rfl
      | ok b' st₂ =>
        dsimp only [ERes.toExcept, Except.bind]
        rw [← quickDefEqIR_toExcept]
        cases quickDefEqIR mode r depth a' b' st₂ with
        | err _ | some _ _ => rfl
        | none st₃ =>
          dsimp only [OptBRes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
          rw [← propIrrelIR_toExcept]
          cases propIrrelIR r fe depth a' b' st₃ with
          | err _ => rfl
          | ok okP st₄ =>
            dsimp only [BRes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
            cases okP with
            | true => rfl
            | false =>
              rw [ite_eq_right Bool.false_ne_true]
              dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
              rw [← lazyDeltaReductionIFastR_toExcept]
              cases lazyDeltaReductionIFastR mode r fe natOk depth defeqLoopFuel a' b' st₄ with
              | err _ | verdict _ _ => rfl
              | unknown a₁ b₁ st₅ =>
                dsimp only [LazyResR.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                rw [← defeqProjPairIR_toExcept]
                cases defeqProjPairIR mode r fe depth a₁ b₁ st₅ with
                | err _ => rfl
                | ok okProj st₆ =>
                  dsimp only [BRes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                  cases okProj with
                  | true => rfl
                  | false =>
                    rw [ite_eq_right Bool.false_ne_true]
                    dsimp only
                    by_cases hnp : (!(Expr.headIsProj a₁) && !(Expr.headIsProj b₁)) = true
                    · rw [ite_eq_left hnp, ite_eq_left hnp]
                      exact defeqStuckIFastR_toExcept mode r fe strOk depth a₁ b₁ st₆
                    · rw [ite_eq_right hnp, ite_eq_right hnp]
                      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
                      rw [toCoreFnsI_whnfCore]
                      cases r.whnfCore false depth a₁ st₆ with
                      | err _ => rfl
                      | ok a₂ st₇ =>
                        dsimp only [ERes.toExcept, Except.bind, bind, StateT.bind, pure, StateT.pure]
                        rw [toCoreFnsI_whnfCore]
                        cases r.whnfCore false depth b₁ st₇ with
                        | err _ => rfl
                        | ok b₂ st₈ =>
                          dsimp only [ERes.toExcept, Except.bind]
                          by_cases hsame : (a₂ == a₁ && b₂ == b₁) = true
                          · rw [ite_eq_left hsame, ite_eq_left hsame]
                            exact defeqStuckIFastR_toExcept mode r fe strOk depth a₁ b₁ st₈
                          · rw [ite_eq_right hsame, ite_eq_right hsame]; rfl
  unfold defeqBodyNoEqIFastR defeqBodyNoEqIFast boolTrueShortcutI
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  by_cases hbt : (Expr.isBoolTrue b && !Expr.hasFvar a) = true
  · rw [ite_eq_left hbt, ite_eq_left hbt]
    dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rw [toCoreFnsI_whnf]
    cases r.whnf depth a st with
    | err _ => rfl
    | ok w st₁ =>
      dsimp only [ERes.toExcept, Except.bind]
      cases Expr.isBoolTrue w with
      | true => rfl
      | false => exact hcont st₁
  · rw [ite_eq_right hbt, ite_eq_right hbt]
    exact hcont st

/-! ### Stage E: Single-allocation per-field memo stores & `fast*R` mutual tower -/

@[noinline, specialize md] def storeDefeqCR (a b : Expr md) (r : Bool) (st : CState md) :
    BRes md :=
  let mp := st.defeqC
  let st := { st with defeqC := ∅ }
  .ok r { st with defeqC := mp.insert a b r }

@[noinline, specialize md] def storeWhnfCoreCR (e r : Expr md) (st : CState md) : ERes md :=
  let mp := st.whnfCoreC
  let st := { st with whnfCoreC := ∅ }
  .ok r { st with whnfCoreC := mp.insert e r }

@[noinline, specialize md] def storeWhnfCR (e r : Expr md) (st : CState md) : ERes md :=
  let mp := st.whnfC
  let st := { st with whnfC := ∅ }
  .ok r { st with whnfC := mp.insert e r }

@[noinline, specialize md] def storeInferCR (e r : Expr md) (st : CState md) : ERes md :=
  let mp := st.inferC
  let st := { st with inferC := ∅ }
  .ok r { st with inferC := mp.insert e r }

@[noinline, specialize md] def storeInferIOCR (e r : Expr md) (st : CState md) : ERes md :=
  let mp := st.inferIOC
  let st := { st with inferIOC := ∅ }
  .ok r { st with inferIOC := mp.insert e r }

@[noinline, specialize md] def storeAnnotCR (e r : Expr md) (st : CState md) : ERes md :=
  let mp := st.annotC
  let st := { st with annotC := ∅ }
  .ok r { st with annotC := mp.insert e r }

/-- Single-allocation `defeq` memo wrapper: 1 16-byte `BRes.ok` on hit/eq,
direct tail-call to `storeDefeqCR` on miss. -/
@[inline] def memoDefeqIR (f : Nat → Expr md → Expr md → CState md → BRes md)
    (d : Nat) (a b : Expr md) (st : CState md) : BRes md :=
  if a == b then .ok true st
  else
    match getDefeqC st.defeqC a b with
    | 2 => .ok true st
    | 1 => .ok false st
    | _ =>
      match f d a b st with
      | .ok r st₁ => storeDefeqCR a b r st₁
      | .err err => .err err

private theorem memoDefeqIR_toExcept (f : Nat → Expr md → Expr md → CState md → BRes md)
    (g : Nat → Expr md → Expr md → (CheckCM md) Bool)
    (d : Nat) (a b : Expr md) (st : CState md)
    (hfg : ¬ (a == b) = true → ∀ st', (f d a b st').toExcept = g d a b st') :
    (memoDefeqIR f d a b st).toExcept = memoDefeqI g d a b st := by
  unfold memoDefeqIR memoDefeqI memoBI
  by_cases heq : (a == b) = true
  · simp only [heq, ↓reduceIte]; rfl
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [bind, StateT.bind, get, getThe, MonadState.get, MonadStateOf.get, StateT.get,
      modifyGet, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      modify, pure, StateT.pure, Except.bind, Except.pure]
    rw [← getDefeqC_eq st.defeqC a b]
    generalize getDefeqC st.defeqC a b = hit
    split
    · rfl
    · rfl
    · next h2 h1 =>
      symm
      split
      · exact absurd rfl h2
      · exact absurd rfl h1
      · symm
        dsimp only [bind, StateT.bind, modify, modifyGet, MonadState.modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.bind, Except.pure]
        rw [← hfg heq st]
        cases f d a b st with
        | err _ => rfl
        | ok r st₁ => rfl

@[inline] def memoWhnfCoreFullR (f : Nat → Expr md → CState md → ERes md)
    (d : Nat) (e : Expr md) (st : CState md) : ERes md :=
  match st.whnfCoreC[e]? with
  | some r => .ok r st
  | none =>
    match f d e st with
    | .ok r st₁ => storeWhnfCoreCR e r st₁
    | .err err => .err err

@[noinline, specialize md] def memoWhnfCoreFullColdR (f : Nat → Expr md → CState md → ERes md)
    (d : Nat) (e : Expr md) (st : CState md) : ERes md :=
  memoWhnfCoreFullR f d e st

private theorem memoWhnfCoreFullR_toExcept (f : Nat → Expr md → CState md → ERes md)
    (g : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) (st : CState md)
    (hfg : (f d e st).toExcept = g d e st) :
    (memoWhnfCoreFullR f d e st).toExcept =
      memoEI (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp }) g d e st := by
  unfold memoWhnfCoreFullR memoEI
  dsimp only [bind, StateT.bind, get, getThe, MonadState.get, MonadStateOf.get, StateT.get,
    modify, pure, StateT.pure, Except.bind, Except.pure]
  cases st.whnfCoreC[e]? with
  | some _ => rfl
  | none =>
    dsimp only [bind, StateT.bind, modify, pure, StateT.pure, Except.bind, Except.pure]
    rw [← hfg]
    cases f d e st <;> rfl

@[inline] def memoWhnfR (f : Nat → Expr md → CState md → ERes md)
    (d : Nat) (e : Expr md) (st : CState md) : ERes md :=
  match st.whnfC[e]? with
  | some r => .ok r st
  | none =>
    match f d e st with
    | .ok r st₁ => storeWhnfCR e r st₁
    | .err err => .err err

@[noinline, specialize md] def memoWhnfColdR (fe : @& FEnv md)
    (f : Nat → Expr md → CState md → ERes md) (d : Nat) (e : Expr md) (st : CState md) :
    ERes md :=
  if isWhnfStuck fe e then .ok e st
  else memoWhnfR f d e st

private theorem memoWhnfR_toExcept (f : Nat → Expr md → CState md → ERes md)
    (g : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) (st : CState md)
    (hfg : (f d e st).toExcept = g d e st) :
    (memoWhnfR f d e st).toExcept =
      memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) g d e st := by
  unfold memoWhnfR memoEI
  dsimp only [bind, StateT.bind, get, getThe, MonadState.get, MonadStateOf.get, StateT.get,
    modify, pure, StateT.pure, Except.bind, Except.pure]
  cases st.whnfC[e]? with
  | some _ => rfl
  | none =>
    dsimp only [bind, StateT.bind, modify, pure, StateT.pure, Except.bind, Except.pure]
    rw [← hfg]
    cases f d e st <;> rfl

@[noinline, specialize md] def memoWhnfSelfR (d : Nat) (e : Expr md) (st : CState md) : ERes md :=
  memoWhnfR (fun _ _ st => .ok e st) d e st

private theorem memoWhnfSelfR_toExcept (d : Nat) (e : Expr md) (st : CState md) :
    (memoWhnfSelfR d e st).toExcept =
      memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) (fun _ _ => pure e) d e st :=
  memoWhnfR_toExcept _ _ d e st rfl

@[inline] def memoInferR (f : Nat → Expr md → CState md → ERes md)
    (d : Nat) (e : Expr md) (st : CState md) : ERes md :=
  match e with
  | .sort u => .ok (Expr.sort (.succ u)) st
  | .fvar idx ty => if idx < d then .ok ty st else .err (.invalid "free variable out of scope")
  | _ =>
    match st.inferC[e]? with
    | some r => .ok r st
    | none =>
      match f d e st with
      | .ok r st₁ => storeInferCR e r st₁
      | .err err => .err err

private theorem memoInferR_toExcept (f : Nat → Expr md → CState md → ERes md)
    (g : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) (st : CState md)
    (hfg : (f d e st).toExcept = g d e st) :
    (memoInferR f d e st).toExcept =
      memoInferI (·.inferC) (fun st mp => { st with inferC := mp }) g d e st := by
  have hmemo : ∀ (x : Expr md), (f d x st).toExcept = g d x st →
      ERes.toExcept (match st.inferC[x]? with
        | some r => .ok r st
        | none =>
          match f d x st with
          | .ok r st₁ => storeInferCR x r st₁
          | .err err => .err err) =
      memoEI (·.inferC) (fun st mp => { st with inferC := mp }) g d x st := by
    intro x hx
    unfold memoEI
    dsimp only [bind, StateT.bind, get, getThe, MonadState.get, MonadStateOf.get, StateT.get,
      modify, pure, StateT.pure, Except.bind, Except.pure]
    cases st.inferC[x]? with
    | some _ => rfl
    | none =>
      dsimp only [bind, StateT.bind, modify, pure, StateT.pure, Except.bind, Except.pure]
      rw [← hx]
      cases f d x st <;> rfl
  cases e with
  | sort _ => rfl
  | fvar idx ty =>
    unfold memoInferR memoInferI
    dsimp only
    split <;> rfl
  | _ => exact hmemo _ hfg

@[inline] def memoInferIOR (f : Nat → Expr md → CState md → ERes md)
    (d : Nat) (e : Expr md) (st : CState md) : ERes md :=
  match e with
  | .sort u => .ok (Expr.sort (.succ u)) st
  | .fvar idx ty => if idx < d then .ok ty st else .err (.invalid "free variable out of scope")
  | _ =>
    match st.inferIOC[e]? with
    | some r => .ok r st
    | none =>
      match f d e st with
      | .ok r st₁ => storeInferIOCR e r st₁
      | .err err => .err err

private theorem memoInferIOR_toExcept (f : Nat → Expr md → CState md → ERes md)
    (g : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) (st : CState md)
    (hfg : (f d e st).toExcept = g d e st) :
    (memoInferIOR f d e st).toExcept =
      memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp }) g d e st := by
  have hmemo : ∀ (x : Expr md), (f d x st).toExcept = g d x st →
      ERes.toExcept (match st.inferIOC[x]? with
        | some r => .ok r st
        | none =>
          match f d x st with
          | .ok r st₁ => storeInferIOCR x r st₁
          | .err err => .err err) =
      memoEI (·.inferIOC) (fun st mp => { st with inferIOC := mp }) g d x st := by
    intro x hx
    unfold memoEI
    dsimp only [bind, StateT.bind, get, getThe, MonadState.get, MonadStateOf.get, StateT.get,
      modify, pure, StateT.pure, Except.bind, Except.pure]
    cases st.inferIOC[x]? with
    | some _ => rfl
    | none =>
      dsimp only [bind, StateT.bind, modify, pure, StateT.pure, Except.bind, Except.pure]
      rw [← hx]
      cases f d x st <;> rfl
  cases e with
  | sort _ => rfl
  | fvar idx ty =>
    unfold memoInferIOR memoInferI
    dsimp only
    split <;> rfl
  | _ => exact hmemo _ hfg

@[inline] def memoAnnotFieldR (natOk strOk : Bool)
    (f : Nat → Expr md → CState md → ERes md) (d : Nat) (e : Expr md) (st : CState md) :
    ERes md :=
  match e with
  | .bvar _ | .sort _ | .const .. => .ok e st
  | .fvar idx _ => if idx < d then .ok e st else .err (.invalid "free variable out of scope")
  | .lit (.natVal _) =>
    if natOk then .ok e st
    else .err (.invalid "Nat literal without the Nat basis declarations")
  | .lit (.strVal _) =>
    if strOk then .ok e st
    else .err (.notImplemented "string literals before the String support declarations")
  | _ =>
    match st.annotC[e]? with
    | some r => .ok r st
    | none =>
      match f d e st with
      | .ok r st₁ => storeAnnotCR e r st₁
      | .err err => .err err

private theorem memoAnnotFieldR_toExcept (fe : FEnv md)
    (f : Nat → Expr md → CState md → ERes md)
    (g : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) (st : CState md)
    (hfg : (f d e st).toExcept = g d e st) :
    (memoAnnotFieldR (natLitSupportedF fe) (strLitSupportedF fe) f d e st).toExcept =
      memoAnnotI fe g d e st := by
  have hmemo : ∀ (x : Expr md), (f d x st).toExcept = g d x st →
      ERes.toExcept (match st.annotC[x]? with
        | some r => .ok r st
        | none =>
          match f d x st with
          | .ok r st₁ => storeAnnotCR x r st₁
          | .err err => .err err) =
      memoEI (·.annotC) (fun st mp => { st with annotC := mp }) g d x st := by
    intro x hx
    unfold memoEI
    dsimp only [bind, StateT.bind, get, getThe, MonadState.get, MonadStateOf.get, StateT.get,
      modify, pure, StateT.pure, Except.bind, Except.pure]
    cases st.annotC[x]? with
    | some _ => rfl
    | none =>
      dsimp only [bind, StateT.bind, modify, pure, StateT.pure, Except.bind, Except.pure]
      rw [← hx]
      cases f d x st <;> rfl
  cases e with
  | bvar _ | sort _ | const _ _ => rfl
  | fvar _ _ =>
    unfold memoAnnotFieldR memoAnnotI
    dsimp only
    split <;> rfl
  | lit l =>
    cases l <;> (unfold memoAnnotFieldR memoAnnotI; dsimp only; split <;> rfl)
  | _ => exact hmemo _ hfg

/-- Single-allocation inline slow-path helper for 1-arg β-reduction when `!mode.betaSkip mb.pw`. -/
@[inline] def beta1SlowR (r : FastFns md) (fe : @& FEnv md)
    (c : Bool) (d : Nat) (ty body a e : Expr md) (st : CState md) : ERes md :=
  match r.inferIO d a st with
  | .err err => .err err
  | .ok ta st₁ =>
    match r.defeq d ta ty st₁ with
    | .err err => .err err
    | .ok true st₂ =>
      let e' := Expr.instantiate1C body a 0
      match e' with
      | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e' st₂
      | _ => whnfCoreLoopRR mode r fe c d (whnfCoreLoopFuel - 1) e' st₂
    | .ok false st₂ => .ok e st₂

mutual
@[specialize mode md] def fastWhnfCoreR (fe : @& FEnv md) (natOk strOk : Bool) :
    Nat → Bool → Nat → Expr md → CState md → ERes md
  | 0, _, _, _, _ => .err (.internal "fuel exhausted: whnfCore")
  | 1, c, d, e, st =>
    let r : FastFns md :=
      { whnfCore := fastWhnfCoreR fe natOk strOk 0
        whnf := fastWhnfR fe natOk strOk 0
        infer := fastInferR fe natOk strOk 0
        defeq := fastDefeqR fe natOk strOk 0
        annotate := fastAnnotateR fe natOk strOk 0
        inferIO := fastInferIOR fe natOk strOk 0 }
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e st
    | .app g _ =>
      match Expr.getAppFn g with
      | .sort _ | .fvar .. | .forallE .. | .lit _ => .ok e st
      | .const .. => whnfCoreLoopRR mode r fe c d whnfCoreLoopFuel e st
      | _ => if c then whnfCoreLoopRR mode r fe true d whnfCoreLoopFuel e st
             else memoWhnfCoreFullColdR (fun d e st => whnfCoreLoopRR mode r fe false d whnfCoreLoopFuel e st) d e st
    | .proj .. =>
      if c then whnfCoreLoopRR mode r fe true d whnfCoreLoopFuel e st
      else memoWhnfCoreFullColdR (fun d e st => whnfCoreLoopRR mode r fe false d whnfCoreLoopFuel e st) d e st
    | _ => whnfCoreLoopRR mode r fe c d whnfCoreLoopFuel e st
  | fuel + 2, c, d, e, st =>
    let runCoreMemo : Unit → ERes md := fun _ =>
      let body := fun d e st =>
        whnfCoreLoopRR mode
          { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
            whnf := fastWhnfR fe natOk strOk (fuel + 1)
            infer := fastInferR fe natOk strOk (fuel + 1)
            defeq := fastDefeqR fe natOk strOk (fuel + 1)
            annotate := fastAnnotateR fe natOk strOk (fuel + 1)
            inferIO := fastInferIOR fe natOk strOk (fuel + 1) } fe c d whnfCoreLoopFuel e st
      if c then body d e st else memoWhnfCoreFullR body d e st
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e st
    | .app g a =>
      match g with
      | .lam ty body mb =>
        let runBeta := fun d _ st =>
          if mode.betaSkip mb.pw then
            let e' := Expr.instantiate1C body a 0
            match e' with
            | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e' st
            | _ =>
              let r : FastFns md :=
                { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
                  whnf := fastWhnfR fe natOk strOk (fuel + 1)
                  infer := fastInferR fe natOk strOk (fuel + 1)
                  defeq := fastDefeqR fe natOk strOk (fuel + 1)
                  annotate := fastAnnotateR fe natOk strOk (fuel + 1)
                  inferIO := fastInferIOR fe natOk strOk (fuel + 1) }
              whnfCoreLoopRR mode r fe c d (whnfCoreLoopFuel - 1) e' st
          else
            beta1SlowR mode
              { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
                whnf := fastWhnfR fe natOk strOk (fuel + 1)
                infer := fastInferR fe natOk strOk (fuel + 1)
                defeq := fastDefeqR fe natOk strOk (fuel + 1)
                annotate := fastAnnotateR fe natOk strOk (fuel + 1)
                inferIO := fastInferIOR fe natOk strOk (fuel + 1) }
              fe c d ty body a e st
        if c then runBeta d e st else memoWhnfCoreFullR runBeta d e st
      | _ =>
        match Expr.getAppFn g with
        | .sort _ | .fvar .. | .forallE .. | .lit _ => .ok e st
        | .const cn us =>
          fe.withFind? cn (fun _ => .ok e st) fun ci =>
            match ci with
            | .recInfo cv mI rP rules =>
              let r : FastFns md :=
                { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
                  whnf := fastWhnfR fe natOk strOk (fuel + 1)
                  infer := fastInferR fe natOk strOk (fuel + 1)
                  defeq := fastDefeqR fe natOk strOk (fuel + 1)
                  annotate := fastAnnotateR fe natOk strOk (fuel + 1)
                  inferIO := fastInferIOR fe natOk strOk (fuel + 1) }
              (whnfStuckRecRR mode r fe c d (whnfCoreLoopFuel - 1) cn us cv mI rP rules e st).run
                (whnfCoreLoopRR mode r fe c d (whnfCoreLoopFuel - 1))
            | _ => .ok e st
        | _ => runCoreMemo ()
    | .proj .. => runCoreMemo ()
    | _ =>
      whnfCoreLoopRR mode
        { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
          whnf := fastWhnfR fe natOk strOk (fuel + 1)
          infer := fastInferR fe natOk strOk (fuel + 1)
          defeq := fastDefeqR fe natOk strOk (fuel + 1)
          annotate := fastAnnotateR fe natOk strOk (fuel + 1)
          inferIO := fastInferIOR fe natOk strOk (fuel + 1) } fe c d whnfCoreLoopFuel e st
termination_by fuel _ _ _ _ => fuel

@[specialize mode md] def fastWhnfR (fe : @& FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → CState md → ERes md
  | 0, _, _, _ => .err (.internal "fuel exhausted: whnf")
  | 1, d, e, st =>
    memoWhnfColdR fe
      (fun d e st => whnfBodyIFastR
        { whnfCore := fastWhnfCoreR fe natOk strOk 0
          whnf := fastWhnfR fe natOk strOk 0
          infer := fastInferR fe natOk strOk 0
          defeq := fastDefeqR fe natOk strOk 0
          annotate := fastAnnotateR fe natOk strOk 0
          inferIO := fastInferIOR fe natOk strOk 0 } fe natOk d e st) d e st
  | fuel + 2, d, e, st =>
    let runBody : Unit → ERes md := fun _ =>
      memoWhnfR
        (fun d e st => whnfBodyIFastR
          { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
            whnf := fastWhnfR fe natOk strOk (fuel + 1)
            infer := fastInferR fe natOk strOk (fuel + 1)
            defeq := fastDefeqR fe natOk strOk (fuel + 1)
            annotate := fastAnnotateR fe natOk strOk (fuel + 1)
            inferIO := fastInferIOR fe natOk strOk (fuel + 1) } fe natOk d e st) d e st
    let runDefn (c : Key md) (cv : ConstantVal md) (v : Expr md) (us : List Level)
        (isApp : Bool) : ERes md :=
      memoWhnfR
        (fun d e st =>
          match constValAtWithMR c cv v us st with
          | .err err => .err err
          | .ok v' st₁ =>
            let start := if isApp then Expr.reApplySpine v' e else v'
            whnfLoopFastNR
              { whnfCore := fastWhnfCoreR fe natOk strOk (fuel + 1)
                whnf := fastWhnfR fe natOk strOk (fuel + 1)
                infer := fastInferR fe natOk strOk (fuel + 1)
                defeq := fastDefeqR fe natOk strOk (fuel + 1)
                annotate := fastAnnotateR fe natOk strOk (fuel + 1)
                inferIO := fastInferIOR fe natOk strOk (fuel + 1) }
              fe natOk d (whnfLoopFuel - 1) start st₁) d e st
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .lit _ => .ok e st
    | .const c us =>
      fe.withFind? c (fun _ => .ok e st) fun ci =>
        match ci with
        | .defnInfo cv v _ =>
          if sameLen us cv.levelParams then runDefn c cv v us false
          else .ok e st
        | _ => .ok e st
    | .app g _ =>
      match Expr.getAppFn g with
      | .sort _ | .fvar .. | .forallE .. | .lit _ => .ok e st
      | .const c us =>
        let fallback : Unit → ERes md := fun _ =>
          if !us.isEmpty || !isNatReduceKey c then .ok e st
          else runBody ()
        fe.withFind? c fallback fun ci =>
          match ci with
          | .defnInfo cv v _ =>
            if !us.isEmpty || !isNatReduceKey c then
              if sameLen us cv.levelParams then runDefn c cv v us true
              else memoWhnfSelfR d e st
            else runBody ()
          | .recInfo cv mI _ _ =>
            if !(sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0) &&
                (!us.isEmpty || !isNatReduceKey c) then
              memoWhnfSelfR d e st
            else runBody ()
          | _ => fallback ()
      | _ => runBody ()
    | _ => runBody ()
termination_by fuel _ _ _ => fuel

@[specialize mode md] def fastInferR (fe : @& FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → CState md → ERes md
  | 0, _, _, _ => .err (.internal "fuel exhausted: infer")
  | fuel + 1, d, e, st =>
    memoInferR
      (fun d e st => inferBodyIFastR mode
        { whnfCore := fastWhnfCoreR fe natOk strOk fuel
          whnf := fastWhnfR fe natOk strOk fuel
          infer := fastInferR fe natOk strOk fuel
          defeq := fastDefeqR fe natOk strOk fuel
          annotate := fastAnnotateR fe natOk strOk fuel
          inferIO := fastInferIOR fe natOk strOk fuel } fe natOk strOk d e st) d e st
termination_by fuel _ _ _ => fuel

@[specialize mode md] def fastDefeqR (fe : @& FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → Expr md → CState md → BRes md
  | 0, _, _, _, _ => .err (.internal "fuel exhausted: defeq")
  | fuel + 1, d, a, b, st =>
    memoDefeqIR (fun d a b st => defeqBodyNoEqIFastR mode
      { whnfCore := fastWhnfCoreR fe natOk strOk fuel
        whnf := fastWhnfR fe natOk strOk fuel
        infer := fastInferR fe natOk strOk fuel
        defeq := fastDefeqR fe natOk strOk fuel
        annotate := fastAnnotateR fe natOk strOk fuel
        inferIO := fastInferIOR fe natOk strOk fuel } fe natOk strOk d a b st) d a b st
termination_by fuel _ _ _ _ => fuel

@[specialize mode md] def fastAnnotateR (fe : @& FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → CState md → ERes md
  | 0, _, _, _ => .err (.internal "fuel exhausted: annotate")
  | fuel + 1, d, e, st =>
    memoAnnotFieldR natOk strOk
      (fun d e st => ERes.ofExcept (annotateBodyIFast
        (FastFns.toCoreFnsI
          { whnfCore := fastWhnfCoreR fe natOk strOk fuel
            whnf := fastWhnfR fe natOk strOk fuel
            infer := fastInferR fe natOk strOk fuel
            defeq := fastDefeqR fe natOk strOk fuel
            annotate := fastAnnotateR fe natOk strOk fuel
            inferIO := fastInferIOR fe natOk strOk fuel }) fe natOk strOk d e st)) d e st
termination_by fuel _ _ _ => fuel

@[specialize mode md] def fastInferIOR (fe : @& FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → CState md → ERes md
  | 0, _, _, _ => .err (.internal "fuel exhausted: infer")
  | fuel + 1, d, e, st =>
    if mode.ioGate then
      memoInferIOR
        (fun d e st => inferBodyIOIFastR mode
          { whnfCore := fastWhnfCoreR fe natOk strOk fuel
            whnf := fastWhnfR fe natOk strOk fuel
            infer := fastInferIOR fe natOk strOk fuel
            defeq := fastDefeqR fe natOk strOk fuel
            annotate := fastAnnotateR fe natOk strOk fuel
            inferIO := fastInferIOR fe natOk strOk fuel } fe natOk strOk d e st) d e st
    else
      memoInferR
        (fun d e st => inferBodyIFastR mode
          { whnfCore := fastWhnfCoreR fe natOk strOk fuel
            whnf := fastWhnfR fe natOk strOk fuel
            infer := fastInferR fe natOk strOk fuel
            defeq := fastDefeqR fe natOk strOk fuel
            annotate := fastAnnotateR fe natOk strOk fuel
            inferIO := fastInferIOR fe natOk strOk fuel } fe natOk strOk d e st) d e st
termination_by fuel _ _ _ => fuel
end

/-- Public `CheckCM` boundary wrappers (1-line `.toExcept` conversion at the
outer boundary only; all recursive calls stay in `ERes`/`BRes`/`StepRes`).
Marked `@[noinline]` so downstream callers (`Admission`, `CachedEntry*`) do not
re-specialize the 34-function `fast*R` mutual tower at every call site; the hot
`(.verified, .anon)` path is pre-specialized once inside `coreKnotIFastAnonV`. -/
@[noinline] def fastWhnfCore (fe : @& FEnv md) (natOk strOk : Bool)
    (fuel : Nat) (c : Bool) (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  fun st => (fastWhnfCoreR mode fe natOk strOk fuel c d e st).toExcept

@[noinline] def fastWhnf (fe : @& FEnv md) (natOk strOk : Bool)
    (fuel : Nat) (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  fun st => (fastWhnfR mode fe natOk strOk fuel d e st).toExcept

@[noinline] def fastInfer (fe : @& FEnv md) (natOk strOk : Bool)
    (fuel : Nat) (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  fun st => (fastInferR mode fe natOk strOk fuel d e st).toExcept

@[noinline] def fastDefeq (fe : @& FEnv md) (natOk strOk : Bool)
    (fuel : Nat) (d : Nat) (a b : Expr md) : (CheckCM md) Bool :=
  fun st => (fastDefeqR mode fe natOk strOk fuel d a b st).toExcept

@[noinline] def fastAnnotate (fe : @& FEnv md) (natOk strOk : Bool)
    (fuel : Nat) (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  fun st => (fastAnnotateR mode fe natOk strOk fuel d e st).toExcept

@[noinline] def fastInferIO (fe : @& FEnv md) (natOk strOk : Bool)
    (fuel : Nat) (d : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  fun st => (fastInferIOR mode fe natOk strOk fuel d e st).toExcept

set_option warn.classDefReducibility false in
@[inline] def coreKnotIFastGen (fe : FEnv md) (fuel : Nat) : CoreFnsI md :=
  let natOk := natLitSupportedF fe
  let strOk := strLitSupportedAfterNat fe natOk
  { whnfCore := fastWhnfCore mode fe natOk strOk fuel
    whnf := fastWhnf mode fe natOk strOk fuel
    infer := fastInfer mode fe natOk strOk fuel
    defeq := fastDefeq mode fe natOk strOk fuel
    annotate := fastAnnotate mode fe natOk strOk fuel
    inferIO := fastInferIO mode fe natOk strOk fuel }

set_option warn.classDefReducibility false in
/-- Pre-specialized `(.verified, .anon)` entry knot compiled once inside `CoreC`. -/
@[noinline] def coreKnotIFastAnonV (fe : FEnv .anon) (fuel : Nat) : CoreFnsI .anon :=
  let natOk := natLitSupportedF fe
  let strOk := strLitSupportedAfterNat fe natOk
  { whnfCore := fun c d e st => (fastWhnfCoreR .verified fe natOk strOk fuel c d e st).toExcept
    whnf := fun d e st => (fastWhnfR .verified fe natOk strOk fuel d e st).toExcept
    infer := fun d e st => (fastInferR .verified fe natOk strOk fuel d e st).toExcept
    defeq := fun d a b st => (fastDefeqR .verified fe natOk strOk fuel d a b st).toExcept
    annotate := fun d e st => (fastAnnotateR .verified fe natOk strOk fuel d e st).toExcept
    inferIO := fun d e st => (fastInferIOR .verified fe natOk strOk fuel d e st).toExcept }

set_option warn.classDefReducibility false in
@[inline] def coreKnotIFast (fe : FEnv md) (fuel : Nat) : CoreFnsI md :=
  match mode, md, fe with
  | .verified, .anon, fe => coreKnotIFastAnonV fe fuel
  | mode, _, fe => coreKnotIFastGen mode fe fuel

private theorem coreKnotIFast_eq_gen (fe : FEnv md) (fuel : Nat) :
    coreKnotIFast mode fe fuel = coreKnotIFastGen mode fe fuel := by
  cases mode <;> cases md <;> rfl

private theorem reduceNatIFast_none_of_not_natKey (r : CoreFnsI md) (fe : FEnv md)
    (natOk : Bool) (d : Nat) {g a : Expr md} {c : Key md} {us : List Level}
    (hg : Expr.getAppFn g = .const c us)
    (hnot : (!us.isEmpty || !isNatReduceKey c) = true) :
    reduceNatIFast r fe natOk d (.app g a) = pure none := by
  unfold reduceNatIFast
  cases g with
  | const c' us' =>
    cases us' with
    | cons _ _ => rfl
    | nil =>
      simp only [Expr.getAppFn, Expr.const.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hnot
      cases c' with
      | role r => cases r <;> simp_all [isNatReduceKey]
      | id _ | aux _ _ => rfl
  | app g' b' =>
    cases g' with
    | const c' us' =>
      cases us' with
      | cons _ _ => rfl
      | nil =>
        simp only [Expr.getAppFn, Expr.const.injEq] at hg
        rcases hg with ⟨rfl, rfl⟩
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hnot
        have hnone : NatBinOp.ofKey? c' = none := by
          cases c' with
          | role r => cases r <;> simp_all [isNatReduceKey, NatBinOp.ofKey?]
          | id _ | aux _ _ => rfl
        simp only [hnone]
    | _ => rfl
  | _ => rfl

private theorem memoEI_congr_eq (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    {f g : Nat → Expr md → (CheckCM md) (Expr md)} {d : Nat} {e : Expr md}
    (h : f d e = g d e) :
    memoEI get' set' f d e = memoEI get' set' g d e := by
  unfold memoEI; rw [h]

private theorem whnfCoreLoopFast_atom (r : CoreFnsI md) (fe : FEnv md) (c : Bool) (d : Nat)
    (e : Expr md)
    (hatom : (match e with
      | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => true
      | _ => false) = true) :
    whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1) e = pure e := by
  have hfl : whnfCoreLoopFuel - 1 = (whnfCoreLoopFuel - 2) + 1 := by
    unfold whnfCoreLoopFuel; rfl
  rw [hfl, whnfCoreLoopFast, whnfCoreStepR.eq_def]
  cases e <;> first | exact absurd hatom Bool.false_ne_true | (simp only [pure_bind])

private theorem coreKnotIFastGen_eq (fe : FEnv md) :
    ∀ fuel, coreKnotI mode fe fuel = coreKnotIFastGen mode fe fuel
  | 0 => by
    unfold coreKnotI coreKnotIFastGen
    dsimp only
    congr 1 <;> first
      | (funext _ _ _ st; unfold fastWhnfCore; rw [fastWhnfCoreR]; rfl)
      | (funext _ _ _ st; unfold fastDefeq; rw [fastDefeqR]; rfl)
      | (funext _ _ st; first
          | (unfold fastWhnf; rw [fastWhnfR]; rfl)
          | (unfold fastInfer; rw [fastInferR]; rfl)
          | (unfold fastAnnotate; rw [fastAnnotateR]; rfl)
          | (unfold fastInferIO; rw [fastInferIOR]; rfl))
  | fuel + 1 => by
    have ih := coreKnotIFastGen_eq fe fuel
    have hstr : strLitSupportedAfterNat fe (natLitSupportedF fe) = strLitSupportedF fe := rfl
    let rf : FastFns md :=
      { whnfCore := fastWhnfCoreR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        whnf := fastWhnfR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        infer := fastInferR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        defeq := fastDefeqR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        annotate := fastAnnotateR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        inferIO := fastInferIOR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel }
    let rfIO : FastFns md :=
      { whnfCore := fastWhnfCoreR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        whnf := fastWhnfR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        infer := fastInferIOR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        defeq := fastDefeqR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        annotate := fastAnnotateR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
        inferIO := fastInferIOR mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel }
    have hrf : rf.toCoreFnsI = coreKnotI mode fe fuel := by
      rw [ih]; unfold coreKnotIFastGen; dsimp only; rw [hstr]; rfl
    have hrfIO : rfIO.toCoreFnsI = (coreKnotI mode fe fuel).ioView := by
      rw [ih]; unfold coreKnotIFastGen; dsimp only; rw [hstr]; rfl
    unfold coreKnotI coreKnotIFastGen
    dsimp only
    rw [hstr]
    congr 1
    · funext c d e st
      unfold fastWhnfCore
      cases fuel with
      | zero =>
        rw [fastWhnfCoreR.eq_def]
        have hloop : ∀ c' d' e' st',
            (whnfCoreLoopRR mode rf fe c' d' whnfCoreLoopFuel e' st').toExcept =
              whnfCoreBodyI mode (coreKnotI mode fe 0) fe c' d' e' st' := by
          intro c' d' e' st'
          rw [whnfCoreLoopRR_toExcept, hrf, whnfCoreBodyI, whnfCoreLoopI_eq_whnfCoreLoopFast]
        cases c with
        | true =>
          simp only [↓reduceIte, memoWhnfCoreCheapI]
          cases e with
          | app g a =>
            dsimp only
            cases hgf : g.getAppFn
            all_goals try rfl
            all_goals exact (hloop true d (.app g a) st).symm
          | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
          | _ => exact (hloop true d _ st).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, memoWhnfCoreFullI, memoWhnfCoreFullColdR]
          cases e with
          | app g a =>
            dsimp only
            cases hgf : g.getAppFn with
            | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
            | const _ _ => exact (hloop false d (.app g a) st).symm
            | _ =>
              exact (memoWhnfCoreFullR_toExcept _ _ d (.app g a) st (hloop false d (.app g a) st)).symm
          | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
          | proj _ _ _ =>
            exact (memoWhnfCoreFullR_toExcept _ _ d _ st (hloop false d _ st)).symm
          | _ => exact (hloop false d _ st).symm
      | succ fuel' =>
        have hfl : whnfCoreLoopFuel = (whnfCoreLoopFuel - 1) + 1 := by
          unfold whnfCoreLoopFuel; rfl
        have hloop : ∀ c' d' e' st',
            (whnfCoreLoopRR mode rf fe c' d' whnfCoreLoopFuel e' st').toExcept =
              whnfCoreBodyI mode (coreKnotI mode fe (fuel' + 1)) fe c' d' e' st' := by
          intro c' d' e' st'
          rw [whnfCoreLoopRR_toExcept, hrf, whnfCoreBodyI, whnfCoreLoopI_eq_whnfCoreLoopFast]
        have hconst : ∀ (g a : Expr md) (cn : Key md) (us : List Level),
            (∀ ty body mb, g ≠ .lam ty body mb) →
            Expr.getAppFn g = .const cn us →
            ERes.toExcept (fe.withFind? cn (fun _ => .ok (.app g a) st) fun ci =>
              match ci with
              | .recInfo cv mI rP rules =>
                (whnfStuckRecRR mode rf fe c d (whnfCoreLoopFuel - 1) cn us cv mI rP rules (.app g a) st).run
                  (whnfCoreLoopRR mode rf fe c d (whnfCoreLoopFuel - 1))
              | _ => .ok (.app g a) st) =
            whnfCoreBodyI mode (coreKnotI mode fe (fuel' + 1)) fe c d (.app g a) st := by
          intro g a cn us hnl hgf
          rw [FEnv.withFind?_eq]
          cases g with
          | lam ty body mb => exact absurd rfl (hnl ty body mb)
          | _ =>
            conv => rhs; rw [whnfCoreBodyI, whnfCoreLoopI_eq_whnfCoreLoopFast, hfl,
              whnfCoreLoopFast, whnfCoreStepR.eq_def]
            simp only [hgf, isStuckHeadC, ↓reduceIte, whnfStuckR]
            cases fe.find? cn with
            | none => rfl
            | some ci =>
              cases ci with
              | recInfo cv mI rP rules =>
                dsimp only [bind, StateT.bind]
                rw [StepRes.run_toExcept _ _ (fun e' st' => by
                  rw [whnfCoreLoopRR_toExcept, hrf])]
                rw [whnfStuckRecRR_toExcept, hrf]
                have hbind : ∀ (x : Except (CheckError md) (LoopStep (Expr md) × CState md))
                    (f : Expr md → CState md → Except (CheckError md) (Expr md × CState md)),
                    Except.bind x (fun p => LoopStep.run f p.1 p.2) =
                    Except.bind x (fun p => (match p.1 with | .next e' => f e' | .done v => StateT.pure v) p.2) := by
                  intro x f; cases x with | error _ => rfl | ok p => rcases p with ⟨ls, st₁⟩; cases ls <;> rfl
                dsimp only [pure]
                exact hbind _ _
              | _ => rfl
        have hbeta1 : ∀ (ty body : Expr md) (mb : BinderMeta) (a : Expr md) (st' : CState md),
            ERes.toExcept (if mode.betaSkip mb.pw then
              let e' := Expr.instantiate1C body a 0
              match e' with
              | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e' st'
              | _ => whnfCoreLoopRR mode rf fe c d (whnfCoreLoopFuel - 1) e' st'
            else
              beta1SlowR mode rf fe c d ty body a (.app (.lam ty body mb) a) st') =
            whnfCoreBodyI mode (coreKnotI mode fe (fuel' + 1)) fe c d (.app (.lam ty body mb) a) st' := by
          intro ty body mb a st'
          conv => rhs; rw [whnfCoreBodyI, whnfCoreLoopI_eq_whnfCoreLoopFast, hfl,
            whnfCoreLoopFast, whnfCoreStepR.eq_def]
          dsimp only
          have hwcLam : (coreKnotI mode fe (fuel' + 1)).whnfCore c d (.lam ty body mb) =
              pure (.lam ty body mb) := by
            cases c <;> rfl
          rw [hwcLam, pure_bind]
          have hcont : ∀ (e' : Expr md) (st'' : CState md),
              ERes.toExcept (match e' with
              | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => .ok e' st''
              | _ => whnfCoreLoopRR mode rf fe c d (whnfCoreLoopFuel - 1) e' st'') =
              whnfCoreLoopFast mode (coreKnotI mode fe (fuel' + 1)) fe c d (whnfCoreLoopFuel - 1) e' st'' := by
            intro e' st''
            cases e' with
            | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
              rw [whnfCoreLoopFast_atom mode _ fe c d _ rfl]; rfl
            | _ => rw [whnfCoreLoopRR_toExcept, hrf]
          cases hms : mode.betaSkip mb.pw with
          | true =>
            simp only [hms, ↓reduceIte]
            exact hcont (Expr.instantiate1C body a 0) st'
          | false =>
            simp only [hms, Bool.false_eq_true, ↓reduceIte, beta1SlowR]
            dsimp only [bind, StateT.bind, pure, StateT.pure]
            have hinf : (coreKnotI mode fe (fuel' + 1)).inferIO d a st' =
                (rf.inferIO d a st').toExcept := by
              rw [← hrf]; rfl
            rw [hinf]
            cases rf.inferIO d a st' with
            | err _ => rfl
            | ok ta st₁ =>
              dsimp only [ERes.toExcept, Except.bind]
              have hdef : (coreKnotI mode fe (fuel' + 1)).defeq d ta ty st₁ =
                  (rf.defeq d ta ty st₁).toExcept := by
                rw [← hrf]; rfl
              rw [hdef]
              cases rf.defeq d ta ty st₁ with
              | err _ => rfl
              | ok ok st₂ =>
                dsimp only [BRes.toExcept, Except.bind]
                cases ok with
                | true => exact hcont (Expr.instantiate1C body a 0) st₂
                | false => rfl
        rw [fastWhnfCoreR.eq_def]
        cases c with
        | true =>
          simp only [↓reduceIte, memoWhnfCoreCheapI]
          cases e with
          | app g a =>
            cases g with
            | lam ty body mb => exact (hbeta1 ty body mb a st).symm
            | _ =>
              dsimp only
              cases hgf : Expr.getAppFn _ with
              | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
              | const cn us => exact (hconst _ a cn us (fun _ _ _ h => by cases h) hgf).symm
              | _ => exact (hloop true d _ st).symm
          | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
          | _ => exact (hloop true d _ st).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, memoWhnfCoreFullI]
          cases e with
          | app g a =>
            cases g with
            | lam ty body mb =>
              exact (memoWhnfCoreFullR_toExcept _ _ d (.app (.lam ty body mb) a) st
                (hbeta1 ty body mb a st)).symm
            | _ =>
              dsimp only
              cases hgf : Expr.getAppFn _ with
              | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
              | const cn us => exact (hconst _ a cn us (fun _ _ _ h => by cases h) hgf).symm
              | _ => exact (memoWhnfCoreFullR_toExcept _ _ d _ st (hloop false d _ st)).symm
          | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
          | proj _ _ _ => exact (memoWhnfCoreFullR_toExcept _ _ d _ st (hloop false d _ st)).symm
          | _ => exact (hloop false d _ st).symm
    · funext d e st
      unfold fastWhnf
      have hwb : ∀ d' e' st',
          (whnfBodyIFastR rf fe (natLitSupportedF fe) d' e' st').toExcept =
            whnfBodyI (coreKnotI mode fe fuel) fe d' e' st' := by
        intro d' e' st'
        rw [whnfBodyIFastR_toExcept, hrf, whnfBodyIFast_eq]
      cases fuel with
      | zero =>
        rw [fastWhnfR.eq_def]
        unfold memoWhnfColdR memoWhnfI
        dsimp only
        by_cases hst : isWhnfStuck fe e = true
        · rw [ite_eq_left hst, ite_eq_left hst]; rfl
        · rw [ite_eq_right hst, ite_eq_right hst]
          exact (memoWhnfR_toExcept _ _ d e st (hwb d e st)).symm
      | succ fuel' =>
        rw [fastWhnfR.eq_def]
        have hrunDefn : ∀ (c : Key md) (cv : ConstantVal md) (v : Expr md) (us : List Level)
            (mkStart : Expr md → Expr md) (st' : CState md),
            ERes.toExcept (match constValAtWithMR c cv v us st' with
            | .err err => .err err
            | .ok v' st₁ =>
              whnfLoopFastNR rf fe (natLitSupportedF fe) d (whnfLoopFuel - 1)
                (mkStart v') st₁) =
            (do
              let v' ← constValAtWithM c cv v us
              whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe (natLitSupportedF fe) d
                (whnfLoopFuel - 1) (mkStart v')) st' := by
          intro c cv v us mkStart st'
          dsimp only [bind, StateT.bind]
          rw [← constValAtWithMR_toExcept]
          cases constValAtWithMR c cv v us st' with
          | err _ => rfl
          | ok v' st₁ =>
            dsimp only [Except.bind]
            rw [whnfLoopFastNR_toExcept, hrf]; rfl
        cases e with
        | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | lit _ =>
          simp only [memoWhnfI, isWhnfStuck, ↓reduceIte]; rfl
        | const c us =>
          unfold memoWhnfI isWhnfStuck
          dsimp only
          rw [FEnv.withFind?_eq]
          cases hfc : fe.find? c with
          | none => rfl
          | some ci =>
            cases ci with
            | defnInfo cv v hint =>
              dsimp only
              by_cases hlen : sameLen us cv.levelParams = true
              · have hlen' : (us.length == cv.levelParams.length) = true := by
                  rw [← sameLen_eq]; exact hlen
                have hne : (us.length != cv.levelParams.length) = false := by
                  simp [bne, hlen']
                rw [ite_eq_right (by simp [hne]), ite_eq_left hlen]
                refine (memoWhnfR_toExcept _ _ d (.const c us) st ?_).symm
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hrunDefn c cv v us (fun v' => v') st]
                have hfl : (whnfLoopFuel - 1) + 1 = whnfLoopFuel := by
                  unfold whnfLoopFuel; rfl
                have hstep : whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                    (natLitSupportedF fe) d ((whnfLoopFuel - 1) + 1) (.const c us) =
                    (do
                      match ← whnfStepRFast (coreKnotI mode fe (fuel' + 1)) fe
                          (natLitSupportedF fe) d ((whnfLoopFuel - 1) != 0) (.const c us) with
                      | .next e' =>
                        whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                          (natLitSupportedF fe) d (whnfLoopFuel - 1) e'
                      | .done x => pure x) := rfl
                rw [hfl] at hstep
                have heqBody :
                    whnfBodyI (coreKnotI mode fe (fuel' + 1)) fe d (.const c us) =
                    (do
                      let v' ← constValAtWithM c cv v us
                      whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe (natLitSupportedF fe) d
                        (whnfLoopFuel - 1) v') := by
                  rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast]
                  have hwc : (coreKnotI mode fe (fuel' + 1)).whnfCore false d (.const c us) =
                      pure (.const c us) := rfl
                  rw [hwc, pure_bind]
                  have hrn : reduceNatIFast (coreKnotI mode fe (fuel' + 1)) fe (natLitSupportedF fe)
                      d (.const c us) = pure none := rfl
                  rw [hrn, pure_bind]
                  have hunf : unfoldDefinitionI fe (.const c us) =
                      (constValAtWithM c cv v us >>= fun v' => pure (some v')) := by
                    unfold unfoldDefinitionI unfoldInfoC unfoldWithInfoI
                    simp only [Expr.getAppFn, hfc, hlen, ↓reduceIte, Expr.reApplySpine,
                      bind_assoc, pure_bind]
                  rw [hunf]; simp only [bind_assoc, pure_bind]
                rw [heqBody]
              · have hlen' : (us.length == cv.levelParams.length) = false := by
                  rw [← sameLen_eq]; exact Bool.eq_false_iff.mpr hlen
                have hne : (us.length != cv.levelParams.length) = true := by
                  simp [bne, hlen']
                rw [ite_eq_left hne, ite_eq_right hlen]; rfl
            | _ => rfl
        | app g a =>
          have hwcApp : ∀ (cn : Key md) (us : List Level),
              Expr.getAppFn g = .const cn us →
              (∀ cv mI rP rules, fe.find? cn = some (.recInfo cv mI rP rules) →
                (sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen (.app g a) 0) = false) →
              (coreKnotI mode fe (fuel' + 1)).whnfCore false d (.app g a) = pure (.app g a) := by
            intro cn us hgf hnotRec
            have hflC : whnfCoreLoopFuel = (whnfCoreLoopFuel - 1) + 1 := by
              unfold whnfCoreLoopFuel; rfl
            change memoWhnfCoreFullI
              (fun d e => whnfCoreBodyI mode (coreKnotI mode fe fuel') fe false d e) d (.app g a) =
              pure (.app g a)
            unfold memoWhnfCoreFullI
            simp only [hgf]
            cases g with
            | lam _ _ _ => simp [Expr.getAppFn] at hgf
            | _ =>
              rw [whnfCoreBodyI, whnfCoreLoopI_eq_whnfCoreLoopFast, hflC,
                whnfCoreLoopFast, whnfCoreStepR.eq_def]
              simp only [hgf, isStuckHeadC, ↓reduceIte, whnfStuckR]
              cases hfc : fe.find? cn with
              | none => rfl
              | some ci =>
                cases ci with
                | recInfo cv mI rP rules =>
                  dsimp only
                  rw [ite_eq_right (by rw [hnotRec cv mI rP rules hfc]; exact Bool.false_ne_true)]
                  rfl
                | _ => rfl
          have hfl : (whnfLoopFuel - 1) + 1 = whnfLoopFuel := by
            unfold whnfLoopFuel; rfl
          cases hgf : Expr.getAppFn g with
          | sort _ | fvar _ _ | forallE _ _ _ | lit _ =>
            simp only [memoWhnfI, isWhnfStuck, hgf, ↓reduceIte]; rfl
          | const c us =>
            dsimp only
            unfold memoWhnfI isWhnfStuck
            simp only [hgf]
            rw [FEnv.withFind?_eq]
            cases hfc : fe.find? c with
            | none =>
              dsimp only
              cases hu : us.isEmpty with
              | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte]; rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
                cases c with
                | role r =>
                  cases r <;>
                    first
                    | (simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                        Bool.not_false, ↓reduceIte]; rfl)
                    | (simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte];
                       exact (memoWhnfR_toExcept _ _ d (.app g a) st (hwb d (.app g a) st)).symm)
                | id _ | aux _ _ =>
                  simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                    Bool.not_false, ↓reduceIte]; rfl
            | some ci =>
              cases ci with
              | defnInfo cv v hint =>
                dsimp only
                rw [ite_eq_right Bool.false_ne_true]
                by_cases hnot : (!us.isEmpty || !isNatReduceKey c) = true
                · rw [ite_eq_left hnot]
                  have hwc : (coreKnotI mode fe (fuel' + 1)).whnfCore false d (.app g a) =
                      pure (.app g a) :=
                    hwcApp c us hgf (fun _ _ _ _ h => by rw [hfc] at h; exact nomatch h)
                  have hrn : reduceNatIFast (coreKnotI mode fe (fuel' + 1)) fe
                      (natLitSupportedF fe) d (.app g a) = pure none :=
                    reduceNatIFast_none_of_not_natKey _ fe _ d hgf hnot
                  by_cases hlen : sameLen us cv.levelParams = true
                  · rw [ite_eq_left hlen]
                    refine (memoWhnfR_toExcept _ _ d (.app g a) st ?_).symm
                    simp only [↓reduceIte]
                    rw [hrunDefn c cv v us (fun v' => Expr.reApplySpine v' (.app g a)) st]
                    have hstep : whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                        (natLitSupportedF fe) d ((whnfLoopFuel - 1) + 1) (.app g a) =
                        (do
                          match ← whnfStepRFast (coreKnotI mode fe (fuel' + 1)) fe
                              (natLitSupportedF fe) d ((whnfLoopFuel - 1) != 0) (.app g a) with
                          | .next e' =>
                            whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                              (natLitSupportedF fe) d (whnfLoopFuel - 1) e'
                          | .done x => pure x) := rfl
                    rw [hfl] at hstep
                    have heqBody :
                        whnfBodyI (coreKnotI mode fe (fuel' + 1)) fe d (.app g a) =
                        (do
                          let v' ← constValAtWithM c cv v us
                          whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe (natLitSupportedF fe) d
                            (whnfLoopFuel - 1) (Expr.reApplySpine v' (.app g a))) := by
                      rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast,
                        hwc, pure_bind, hrn, pure_bind]
                      have hunf : unfoldDefinitionI fe (.app g a) =
                          (constValAtWithM c cv v us >>= fun v' =>
                            pure (some (Expr.reApplySpine v' (.app g a)))) := by
                        unfold unfoldDefinitionI unfoldInfoC unfoldWithInfoI
                        simp only [Expr.getAppFn, hgf, hfc, hlen, ↓reduceIte, bind_assoc, pure_bind]
                      rw [hunf]; simp only [bind_assoc, pure_bind]
                    rw [heqBody]
                  · rw [ite_eq_right hlen, memoWhnfSelfR_toExcept]
                    have hstep : whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                        (natLitSupportedF fe) d ((whnfLoopFuel - 1) + 1) (.app g a) =
                        (do
                          match ← whnfStepRFast (coreKnotI mode fe (fuel' + 1)) fe
                              (natLitSupportedF fe) d ((whnfLoopFuel - 1) != 0) (.app g a) with
                          | .next e' =>
                            whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                              (natLitSupportedF fe) d (whnfLoopFuel - 1) e'
                          | .done x => pure x) := rfl
                    rw [hfl] at hstep
                    have heqBody :
                        whnfBodyI (coreKnotI mode fe (fuel' + 1)) fe d (.app g a) = pure (.app g a) := by
                      rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast,
                        hwc, pure_bind, hrn, pure_bind]
                      have hunf : unfoldDefinitionI fe (.app g a) = pure none := by
                        unfold unfoldDefinitionI unfoldInfoC
                        simp only [Expr.getAppFn, hgf, hfc, ite_eq_right hlen]
                      rw [hunf]; simp only [pure_bind]
                    exact congrFun (memoEI_congr_eq _ _ heqBody) st
                · rw [ite_eq_right hnot]
                  exact (memoWhnfR_toExcept _ _ d (.app g a) st (hwb d (.app g a) st)).symm
              | recInfo cv mI rP rules =>
                dsimp only
                rw [ite_eq_right Bool.false_ne_true]
                by_cases hcond : (!(sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen (.app g a) 0) &&
                    (!us.isEmpty || !isNatReduceKey c)) = true
                · rw [ite_eq_left hcond, memoWhnfSelfR_toExcept]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                  rcases hcond with ⟨hnotRec, hnot⟩
                  have hwc : (coreKnotI mode fe (fuel' + 1)).whnfCore false d (.app g a) =
                      pure (.app g a) :=
                    hwcApp c us hgf (fun _ _ _ _ h => by
                      rw [hfc] at h; cases h; exact hnotRec)
                  have hrn : reduceNatIFast (coreKnotI mode fe (fuel' + 1)) fe
                      (natLitSupportedF fe) d (.app g a) = pure none :=
                    reduceNatIFast_none_of_not_natKey _ fe _ d hgf hnot
                  have hstep : whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                      (natLitSupportedF fe) d ((whnfLoopFuel - 1) + 1) (.app g a) =
                      (do
                        match ← whnfStepRFast (coreKnotI mode fe (fuel' + 1)) fe
                            (natLitSupportedF fe) d ((whnfLoopFuel - 1) != 0) (.app g a) with
                        | .next e' =>
                          whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe
                            (natLitSupportedF fe) d (whnfLoopFuel - 1) e'
                        | .done x => pure x) := rfl
                  rw [hfl] at hstep
                  have heqBody :
                      whnfBodyI (coreKnotI mode fe (fuel' + 1)) fe d (.app g a) = pure (.app g a) := by
                    rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast,
                      hwc, pure_bind, hrn, pure_bind]
                    have hunf : unfoldDefinitionI fe (.app g a) = pure none := by
                      unfold unfoldDefinitionI unfoldInfoC
                      simp only [Expr.getAppFn, hgf, hfc]
                    rw [hunf]; simp only [pure_bind]
                  exact congrFun (memoEI_congr_eq _ _ heqBody) st
                · rw [ite_eq_right hcond]
                  exact (memoWhnfR_toExcept _ _ d (.app g a) st (hwb d (.app g a) st)).symm
              | _ =>
                dsimp only
                cases hu : us.isEmpty with
                | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte]; rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
                  cases c with
                  | role r =>
                    cases r <;>
                      first
                      | (simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                          Bool.not_false, ↓reduceIte]; rfl)
                      | (simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                          Bool.not_true, Bool.false_eq_true, ↓reduceIte];
                         exact (memoWhnfR_toExcept _ _ d (.app g a) st (hwb d (.app g a) st)).symm)
                  | id _ | aux _ _ =>
                    simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                      Bool.not_false, ↓reduceIte]; rfl
          | _ =>
            simp only [memoWhnfI, isWhnfStuck, hgf, Bool.false_eq_true, ↓reduceIte]
            exact (memoWhnfR_toExcept _ _ d (.app g a) st (hwb d (.app g a) st)).symm
        | bvar _ | letE _ _ _ _ | proj _ _ _ =>
          simp only [memoWhnfI, isWhnfStuck, Bool.false_eq_true, ↓reduceIte]
          exact (memoWhnfR_toExcept _ _ d _ st (hwb d _ st)).symm
    · funext d e st
      unfold fastInfer
      rw [fastInferR.eq_def]
      refine (memoInferR_toExcept _ _ d e st ?_).symm
      rw [inferBodyIFastR_toExcept, hrf, inferBodyIFast_eq]
    · funext d a b st
      unfold fastDefeq
      rw [fastDefeqR.eq_def]
      refine (memoDefeqIR_toExcept _ _ d a b st (fun hne st' => ?_)).symm
      rw [defeqBodyNoEqIFastR_toExcept, hrf, defeqBodyNoEqIFast_eq mode _ fe d hne]
    · funext d e st
      unfold fastAnnotate
      rw [fastAnnotateR.eq_def]
      refine (memoAnnotFieldR_toExcept fe _ _ d e st ?_).symm
      rw [ERes.toExcept_ofExcept, hrf, annotateBodyIFast_eq]
    · funext d e st
      unfold fastInferIO
      rw [fastInferIOR.eq_def]
      cases hgate : mode.ioGate with
      | true =>
        simp only [↓reduceIte]
        refine (memoInferIOR_toExcept _ _ d e st ?_).symm
        rw [inferBodyIOIFastR_toExcept, hrfIO, inferBodyIOIFast_eq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine (memoInferR_toExcept _ _ d e st ?_).symm
        rw [inferBodyIFastR_toExcept, hrf, inferBodyIFast_eq]

@[csimp] theorem coreKnotI_eq_fast : @coreKnotI = @coreKnotIFast := by
  funext mode md fe fuel
  rw [coreKnotIFast_eq_gen]
  exact coreKnotIFastGen_eq mode fe fuel

/-! ## Per-level `Thunk`-cached knot for read-only Phase B (`checkPending`)

Reuses one `CoreFnsI` record per recursion depth across the entire declaration
check (`coreKnotIThunk`), eliminating the per-cache-miss 6-closure + record
allocations of `coreKnotI` / `coreKnotIFast`. Used ONLY from Phase B
(`checkPendingFast`), where `fe` is immutable (and persistent in parallel runs)
so `lean_thunk_get_core`'s `mark_mt` is `O(1)` and never touches Phase A's
mutable `FEnv.idx`. -/

set_option warn.classDefReducibility false in
@[specialize mode md] def coreKnotIThunk (fe : FEnv md) : Nat → CoreFnsI md
  | 0 =>
    { whnfCore := fun _ _ _ => throw (.internal "fuel exhausted: whnfCore")
      whnf := fun _ _ => throw (.internal "fuel exhausted: whnf")
      infer := fun _ _ => throw (.internal "fuel exhausted: infer")
      defeq := fun _ _ _ => throw (.internal "fuel exhausted: defeq")
      annotate := fun _ _ => throw (.internal "fuel exhausted: annotate")
      inferIO := fun _ _ => throw (.internal "fuel exhausted: infer") }
  | fuel + 1 =>
    let prev : Thunk (CoreFnsI md) := Thunk.mk fun _ => coreKnotIThunk fe fuel
    { whnfCore := fun c => if c then
          memoWhnfCoreCheapI (fun d e => whnfCoreBodyI mode prev.get fe true d e)
        else
          memoWhnfCoreFullI (fun d e => whnfCoreBodyI mode prev.get fe false d e)
      whnf := memoWhnfI fe
        (fun d e => whnfBodyI prev.get fe d e)
      infer := memoInferI (·.inferC) (fun st mp => { st with inferC := mp })
        (fun d e => inferBodyI mode prev.get fe d e)
      defeq := memoDefeqI
        (fun d a b => defeqBodyI mode prev.get fe d a b)
      annotate := memoAnnotI fe
        (fun d e => annotateBodyI prev.get fe d e)
      inferIO := if mode.ioGate then
          memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
            (fun d e => inferBodyIOI mode prev.get.ioView fe d e)
        else
          memoInferI (·.inferC) (fun st mp => { st with inferC := mp })
            (fun d e => inferBodyI mode prev.get fe d e) }

theorem coreKnotIThunk_eq (fe : FEnv md) :
    ∀ fuel, coreKnotI mode fe fuel = coreKnotIThunk mode fe fuel
  | 0 => rfl
  | fuel + 1 => by
    have ih := coreKnotIThunk_eq fe fuel
    unfold coreKnotI coreKnotIThunk
    dsimp only [Thunk.get, Thunk.mk]
    simp only [ih]

end Ix.Kernel.Cached
