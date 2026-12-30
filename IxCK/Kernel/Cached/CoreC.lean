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
@[inline, specialize md] def unfoldInfoC (fe : FEnv md) (e : Expr md) :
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
@[specialize md] def unfoldDefinitionI (fe : FEnv md) (e : Expr md) : (CheckCM md) (Option (Expr md)) :=
  match unfoldInfoC fe e with
  | some (n, us, cv, v, _) => do
    let r ← unfoldWithInfoI n us cv v e
    pure (some r)
  | none => pure none

/-- Twin of `litToCtorIfNat`. -/
def litToCtorIfNatI (fe : FEnv md) (e : Expr md) : (CheckCM md) (Expr md) := do
  match e with
  | .lit (.natVal n) =>
    if natLitSupportedF fe then pure (natLitToConstructor n)
    else pure e
  | _ => pure e

/-- Twin of `reduceNat` (task #556 P-N: single O(1) `Role` tag dispatch via
`NatBinOp.ofKey?` instead of 14+ equality checks and `natOpWfNames` scan). -/
@[specialize md r] def reduceNatI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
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
@[specialize md r] def iotaCertsIAux (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (lic : Bool) :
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
@[specialize md r] def iotaCertsI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (lic : Bool)
    (ty : Expr md) (args : List (Expr md)) : (CheckCM md) Bool :=
  iotaCertsIAux r fe depth lic ty [] args

/-- Twin of `defEqList`. -/
@[specialize md r] def defEqListI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) :
    List (Expr md) → List (Expr md) → (CheckCM md) Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← r.defeq depth a b then
      defEqListI r fe depth as bs
    else pure false
  | _, _ => pure false

/-- Twin of `iotaIndexOk` (the canonical-index comparison, only where
the recursor has indices). -/
@[specialize md r] def iotaIndexOkI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (mI rP cnP : Nat)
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
@[specialize md r] def proofIrrelI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (a b : Expr md) :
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
@[specialize md] def headTypePWF (fe : FEnv md) : Expr md → Nat → Option PropWhen
  | .const I us, n =>
    match fe.find? I with
    | some ci =>
      if ci.isTowerEntry then none else
      let cv := ci.toConstantVal
      if us.length = cv.levelParams.length then
        (residualPW (cv.type.peelNeverPis n)).map
          (Level.substPW cv.levelParams us)
      else none
    | none => none
  | .fvar _ ty, n => residualPW (ty.peelNeverPis n)
  | _, _ => none

theorem headTypePWF_eq (fe : FEnv md) (h : Expr md) (n : Nat) :
    headTypePWF fe h n = headTypePW fe.find? h n := by
  cases h <;> rfl

/-- Specialized `typeSortPW` reading `fe.find?` directly. -/
@[inline] def typeSortPWF (fe : FEnv md) (T : Expr md) : Option PropWhen :=
  match T with
  | .forallE _ _ m => some m.pw
  | .sort _ => some .never
  | T => headTypePWF fe T.getAppFn T.numArgs

theorem typeSortPWF_eq (fe : FEnv md) (T : Expr md) :
    typeSortPWF fe T = typeSortPW fe.find? T := by
  cases T <;> simp [typeSortPWF, typeSortPW, headTypePWF_eq]

/-- Specialized `headProofPW` reading `fe.find?` directly. -/
@[specialize md] def headProofPWF (fe : FEnv md) : Expr md → Option PropWhen
  | .const c us =>
    match fe.find? c with
    | some ci =>
      if ci.isTowerEntry then none else
      let cv := ci.toConstantVal
      if us.length = cv.levelParams.length then
        (typeSortPWF fe cv.type).map (Level.substPW cv.levelParams us)
      else none
    | none => none
  | .fvar _ ty => typeSortPWF fe ty
  | .sort _ | .forallE .. | .lit _ => some .never
  | _ => none

theorem headProofPWF_eq (fe : FEnv md) (h : Expr md) :
    headProofPWF fe h = headProofPW fe.find? h := by
  cases h with
  | const c us =>
    unfold headProofPWF headProofPW
    cases hf : fe.find? c <;> simp [hf, typeSortPWF_eq]
  | _ => simp [headProofPWF, headProofPW, typeSortPWF_eq]

/-- Specialized `proofPW` reading `fe.find?` directly. -/
@[inline] def proofPWF (fe : FEnv md) (a : Expr md) : Option PropWhen :=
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
@[specialize md r] def propIrrelIFast (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (a b : Expr md) :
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
@[specialize md r] def propIrrelI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (a b : Expr md) :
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
@[specialize md] def projAppsI (fe : FEnv md) (Tn T : Key md) (us' : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    (CheckCM md) (List (Expr md)) :=
  if fe.towerSlotsAllF Tn nF then
    projNodesI T b (List.range nF)
  else projAppsFnI T us' targs b (List.range nF)

/-- Twin of `structEtaProjCerts`. -/
@[specialize md r] def structEtaProjCertsI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize md r] def structEtaCertWithI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize md r] def structEtaCertI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  -- the constructor-shape gate first (D13), as in the spec
  let sh ← pure (etaCtorShapeC fe a)
  if sh then
    let tb ← r.inferIO depth b
    let wtb ← r.whnf depth tb
    structEtaCertWithI mode r fe depth a b wtb
  else pure false

/-- Twin of `structUnitCert`. -/
@[specialize md r] def structUnitCertI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (a b : Expr md) :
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
@[specialize mode md r] def stuckIrrelI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (a b : Expr md) :
    (CheckCM md) Bool := do
  if ← structEtaCertI mode r fe depth a b then pure true
  else if ← structEtaCertI mode r fe depth b a then pure true
  else if ← structUnitCertI mode r fe depth a b then pure true
  else proofIrrelI r fe depth a b

/-- Twin of `majorToCtor`. -/
@[specialize mode md r] def majorToCtorI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize md r] def litMajorToCtorI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
    (CheckCM md) (Expr md) := do
  match e with
  | .lit (.strVal s) =>
    if strLitSupportedF fe then do
      let x ← pure (strLitToConstructor s)
      r.whnf depth x
    else pure e
  | _ => litToCtorIfNatI fe e

/-- Twin of `projLitToCtor`. -/
@[specialize md r] def projLitToCtorI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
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
@[specialize mode md r] def prepareMajorI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize md] def iotaArityOk (fe : FEnv md) (e : Expr md) : Bool :=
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
@[specialize mode md r] def iotaCheckArrI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def iotaRecArrI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def iotaRecStepArrI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def iotaRecI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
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
@[specialize md r] def projCertI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (lic : Bool)
    (c : Key md) (us : List Level) (args : List (Expr md)) : (CheckCM md) Bool := do
  let cn ← pure c
  match fe.find? cn with
  | some (.ctorInfo _ _ _) => do
    let tyC ← constTyAtM fe c cn us
    iotaCertsI r fe depth lic tyC args
  | _ => pure false

/-- Twin of `projCertAt`. -/
@[specialize md r] def projCertAtI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (verified lic : Bool)
    (c : Key md) (us : List Level) (args : List (Expr md)) : (CheckCM md) Bool :=
  if verified then projCertI r fe depth lic c us args else pure true

/-- Twin of `reduceProjCore`. -/
@[specialize mode md r] def reduceProjCoreI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (sn : Key md)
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
def whnfAppI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
def betaPeelI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
def whnfStuckI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
def whnfCoreStepI (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool) (depth : Nat)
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
def whnfCoreLoopI (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool) (depth : Nat) :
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

mutual

/-- `whnfAppI`'s closure-free twin for the executed loop on array spines:
passes remaining loop fuel `n` directly and calls `whnfCoreLoopFast` statically
instead of allocating a continuation closure per loop step. -/
@[specialize mode md r] def whnfAppR (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool)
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
    | _ => do
      let fa := Expr.app v a
      match ← (if iotaArityOk fe fa then iotaRecI mode r fe depth fa
               else pure none) with
      | some e'' =>
        if i + 1 == args.size then pure (.next e'')
        else do
          let v' ← whnfCoreLoopFast r fe cheap depth n e''
          whnfAppR r fe cheap depth n v' args (i + 1)
      | none => whnfAppR r fe cheap depth n fa args (i + 1)
  else pure (.done v)
termination_by (n, 1, args.size - i, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; simp)

/-- `betaPeelI`'s closure-free twin for the executed loop on array spines. -/
@[specialize mode md r] def betaPeelR (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool)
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
@[specialize mode md r] def whnfStuckR (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool)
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
tail call returns `.next`, the application case dispatches stuck heads via
`whnfStuckR` and non-stuck heads via `whnfAppR`. -/
@[specialize mode md r] def whnfCoreStepR (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool)
    (depth : Nat) (n : Nat) (e : Expr md) :
    (CheckCM md) (LoopStep (Expr md)) := do
    match e with
    | .sort _ | .fvar .. | .forallE ..
    | .lam .. | .const .. | .lit _ => pure (.done e)
    | .app _ _ =>
      let h := Expr.getAppFn e
      if isStuckHeadC h then whnfStuckR r fe cheap depth n h e
      else do
        let args := Expr.getAppArgsArr e
        let v ← r.whnfCore cheap depth h
        whnfAppR r fe cheap depth n v args 0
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
@[specialize mode md r] def whnfCoreLoopFast (r : CoreFnsI md) (fe : FEnv md) (cheap : Bool)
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
  rw [whnfAppI, whnfAppR]
  by_cases hi : i < args.size
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    cases v
    case lam ty body mb =>
      simp only [LoopStep.ite_bind, bind_assoc]
      refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
      · exact betaPeelI_factor r fe cheap depth n body i args (i + 1)
      · refine congrArg _ (funext fun ta => ?_)
        refine congrArg _ (funext fun c => ?_)
        refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
        · exact betaPeelI_factor r fe cheap depth n body i args (i + 1)
        · simp [LoopStep.run]
    all_goals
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
  · rw [dite_eq_right hi, dite_eq_right hi]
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
    simp only [whnfCoreStepI, whnfCoreStepR]
    by_cases hs : isStuckHeadC (Expr.getAppFn (.app f a)) = true
    · rw [ite_eq_left hs, ite_eq_left hs]
      exact whnfStuckI_factor mode r fe cheap depth n _ _
    · rw [ite_eq_right hs, ite_eq_right hs]
      simp only [bind_assoc]
      exact congrArg _ (funext fun v => whnfAppI_factor mode r fe cheap depth n v _ 0)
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
@[specialize mode md r] def whnfCoreBodyI (r : CoreFnsI md) (fe : FEnv md) :
    Bool → Nat → Expr md → (CheckCM md) (Expr md) :=
  fun cheap depth e => whnfCoreLoopI mode r fe cheap depth whnfCoreLoopFuel e

/-- Application-inference spine loop on array slices (tasks #50, #583):
walks the raw Π-telescope against `args[i:]` with deferred substitution over
the slice `args[s:i]` via `Expr.instantiateRevRange` — zero `List` cells, zero
`acc.push` reallocations, zero `#[a]` allocations. -/
@[specialize md r] def inferSpineI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def inferSpineIOI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
def whnfStepI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (litDone : Bool)
    (k : Expr md → (CheckCM md) (Expr md)) (e : Expr md) : (CheckCM md) (Expr md) := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNatI r fe depth e₁ with
  | some e₂ => if litDone && e₂.isLit then pure e₂ else k e₂
  | none =>
    match ← unfoldDefinitionI fe e₁ with
    | some e₂ => k e₂
    | none => pure e₁

/-- Twin of `whnfLoop`. -/
def whnfLoopI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) :
    Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => whnfStepI r fe depth (n != 0) (whnfLoopI r fe depth n) e

/-- `whnfStepI`'s twin for the executed loop (both calls of `k` are tail
calls). -/
@[specialize md r] def whnfStepR (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize md r] def whnfLoopFast (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) :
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
@[specialize md r] def whnfBodyI (r : CoreFnsI md) (fe : FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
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
@[specialize mode md r] def inferBodyI (r : CoreFnsI md) (fe : FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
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
@[specialize mode md r] def inferBodyIOI (r : CoreFnsI md) (fe : FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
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
@[specialize mode md r] def lazyDeltaStepI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def lazyDeltaReductionI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) :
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
@[specialize mode md r] def lazyDeltaProjReductionI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def defeqProjPairI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (a b : Expr md) : (CheckCM md) Bool :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionI mode r fe depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false

/-- Twin of `defeqStuck`. -/
@[specialize mode md r] def defeqStuckI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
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
@[specialize mode md r] def defeqBodyI (r : CoreFnsI md) (fe : FEnv md) :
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
@[specialize md r] def annotPwPiI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (body' : Expr md) :
    (CheckCM md) PropWhen := do
  -- task #168 stage 2: the head-symbol reader first (it subsumes the
  -- chain read), as in the spec
  match typeSortPW fe.find? body' with
  | some pw => pure pw
  | none => do
    let bt ← r.inferIO depth body'
    let v ← ensureSortI r depth bt
    pure (Level.zeronessOf v)

@[specialize md r] def annotPwPiIFast (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (body' : Expr md) :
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
@[specialize md r] def annotatePisPwI (r : CoreFnsI md) (fe : FEnv md) (d k : Nat) (leaf' : Expr md) :
    (CheckCM md) (Option PropWhen) := do
  let p ← annotPwPiI r fe (d + k) leaf'
  pure (some p)

/-- Leaf phase of `annotatePisI`: bulk-open and annotate the residual
body, then rebuild outward. -/
@[specialize md r] def annotatePisLeafI (r : CoreFnsI md) (fe : FEnv md) (d : Nat) (t : Expr md) (k : Nat)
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
@[specialize md r] def annotatePisI (r : CoreFnsI md) (fe : FEnv md) (d : Nat) :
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
@[specialize md r] def annotPwLamI (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (body' : Expr md) :
    (CheckCM md) PropWhen := do
  -- task #168 stage 2: the reader first, as in the spec
  match proofPW fe.find? body' with
  | some pw => pure pw
  | none => do
    let bt ← r.inferIO depth body'
    let btt ← r.inferIO depth bt
    let vb ← ensureSortI r depth btt
    pure (Level.zeronessOf vb)

@[specialize md r] def annotPwLamIFast (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (body' : Expr md) :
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
@[specialize md r] def annotateLamsPwI (r : CoreFnsI md) (fe : FEnv md) (d k : Nat) (leaf' : Expr md) :
    (CheckCM md) (Option PropWhen) := do
  let p ← annotPwLamI r fe (d + k) leaf'
  pure (some p)

/-- Leaf phase of `annotateLamsI` (as `annotatePisLeafI`, rebuilding
λ-nodes). -/
@[specialize md r] def annotateLamsLeafI (r : CoreFnsI md) (fe : FEnv md) (d : Nat) (t : Expr md) (k : Nat)
    (fvs : Array (Expr md)) (stk : List (AnnotBinderEntry md)) : (CheckCM md) (Expr md) := do
  let to ← instListRevM t fvs
  let leaf' ← r.annotate (d + k) to
  let pw? ← annotateLamsPwI r fe d k leaf'
  let cur ← abstractRangeM leaf' d k
  annotateBindersOutI (fun ty b mb => .lam ty b mb) d pw?
    stk (k - 1) cur

/-- λ-telescope annotation loop (task #72; `annotateBodyI`'s lam
case). -/
@[specialize md r] def annotateLamsI (r : CoreFnsI md) (fe : FEnv md) (d : Nat) :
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
@[specialize md r] def annotateBodyI (r : CoreFnsI md) (fe : FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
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
@[inline, specialize md] def isWhnfCoreStuck (fe : FEnv md) (e : Expr md) : Bool :=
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
@[inline, specialize md] def isWhnfStuck (fe : FEnv md) (e : Expr md) : Bool :=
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
def whnfCoreBodyPC (r : CoreFnsI md) (fe : FEnv md) : Bool → Nat → Expr md → (CheckCM md) (Expr md) :=
  whnfCoreBodyI .verified r fe

/-- **The P core's inference body.**  Flag-free:
`CheckMode.verifiedChecks .verified` is `true`, so the λ-codomain sort
check and the chain-rule annotation agreement are unconditional. -/
def inferBodyPC (r : CoreFnsI md) (fe : FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  inferBodyI .verified r fe

/-- **The P core's conversion body.**  Flag-free: the ∀/λ `pw`
agreement checks are unconditional. -/
def defeqBodyPC (r : CoreFnsI md) (fe : FEnv md) :
    Nat → Expr md → Expr md → (CheckCM md) Bool :=
  defeqBodyI .verified r fe

/-- **The P core's annotation pass.**  Flag-free: the two `pw` writes
are unconditional.  (Annotation stays its own pass in every core — the
user's concession; what the template removes is the *flag*, not the
pass.) -/
def annotateBodyPC (r : CoreFnsI md) (fe : FEnv md) :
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
def whnfCoreBodyTC (r : CoreFnsI md) (fe : FEnv md) : Bool → Nat → Expr md → (CheckCM md) (Expr md) :=
  whnfCoreBodyI .trusted r fe

/-- **The trusted core's inference body**: the λ-codomain sort check
and the ∀/λ annotation validations are off; its io grade
(`inferBodyIOI .trusted`, the knot's `inferIO` slot) runs no
per-argument certificate at all (`ioSkip_trusted`). -/
def inferBodyTC (r : CoreFnsI md) (fe : FEnv md) : Nat → Expr md → (CheckCM md) (Expr md) :=
  inferBodyI .trusted r fe

/-- **The trusted core's conversion body**: the ∀/λ `pw` agreement
checks (and `etaCertI`'s) are off, and so are the structure-η,
unit-like and K-rescue certificate families reached through
`stuckIrrelI`/`whnfCore`. -/
def defeqBodyTC (r : CoreFnsI md) (fe : FEnv md) :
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

@[specialize md r] def annotatePisLeafIFast (r : CoreFnsI md) (fe : FEnv md) (d : Nat)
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

@[specialize md r] def annotatePisIFast (r : CoreFnsI md) (fe : FEnv md) (d : Nat) :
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

@[specialize md r] def annotateLamsLeafIFast (r : CoreFnsI md) (fe : FEnv md) (d : Nat)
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

@[specialize md r] def annotateLamsIFast (r : CoreFnsI md) (fe : FEnv md) (d : Nat) :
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
@[specialize md r] def annotateBodyIFast (r : CoreFnsI md) (fe : FEnv md)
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

/-- `inferBodyI` with 1-argument `.app f a` array-free fast path and cached
literal-support flags. -/
@[specialize mode md r] def inferBodyIFast (r : CoreFnsI md) (fe : FEnv md)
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
      inferSpineI r fe depth tf args 0 0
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

private theorem inferBodyIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
    inferBodyIFast mode r fe (natLitSupportedF fe) (strLitSupportedF fe) depth e =
      inferBodyI mode r fe depth e := by
  cases e with
  | const n us =>
    simp only [inferBodyIFast, inferBodyI, pure_bind, sameLen_eq, beq_iff_eq]
  | lit l => cases l <;> rfl
  | app f a =>
    cases f
    case app f' a' => rfl
    all_goals
      unfold inferBodyIFast inferBodyI
      dsimp only [Expr.getAppFn, Expr.getAppArgsArr, Expr.appSpineLen, Expr.getAppArgsArrGo]
      rw [array_replicate_one_set!]
      exact congrArg _ (funext fun tf => (inferSpineI_single r fe depth tf a).symm)
  | _ => rfl

/-- `inferBodyIOI` with 1-argument `.app f a` array-free fast path and cached
literal-support flags. -/
@[specialize mode md r] def inferBodyIOIFast (r : CoreFnsI md) (fe : FEnv md)
    (natOk strOk : Bool) (depth : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  match e with
  | .app f a =>
    match f with
    | .app _ _ => do
      let h := Expr.getAppFn f
      let args := Expr.getAppArgsArr e
      let tf ← r.infer depth h
      inferSpineIOI mode r fe depth tf args 0 0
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

private theorem inferBodyIOIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat)
    (e : Expr md) :
    inferBodyIOIFast mode r fe (natLitSupportedF fe) (strLitSupportedF fe) depth e =
      inferBodyIOI mode r fe depth e := by
  cases e with
  | const n us =>
    simp only [inferBodyIOIFast, inferBodyIOI, inferBodyI, pure_bind, sameLen_eq, beq_iff_eq]
  | lit l => cases l <;> rfl
  | app f a =>
    cases f
    case app f' a' => rfl
    all_goals
      unfold inferBodyIOIFast inferBodyIOI
      dsimp only [Expr.getAppFn, Expr.getAppArgsArr, Expr.appSpineLen, Expr.getAppArgsArrGo]
      rw [array_replicate_one_set!]
      exact congrArg _ (funext fun tf => (inferSpineIOI_single mode r fe depth tf a).symm)
  | _ => rfl

/-- `reduceNatI` using the cached `natOk` flag instead of re-querying
`natLitSupportedF fe` on every literal reduction. -/
@[specialize md r] def reduceNatIFast (r : CoreFnsI md) (fe : FEnv md) (natOk : Bool)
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

@[specialize md r] def whnfStepRFast (r : CoreFnsI md) (fe : FEnv md) (natOk : Bool)
    (depth : Nat) (litDone : Bool) (e : Expr md) : (CheckCM md) (LoopStep (Expr md)) := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNatIFast r fe natOk depth e₁ with
  | some e₂ => if litDone && e₂.isLit then pure (.done e₂) else pure (.next e₂)
  | none =>
    match ← unfoldDefinitionI fe e₁ with
    | some e₂ => pure (.next e₂)
    | none => pure (.done e₁)

@[specialize md r] def whnfLoopFastN (r : CoreFnsI md) (fe : FEnv md) (natOk : Bool)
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

@[specialize md r] def whnfBodyIFast (r : CoreFnsI md) (fe : FEnv md) (natOk : Bool)
    (depth : Nat) (e : Expr md) : (CheckCM md) (Expr md) :=
  whnfLoopFastN r fe natOk depth whnfLoopFuel e

private theorem whnfBodyIFast_eq (r : CoreFnsI md) (fe : FEnv md) (depth : Nat) (e : Expr md) :
    whnfBodyIFast r fe (natLitSupportedF fe) depth e = whnfBodyI r fe depth e :=
  whnfLoopFastN_eq r fe depth whnfLoopFuel e

@[specialize mode md r] def lazyDeltaReductionIFast (r : CoreFnsI md) (fe : FEnv md)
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

@[specialize mode md r] def defeqStuckIFast (r : CoreFnsI md) (fe : FEnv md)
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

@[specialize mode md r] def defeqBodyIFast (r : CoreFnsI md) (fe : FEnv md)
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
@[specialize mode md r] def defeqBodyNoEqIFast (r : CoreFnsI md) (fe : FEnv md)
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
        modify fun st =>
          let mp := st.defeqC
          let st := { st with defeqC := ∅ }
          { st with defeqC := mp.insert a b r }
        pure r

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
      modify, pure, StateT.pure, Except.bind, Except.pure]
    rw [← getDefeqC_eq st.defeqC a b]
    generalize getDefeqC st.defeqC a b = hit
    split <;> simp only [hfg heq]

/-- Borrowed-probe `memoEI` for `coreKnotIFast`: reads `get' st` via `modifyGet`
without bumping `st`'s reference count on cache probes. Definitionally equal to `memoEI`. -/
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

private theorem memoInferIFast_eq (get' : CState md → FlatExprMap md)
    (set' : CState md → FlatExprMap md → CState md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoInferIFast get' set' f d e = memoInferI get' set' f d e := by
  cases e <;> first | rfl | exact memoEIFast_eq get' set' f d _

/-- `memoWhnfI` using borrowed-probe `memoEIFast`. -/
@[inline] def memoWhnfIFast (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) : Nat → Expr md → (CheckCM md) (Expr md) :=
  fun d e =>
    if isWhnfStuck fe e then pure e
    else memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp }) f d e

private theorem memoWhnfIFast_eq (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoWhnfIFast fe f d e = memoWhnfI fe f d e := by
  unfold memoWhnfIFast memoWhnfI
  split
  · rfl
  · exact memoEIFast_eq _ _ f d e

/-- `memoAnnotI` using cached literal-support flags and borrowed-probe `memoEIFast`. -/
@[inline] def memoAnnotIFast (natOk strOk : Bool)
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
    | _ => memoEIFast (·.annotC) (fun st mp => { st with annotC := mp }) f d e

private theorem memoAnnotIFast_eq (fe : FEnv md)
    (f : Nat → Expr md → (CheckCM md) (Expr md)) (d : Nat) (e : Expr md) :
    memoAnnotIFast (natLitSupportedF fe) (strLitSupportedF fe) f d e = memoAnnotI fe f d e := by
  unfold memoAnnotIFast memoAnnotI
  cases e with
  | lit l => cases l <;> rfl
  | bvar _ | sort _ | const _ _ | fvar _ _ => rfl
  | _ => exact memoEIFast_eq _ _ f d _

/-- Compute `strLitSupportedF fe` reusing an already-computed `natOk = natLitSupportedF fe`. -/
@[inline, specialize md] def strLitSupportedAfterNat (fe : FEnv md) (natOk : Bool) : Bool :=
  natOk &&
    stringTyOk (fe.find? stringName) &&
    stringOfListTyOk (fe.find? stringOfListName) &&
    listTyOk (fe.find? listName) &&
    listNilTyOk (fe.find? listNilName) &&
    listConsTyOk (fe.find? listConsName) &&
    charTyOk (fe.find? charName) &&
    charOfNatTyOk (fe.find? charOfNatName)

mutual
@[specialize mode md] def fastWhnfCore (fe : FEnv md) (natOk strOk : Bool) :
    Nat → Bool → Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _, _, _ => throw (.internal "fuel exhausted: whnfCore")
  | fuel + 1, c, d, e =>
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .const .. | .lit _ => pure e
    | .app g _ =>
      match Expr.getAppFn g with
      | .sort _ | .fvar .. | .forallE .. | .lit _ => pure e
      | .const cn us =>
        -- Single `fe.find? cn` lookup: zero `whnfCoreC`/`whnfCoreCheapC` probe/insert,
        -- zero `CoreFnsI` closure allocation on non-recursor `.const` apps, zero double lookup.
        match fe.find? cn with
        | some (.recInfo cv mI rP rules) =>
          if sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0 then
            let args := Expr.getAppArgsArr e
            if hmI : mI < args.size then
              let r : CoreFnsI md :=
                { whnfCore := fastWhnfCore fe natOk strOk fuel
                  whnf := fastWhnf fe natOk strOk fuel
                  infer := fastInfer fe natOk strOk fuel
                  defeq := fastDefeq fe natOk strOk fuel
                  annotate := fastAnnotate fe natOk strOk fuel
                  inferIO := fastInferIO fe natOk strOk fuel }
              (do
                match ← iotaRecStepArrI mode r fe d cn us cv mI rP rules e args hmI with
                | .reduced e'' | .raw e'' =>
                  if mI + 1 == args.size then pure (.next e'')
                  else do
                    let v' ← whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1) e''
                    whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) v' args (mI + 1)
                | .app rhs vals =>
                  if mI + 1 == args.size then whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) rhs vals 0
                  else do
                    let step ← whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) rhs vals 0
                    let v' ← LoopStep.run (whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1)) step
                    whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) v' args (mI + 1)
                | .none => pure (.done e)) >>=
                LoopStep.run (whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1))
            else pure e
          else pure e
        | _ => pure e
      | _ =>
        if c then
          whnfCoreBodyI mode
            { whnfCore := fastWhnfCore fe natOk strOk fuel
              whnf := fastWhnf fe natOk strOk fuel
              infer := fastInfer fe natOk strOk fuel
              defeq := fastDefeq fe natOk strOk fuel
              annotate := fastAnnotate fe natOk strOk fuel
              inferIO := fastInferIO fe natOk strOk fuel } fe true d e
        else
          memoEIFast (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp })
            (fun d e => whnfCoreBodyI mode
              { whnfCore := fastWhnfCore fe natOk strOk fuel
                whnf := fastWhnf fe natOk strOk fuel
                infer := fastInfer fe natOk strOk fuel
                defeq := fastDefeq fe natOk strOk fuel
                annotate := fastAnnotate fe natOk strOk fuel
                inferIO := fastInferIO fe natOk strOk fuel } fe false d e) d e
    | .proj .. =>
      if c then
        whnfCoreBodyI mode
          { whnfCore := fastWhnfCore fe natOk strOk fuel
            whnf := fastWhnf fe natOk strOk fuel
            infer := fastInfer fe natOk strOk fuel
            defeq := fastDefeq fe natOk strOk fuel
            annotate := fastAnnotate fe natOk strOk fuel
            inferIO := fastInferIO fe natOk strOk fuel } fe true d e
      else
        memoEIFast (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp })
          (fun d e => whnfCoreBodyI mode
            { whnfCore := fastWhnfCore fe natOk strOk fuel
              whnf := fastWhnf fe natOk strOk fuel
              infer := fastInfer fe natOk strOk fuel
              defeq := fastDefeq fe natOk strOk fuel
              annotate := fastAnnotate fe natOk strOk fuel
              inferIO := fastInferIO fe natOk strOk fuel } fe false d e) d e
    | _ =>
      whnfCoreBodyI mode
        { whnfCore := fastWhnfCore fe natOk strOk fuel
          whnf := fastWhnf fe natOk strOk fuel
          infer := fastInfer fe natOk strOk fuel
          defeq := fastDefeq fe natOk strOk fuel
          annotate := fastAnnotate fe natOk strOk fuel
          inferIO := fastInferIO fe natOk strOk fuel } fe c d e

@[specialize mode md] def fastWhnf (fe : FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _, _ => throw (.internal "fuel exhausted: whnf")
  | 1, d, e =>
    memoWhnfIFast fe
      (fun d e => whnfBodyIFast
        { whnfCore := fastWhnfCore fe natOk strOk 0
          whnf := fastWhnf fe natOk strOk 0
          infer := fastInfer fe natOk strOk 0
          defeq := fastDefeq fe natOk strOk 0
          annotate := fastAnnotate fe natOk strOk 0
          inferIO := fastInferIO fe natOk strOk 0 } fe natOk d e) d e
  | fuel + 2, d, e =>
    match e with
    | .sort _ | .fvar .. | .forallE .. | .lam .. | .lit _ => pure e
    | .const c us =>
      match fe.find? c with
      | some (.defnInfo cv v _) =>
        if sameLen us cv.levelParams then
          memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp })
            (fun d _ => do
              let v' ← constValAtWithM c cv v us
              whnfLoopFastN
                { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
                  whnf := fastWhnf fe natOk strOk (fuel + 1)
                  infer := fastInfer fe natOk strOk (fuel + 1)
                  defeq := fastDefeq fe natOk strOk (fuel + 1)
                  annotate := fastAnnotate fe natOk strOk (fuel + 1)
                  inferIO := fastInferIO fe natOk strOk (fuel + 1) }
                fe natOk d (whnfLoopFuel - 1) v') d e
        else pure e
      | _ => pure e
    | .app g _ =>
      match Expr.getAppFn g with
      | .sort _ | .fvar .. | .forallE .. | .lit _ => pure e
      | .const c us =>
        match fe.find? c with
        | some (.defnInfo cv v _) =>
          if !us.isEmpty || !isNatReduceKey c then
            if sameLen us cv.levelParams then
              memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp })
                (fun d _ => do
                  let v' ← constValAtWithM c cv v us
                  whnfLoopFastN
                    { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
                      whnf := fastWhnf fe natOk strOk (fuel + 1)
                      infer := fastInfer fe natOk strOk (fuel + 1)
                      defeq := fastDefeq fe natOk strOk (fuel + 1)
                      annotate := fastAnnotate fe natOk strOk (fuel + 1)
                      inferIO := fastInferIO fe natOk strOk (fuel + 1) }
                    fe natOk d (whnfLoopFuel - 1) (Expr.reApplySpine v' e)) d e
            else
              memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp }) (fun _ _ => pure e) d e
          else
            memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp })
              (fun d e => whnfBodyIFast
                { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
                  whnf := fastWhnf fe natOk strOk (fuel + 1)
                  infer := fastInfer fe natOk strOk (fuel + 1)
                  defeq := fastDefeq fe natOk strOk (fuel + 1)
                  annotate := fastAnnotate fe natOk strOk (fuel + 1)
                  inferIO := fastInferIO fe natOk strOk (fuel + 1) } fe natOk d e) d e
        | some (.recInfo cv mI _ _) =>
          if !(sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen e 0) &&
              (!us.isEmpty || !isNatReduceKey c) then
            memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp }) (fun _ _ => pure e) d e
          else
            memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp })
              (fun d e => whnfBodyIFast
                { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
                  whnf := fastWhnf fe natOk strOk (fuel + 1)
                  infer := fastInfer fe natOk strOk (fuel + 1)
                  defeq := fastDefeq fe natOk strOk (fuel + 1)
                  annotate := fastAnnotate fe natOk strOk (fuel + 1)
                  inferIO := fastInferIO fe natOk strOk (fuel + 1) } fe natOk d e) d e
        | _ =>
          if !us.isEmpty || !isNatReduceKey c then pure e
          else
            memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp })
              (fun d e => whnfBodyIFast
                { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
                  whnf := fastWhnf fe natOk strOk (fuel + 1)
                  infer := fastInfer fe natOk strOk (fuel + 1)
                  defeq := fastDefeq fe natOk strOk (fuel + 1)
                  annotate := fastAnnotate fe natOk strOk (fuel + 1)
                  inferIO := fastInferIO fe natOk strOk (fuel + 1) } fe natOk d e) d e
      | _ =>
        memoEIFast (·.whnfC) (fun st mp => { st with whnfC := mp })
          (fun d e => whnfBodyIFast
            { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
              whnf := fastWhnf fe natOk strOk (fuel + 1)
              infer := fastInfer fe natOk strOk (fuel + 1)
              defeq := fastDefeq fe natOk strOk (fuel + 1)
              annotate := fastAnnotate fe natOk strOk (fuel + 1)
              inferIO := fastInferIO fe natOk strOk (fuel + 1) } fe natOk d e) d e
    | _ =>
      memoWhnfIFast fe
        (fun d e => whnfBodyIFast
          { whnfCore := fastWhnfCore fe natOk strOk (fuel + 1)
            whnf := fastWhnf fe natOk strOk (fuel + 1)
            infer := fastInfer fe natOk strOk (fuel + 1)
            defeq := fastDefeq fe natOk strOk (fuel + 1)
            annotate := fastAnnotate fe natOk strOk (fuel + 1)
            inferIO := fastInferIO fe natOk strOk (fuel + 1) } fe natOk d e) d e

@[specialize mode md] def fastInfer (fe : FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _, _ => throw (.internal "fuel exhausted: infer")
  | fuel + 1, d, e =>
    memoInferIFast (·.inferC) (fun st mp => { st with inferC := mp })
      (fun d e => inferBodyIFast mode
        { whnfCore := fastWhnfCore fe natOk strOk fuel
          whnf := fastWhnf fe natOk strOk fuel
          infer := fastInfer fe natOk strOk fuel
          defeq := fastDefeq fe natOk strOk fuel
          annotate := fastAnnotate fe natOk strOk fuel
          inferIO := fastInferIO fe natOk strOk fuel } fe natOk strOk d e) d e

@[specialize mode md] def fastDefeq (fe : FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → Expr md → (CheckCM md) Bool
  | 0, _, _, _ => throw (.internal "fuel exhausted: defeq")
  | fuel + 1, d, a, b =>
    memoDefeqIFast (fun d a b => defeqBodyNoEqIFast mode
      { whnfCore := fastWhnfCore fe natOk strOk fuel
        whnf := fastWhnf fe natOk strOk fuel
        infer := fastInfer fe natOk strOk fuel
        defeq := fastDefeq fe natOk strOk fuel
        annotate := fastAnnotate fe natOk strOk fuel
        inferIO := fastInferIO fe natOk strOk fuel } fe natOk strOk d a b) d a b

@[specialize mode md] def fastAnnotate (fe : FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _, _ => throw (.internal "fuel exhausted: annotate")
  | fuel + 1, d, e =>
    memoAnnotIFast natOk strOk
      (fun d e => annotateBodyIFast
        { whnfCore := fastWhnfCore fe natOk strOk fuel
          whnf := fastWhnf fe natOk strOk fuel
          infer := fastInfer fe natOk strOk fuel
          defeq := fastDefeq fe natOk strOk fuel
          annotate := fastAnnotate fe natOk strOk fuel
          inferIO := fastInferIO fe natOk strOk fuel } fe natOk strOk d e) d e

@[specialize mode md] def fastInferIO (fe : FEnv md) (natOk strOk : Bool) :
    Nat → Nat → Expr md → (CheckCM md) (Expr md)
  | 0, _, _ => throw (.internal "fuel exhausted: infer")
  | fuel + 1, d, e =>
    if mode.ioGate then
      memoInferIFast (·.inferIOC) (fun st mp => { st with inferIOC := mp })
        (fun d e => inferBodyIOIFast mode
          { whnfCore := fastWhnfCore fe natOk strOk fuel
            whnf := fastWhnf fe natOk strOk fuel
            infer := fastInferIO fe natOk strOk fuel
            defeq := fastDefeq fe natOk strOk fuel
            annotate := fastAnnotate fe natOk strOk fuel
            inferIO := fastInferIO fe natOk strOk fuel } fe natOk strOk d e) d e
    else
      memoInferIFast (·.inferC) (fun st mp => { st with inferC := mp })
        (fun d e => inferBodyIFast mode
          { whnfCore := fastWhnfCore fe natOk strOk fuel
            whnf := fastWhnf fe natOk strOk fuel
            infer := fastInfer fe natOk strOk fuel
            defeq := fastDefeq fe natOk strOk fuel
            annotate := fastAnnotate fe natOk strOk fuel
            inferIO := fastInferIO fe natOk strOk fuel } fe natOk strOk d e) d e
end

set_option warn.classDefReducibility false in
@[inline] def coreKnotIFast (fe : FEnv md) (fuel : Nat) : CoreFnsI md :=
  let natOk := natLitSupportedF fe
  let strOk := strLitSupportedAfterNat fe natOk
  { whnfCore := fastWhnfCore mode fe natOk strOk fuel
    whnf := fastWhnf mode fe natOk strOk fuel
    infer := fastInfer mode fe natOk strOk fuel
    defeq := fastDefeq mode fe natOk strOk fuel
    annotate := fastAnnotate mode fe natOk strOk fuel
    inferIO := fastInferIO mode fe natOk strOk fuel }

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

private theorem coreKnotIFast_eq (fe : FEnv md) :
    ∀ fuel, coreKnotI mode fe fuel = coreKnotIFast mode fe fuel
  | 0 => by
    unfold coreKnotI coreKnotIFast
    congr 1
    · funext c d e; simp only [fastWhnfCore]
    · funext d e; simp only [fastWhnf]
    · funext d e; simp only [fastInfer]
    · funext d a b; simp only [fastDefeq]
    · funext d e; simp only [fastAnnotate]
    · funext d e; simp only [fastInferIO]
  | fuel + 1 => by
    have ih := coreKnotIFast_eq fe fuel
    have hstr : strLitSupportedAfterNat fe (natLitSupportedF fe) = strLitSupportedF fe := rfl
    have hio : (coreKnotI mode fe fuel).ioView =
        { whnfCore := fastWhnfCore mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          whnf := fastWhnf mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          infer := fastInferIO mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          defeq := fastDefeq mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          annotate := fastAnnotate mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          inferIO := fastInferIO mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel } := by
      rw [ih]; unfold coreKnotIFast; dsimp only; rw [hstr]; rfl
    have hknot : coreKnotI mode fe fuel =
        { whnfCore := fastWhnfCore mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          whnf := fastWhnf mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          infer := fastInfer mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          defeq := fastDefeq mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          annotate := fastAnnotate mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel
          inferIO := fastInferIO mode fe (natLitSupportedF fe) (strLitSupportedF fe) fuel } := by
      rw [ih]; unfold coreKnotIFast; dsimp only; rw [hstr]
    unfold coreKnotI coreKnotIFast
    dsimp only
    rw [hstr]
    congr 1
    · funext c d e
      have hconst : ∀ (g a : Expr md) (cn : Key md) (us : List Level),
          Expr.getAppFn g = .const cn us →
          whnfCoreBodyI mode (coreKnotI mode fe fuel) fe c d (.app g a) =
            (match fe.find? cn with
            | some (.recInfo cv mI rP rules) =>
              if sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen (.app g a) 0 then
                let args := Expr.getAppArgsArr (.app g a)
                if hmI : mI < args.size then
                  let r := coreKnotI mode fe fuel
                  (do
                    match ← iotaRecStepArrI mode r fe d cn us cv mI rP rules (.app g a) args hmI with
                    | .reduced e'' | .raw e'' =>
                      if mI + 1 == args.size then pure (.next e'')
                      else do
                        let v' ← whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1) e''
                        whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) v' args (mI + 1)
                    | .app rhs vals =>
                      if mI + 1 == args.size then whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) rhs vals 0
                      else do
                        let step ← whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) rhs vals 0
                        let v' ← LoopStep.run (whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1)) step
                        whnfAppR mode r fe c d (whnfCoreLoopFuel - 1) v' args (mI + 1)
                    | .none => pure (.done (.app g a))) >>=
                    LoopStep.run (whnfCoreLoopFast mode r fe c d (whnfCoreLoopFuel - 1))
                else pure (.app g a)
              else pure (.app g a)
            | _ => pure (.app g a)) := by
        intro g a cn us hgf
        have hfl : whnfCoreLoopFuel = (whnfCoreLoopFuel - 1) + 1 := by
          unfold whnfCoreLoopFuel; rfl
        rw [whnfCoreBodyI, whnfCoreLoopI_eq_whnfCoreLoopFast, hfl, whnfCoreLoopFast,
          whnfCoreStepR]
        simp only [Expr.getAppFn, hgf, isStuckHeadC, ↓reduceIte, whnfStuckR]
        cases fe.find? cn with
        | none => rfl
        | some ci =>
          cases ci with
          | recInfo cv mI rP rules =>
            dsimp only
            split
            · split
              · rfl
              · rfl
            · rfl
          | _ => rfl
      rw [fastWhnfCore.eq_def]
      cases c with
      | true =>
        simp only [↓reduceIte, memoWhnfCoreCheapI]
        cases e with
        | app g a =>
          dsimp only
          cases hgf : g.getAppFn with
          | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
          | const cn us =>
            dsimp only
            rw [hconst g a cn us hgf, hknot]
            rfl
          | _ => simp only [hknot]
        | _ => simp only [hknot]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, memoWhnfCoreFullI]
        cases e with
        | app g a =>
          dsimp only
          cases hgf : g.getAppFn with
          | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
          | const cn us =>
            dsimp only
            rw [hconst g a cn us hgf, hknot]
            rfl
          | _ => simp only [hknot, memoEIFast_eq]
        | _ => simp only [hknot, memoEIFast_eq]
    · funext d e
      cases fuel with
      | zero =>
        rw [fastWhnf.eq_def]
        simp only [hknot, whnfBodyIFast_eq, memoWhnfIFast_eq]
      | succ fuel' =>
        rw [fastWhnf.eq_def]
        cases e with
        | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | lit _ =>
          simp only [memoWhnfI, isWhnfStuck, ↓reduceIte]
        | const c us =>
          have hconstWhnf :
              memoWhnfI fe (fun d e => whnfBodyI (coreKnotI mode fe (fuel' + 1)) fe d e) d (.const c us) =
              match fe.find? c with
              | some (.defnInfo cv v _) =>
                if sameLen us cv.levelParams then
                  memoEI (·.whnfC) (fun st mp => { st with whnfC := mp })
                    (fun d _ => do
                      let v' ← constValAtWithM c cv v us
                      whnfLoopFastN (coreKnotI mode fe (fuel' + 1)) fe (natLitSupportedF fe) d
                        (whnfLoopFuel - 1) v') d (.const c us)
                else pure (.const c us)
              | _ => pure (.const c us) := by
            unfold memoWhnfI isWhnfStuck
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
                  refine memoEI_congr_eq _ _ ?_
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
                  rw [hunf]
                  simp only [bind_assoc, pure_bind]
                · have hlen' : (us.length == cv.levelParams.length) = false := by
                    rw [← sameLen_eq]; exact Bool.eq_false_iff.mpr hlen
                  have hne : (us.length != cv.levelParams.length) = true := by
                    simp [bne, hlen']
                  rw [ite_eq_left hne, ite_eq_right hlen]
              | _ => rfl
          rw [hconstWhnf]
          dsimp only
          rw [← hknot]
          simp only [memoEIFast_eq]
          rfl
        | app g a =>
          have hwcApp : ∀ (cn : Key md) (us : List Level),
              Expr.getAppFn g = .const cn us →
              (∀ cv mI rP rules, fe.find? cn = some (.recInfo cv mI rP rules) →
                (sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen (.app g a) 0) = false) →
              (coreKnotI mode fe (fuel' + 1)).whnfCore false d (.app g a) = pure (.app g a) := by
            intro cn us hgf hnotRec
            rw [hknot]; dsimp only; rw [fastWhnfCore.eq_def]
            simp only [hgf]
            cases hfc : fe.find? cn with
            | none => rfl
            | some ci =>
              cases ci with
              | recInfo cv mI rP rules =>
                dsimp only
                rw [ite_eq_right (by rw [hnotRec cv mI rP rules hfc]; exact Bool.false_ne_true)]
              | _ => rfl
          have hfl : (whnfLoopFuel - 1) + 1 = whnfLoopFuel := by
            unfold whnfLoopFuel; rfl
          cases hgf : Expr.getAppFn g with
          | sort _ | fvar _ _ | forallE _ _ _ | lit _ =>
            simp only [memoWhnfI, isWhnfStuck, hgf, ↓reduceIte]
          | const c us =>
            dsimp only
            unfold memoWhnfI isWhnfStuck
            simp only [hgf]
            cases hfc : fe.find? c with
            | none =>
              dsimp only
              cases hu : us.isEmpty with
              | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
                cases c with
                | role r =>
                  cases r <;>
                    simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                      hknot, whnfBodyIFast_eq, memoEIFast_eq]
                | id _ | aux _ _ =>
                  simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                    Bool.not_false, ↓reduceIte]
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
                  · rw [ite_eq_left hlen, ← hknot, memoEIFast_eq]
                    refine memoEI_congr_eq _ _ ?_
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
                    rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast,
                      hwc, pure_bind, hrn, pure_bind]
                    have hunf : unfoldDefinitionI fe (.app g a) =
                        (constValAtWithM c cv v us >>= fun v' =>
                          pure (some (Expr.reApplySpine v' (.app g a)))) := by
                      unfold unfoldDefinitionI unfoldInfoC unfoldWithInfoI
                      simp only [Expr.getAppFn, hgf, hfc, hlen, ↓reduceIte, bind_assoc, pure_bind]
                    rw [hunf]; simp only [bind_assoc, pure_bind]
                  · rw [ite_eq_right hlen, memoEIFast_eq]
                    refine memoEI_congr_eq _ _ ?_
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
                    rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast,
                      hwc, pure_bind, hrn, pure_bind]
                    have hunf : unfoldDefinitionI fe (.app g a) = pure none := by
                      unfold unfoldDefinitionI unfoldInfoC
                      simp only [Expr.getAppFn, hgf, hfc, ite_eq_right hlen]
                    rw [hunf]; simp only [pure_bind]
                · rw [ite_eq_right hnot]; simp only [hknot, whnfBodyIFast_eq, memoEIFast_eq]
              | recInfo cv mI rP rules =>
                dsimp only
                rw [ite_eq_right Bool.false_ne_true]
                by_cases hcond : (!(sameLen us cv.levelParams && mI + 1 ≤ Expr.appSpineLen (.app g a) 0) &&
                    (!us.isEmpty || !isNatReduceKey c)) = true
                · rw [ite_eq_left hcond, memoEIFast_eq]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                  rcases hcond with ⟨hnotRec, hnot⟩
                  have hwc : (coreKnotI mode fe (fuel' + 1)).whnfCore false d (.app g a) =
                      pure (.app g a) :=
                    hwcApp c us hgf (fun _ _ _ _ h => by
                      rw [hfc] at h; cases h; exact hnotRec)
                  have hrn : reduceNatIFast (coreKnotI mode fe (fuel' + 1)) fe
                      (natLitSupportedF fe) d (.app g a) = pure none :=
                    reduceNatIFast_none_of_not_natKey _ fe _ d hgf hnot
                  refine memoEI_congr_eq _ _ ?_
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
                  rw [← whnfBodyIFast_eq, whnfBodyIFast, hstep, whnfStepRFast,
                    hwc, pure_bind, hrn, pure_bind]
                  have hunf : unfoldDefinitionI fe (.app g a) = pure none := by
                    unfold unfoldDefinitionI unfoldInfoC
                    simp only [Expr.getAppFn, hgf, hfc]
                  rw [hunf]; simp only [pure_bind]
                · rw [ite_eq_right hcond]; simp only [hknot, whnfBodyIFast_eq, memoEIFast_eq]
              | _ =>
                dsimp only
                cases hu : us.isEmpty with
                | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
                  cases c with
                  | role r =>
                    cases r <;>
                      simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                        hknot, whnfBodyIFast_eq, memoEIFast_eq]
                  | id _ | aux _ _ =>
                    simp only [isNatReduceKey, NatBinOp.ofKey?, Option.isNone,
                      Bool.not_false, ↓reduceIte]
          | _ =>
            simp only [memoWhnfI, isWhnfStuck, hgf, Bool.false_eq_true, ↓reduceIte,
              hknot, whnfBodyIFast_eq, memoEIFast_eq]
        | bvar _ | letE _ _ _ _ | proj _ _ _ =>
          simp only [hknot, whnfBodyIFast_eq, memoWhnfIFast_eq]
    · funext d e; simp only [fastInfer, hknot, inferBodyIFast_eq, memoInferIFast_eq]
    · funext d a b
      rw [fastDefeq, ← hknot]
      exact (memoDefeqIFast_eq _ _ d a b (fun hne => defeqBodyNoEqIFast_eq mode _ fe d hne)).symm
    · funext d e; simp only [fastAnnotate, hknot, annotateBodyIFast_eq, memoAnnotIFast_eq]
    · funext d e
      cases hgate : mode.ioGate with
      | true => simp only [fastInferIO, hgate, ↓reduceIte, hio, inferBodyIOIFast_eq, memoInferIFast_eq]
      | false => simp only [fastInferIO, hgate, Bool.false_eq_true, ↓reduceIte, hknot, inferBodyIFast_eq, memoInferIFast_eq]

@[csimp] theorem coreKnotI_eq_fast : @coreKnotI = @coreKnotIFast := by
  funext mode md fe fuel
  exact coreKnotIFast_eq mode fe fuel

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
