module

import IxCK.Kernel.Level
import IxCK.Kernel.ExprOps
public import IxCK.Kernel.CoreDefs

@[expose] public section

/-!
# The checker core, in open-recursion style

Every core function is written **once**, as a non-recursive *body*
parameterized over a record of the mutually recursive entry points
(`CoreFns`) and polymorphic in the monad.  All recursion is routed
through the record — bodies never call themselves, and the few helpers
that do recurse (`iotaCerts`, `defEqList`, `structEtaProjCerts`) do so
structurally on a list.  Fuel lives only in the *knots* that tie the
record: the pure knot (`Ix.Kernel.TypeChecker`) instantiates the
bodies at `CheckM` and is the verification's subject; the cached knot
(`Ix.Kernel.Cached.CoreC`) instantiates them over the cached
representation with the memo caches and is what the checker executes.
(A third, *memoized* knot over plain `Expr` — `Kernel/TypeCheckerC.lean`
— was the executed one until the cached tier replaced it; it and its
call discipline are gone.)  A refinement
bridge relates the two (see DESIGN.md).

The reduction loop follows the official kernel (`whnfCore` never
delta-unfolds; `whnf` iterates `whnfCore → reduceNat → unfold one
definition`), and definitional equality starts with the syntactic fast
path and tries proof irrelevance before structural congruence.
Inference re-checks the application argument and the λ-annotation: the
soundness claims re-derive their membership slots from those checks at
their own fuel.  The official kernel's *infer-only* mode is deferred
until the refinement bridge's fuel-determinism machinery lands
(DESIGN.md).

Verification: `Ix.Kernel.Model.*` and `Ix.Kernel.Verify.*` (claims),
`Ix.Kernel.Verify.*` (inversions), both stated against the bodies with
hypotheses about the record and discharged by one induction at the
knot.

The core's **fuel-free helpers** — everything a body reads that
mentions no monad, no record and no fuel (`unfoldDefinition`, the
literal guards, the certified `Nat` operations' tables, the η
fabrications, the install-time rule bits, `betaGateFires`, …) — live
in `IxCK/Kernel/CoreDefs.lean` and are
re-exported here, so that a relational description of the core's
moves can name them without importing the bodies.
-/

namespace Ix.Kernel

/-! ## Failure messages -/

/-- **What a failure shows beside its message** (display only): the
terms it is about, each with its role (`"argument"`, `"has type"`, …), and the
binders it was thrown under, each at the depth it was opened at (the binder of
`fvar d`), outermost first. -/
structure FailureDisplay (md : Mode) where
  terms : List (String × Expr md) := []
  binders : List (Nat × BinderMeta) := []

/-- The empty failure display. -/
@[inline] def FailureDisplay.empty : Squash (FailureDisplay md) := Squash.mk {}

/-- Failure displays compare equal: a `Squash` is a subsingleton. -/
instance : DecidableEq (Squash (FailureDisplay md)) := fun a b => isTrue (Subsingleton.elim a b)
instance : Repr (Squash (FailureDisplay md)) := ⟨fun _ _ => "⟨display⟩"⟩

/-- **A part of a failure's message**: fixed prose, the key of a constant
the failure is about, or a number. Keys stay keys: the mode's renderer
spells them (`Msg.render`).

A prose part carries the failure's display (`FailureDisplay`): a
subsingleton, so two failures that differ only there are equal, and only the
renderers outside the kernel read it. Only the first prose part of a message
holds one (`Msg.mapDisplay`). -/
inductive MsgPart (md : Mode) where
  | text (s : String) (display : Squash (FailureDisplay md) := FailureDisplay.empty)
  | key (k : Key md)
  | nat (n : Nat)
  deriving DecidableEq, Repr

/-- **A failure's message**: its parts, in order. -/
abbrev Msg (md : Mode) := List (MsgPart md)

/-- The message of fixed prose. -/
instance : Coe String (Msg md) := ⟨fun s => [.text s]⟩

/-- What a `msg!` interpolation turns a value into. -/
class ToMsg (md : Mode) (α : Type) where
  toMsg : α → Msg md

instance : ToMsg md String := ⟨fun s => [.text s]⟩
instance : ToMsg md (Key md) := ⟨fun k => [.key k]⟩
instance : ToMsg md Nat := ⟨fun n => [.nat n]⟩
instance : ToMsg md (Msg md) := ⟨id⟩

/-- **`msg!"…{k}…"`**: a message from an interpolated string, as `s!` builds
a string; a key interpolates as a key part, a number as a number part, a
string as prose. -/
syntax:max "msg!" interpolatedStr(term) : term

macro_rules
  | `(msg! $interpStr) => do
    interpStr.expandInterpolatedStr (← `(Ix.Kernel.Msg _)) (← `(Ix.Kernel.ToMsg.toMsg))

/-- A message part with its key spelled by `spell` (the display is not
printed: the renderers of `.meta` and `.source` read it outside the kernel). -/
def MsgPart.render (spell : Key md → String) : MsgPart md → String
  | .text s _ => s
  | .key k => spell k
  | .nat n => toString n

/-- A message with its keys spelled by `spell`. -/
def Msg.render (spell : Key md → String) (m : Msg md) : String :=
  String.join (m.map (MsgPart.render spell))

/-- A message part with its key renamed (a display is dropped: its terms are
the other mode's). -/
def MsgPart.mapKeys (σ : Key md → Key md') : MsgPart md → MsgPart md'
  | .text s _ => .text s
  | .key k => .key (σ k)
  | .nat n => .nat n

/-! ### A failure's display

The checker puts what a failure is about on its message at run time, outside
`.anon`: the terms (`Msg.withTerms`) and the binders it was thrown under
(`CheckError.underChain`, through `withChain` in the cached core). Both are
the identity in the logic, because a display is a subsingleton, so no
statement or proof sees them: each is a `@[reducible]` identity whose
run-time version is substituted by a `@[csimp]` equation. -/

/-- The first prose part's display, updated by `f`. -/
def Msg.mapDisplay (f : FailureDisplay md → FailureDisplay md) : Msg md → Msg md
  | [] => []
  | .text s d :: rest => .text s (Squash.lift d fun x => Squash.mk (f x)) :: rest
  | p :: rest => p :: Msg.mapDisplay f rest

/-- Updating a display changes no message. -/
theorem Msg.mapDisplay_eq (f : FailureDisplay md → FailureDisplay md) (m : Msg md) :
    Msg.mapDisplay f m = m := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | text s d =>
      show MsgPart.text s _ :: rest = MsgPart.text s d :: rest
      rw [Subsingleton.elim (Squash.lift d fun x => Squash.mk (f x)) d]
    | key k => exact congrArg _ ih
    | nat n => exact congrArg _ ih

/-- **The message `m` of a failure about the terms `ts`** (display only): `m`
itself; at run time (`withTermsImpl`) the terms go on its display. -/
@[reducible] def Msg.withTerms (m : Msg md) (_ts : List (String × Expr md)) : Msg md := m

/-- The run-time `Msg.withTerms`: the terms on the display, outside `.anon`. -/
def Msg.withTermsImpl (m : Msg md) (ts : List (String × Expr md)) : Msg md :=
  match md with
  | .anon => m
  | .meta | .source => Msg.mapDisplay (fun d => { d with terms := ts }) m

@[csimp] theorem Msg.withTerms_eq_impl : @Msg.withTerms = @Msg.withTermsImpl := by
  funext md m ts
  cases md <;> simp only [Msg.withTerms, Msg.withTermsImpl, Msg.mapDisplay_eq]

/-- A message with its keys renamed. -/
def Msg.mapKeys (σ : Key md → Key md') (m : Msg md) : Msg md' :=
  m.map (MsgPart.mapKeys σ)

/-- **The verdict of a failure, everywhere in the binary** — the one
error type the whole accept path reports: the kernel's
steps, the fold, and the frontend's parse and prelude alike.  The
three cases are the three verdicts the driver exits with
(`CheckError.exitCode`, `Main.lean`): 2 declined, 1 rejected, 3 an
error of unclear cause or a malformed input.

Where a failure has a POSITION the type is `CheckError × Nat`, and the
`Nat` is read in the step's own unit: the input's LINE number in the
frontend (`IxCK/Kernel/Frontend/Export.lean`; 0 where no line is meant,
as in the size guard, which refuses the input before reading it) and
the record's position in the list the fold folds
(`Ix.Kernel.Cached.checkDecls`).  The two are in the same type because
the driver chains the steps, and the main corollary states that chain
(`IxCK/Kernel/MainTheorem.lean`).

**Structured**: a failure's message is a `Msg md`,
fixed prose around the keys it is about (`MsgPart`), and the checker never
spells a key. Each mode's renderer does (`CheckError.render`: `.anon` short
hexadecimal, `.meta` names with their address, `.source` Lean names), and a
renaming maps the keys (`CheckError.mapKeys`). No control flow reads a
message. -/
inductive CheckError (md : Mode) where
  | notImplemented (what : Msg md)
  | invalid (msg : Msg md)
  | internal (msg : Msg md)
  deriving Repr

namespace CheckError

/-- A failure's message, without its verdict. -/
def msg : CheckError md → Msg md
  | .notImplemented m | .invalid m | .internal m => m

/-- The verdict's prefix, as a message spells it. -/
def verdictPrefix : CheckError md → String
  | .notImplemented _ => "not implemented yet: "
  | .invalid _ => "invalid: "
  | .internal _ => "internal error: "

/-- **The renderer**: the verdict's prefix and the message, with each key
spelled by `spell` (the mode's spelling: `Key.toName` for `.anon` and
`.source`, the display table's for `.meta`). -/
def render (spell : Key md → String) (e : CheckError md) : String :=
  e.verdictPrefix ++ e.msg.render spell

/-- **Renaming the keys of a failure** (the renaming lemma maps
errors): the verdict and the prose stay. -/
def mapKeys (σ : Key md → Key md') : CheckError md → CheckError md'
  | .notImplemented m => .notImplemented (Msg.mapKeys σ m)
  | .invalid m => .invalid (Msg.mapKeys σ m)
  | .internal m => .internal (Msg.mapKeys σ m)

/-- The failure with its display updated by `f`. -/
def mapDisplay (f : FailureDisplay md → FailureDisplay md) : CheckError md → CheckError md
  | .notImplemented m => .notImplemented (Msg.mapDisplay f m)
  | .invalid m => .invalid (Msg.mapDisplay f m)
  | .internal m => .internal (Msg.mapDisplay f m)

/-- Updating a display changes no failure. -/
theorem mapDisplay_eq (f : FailureDisplay md → FailureDisplay md) (e : CheckError md) :
    e.mapDisplay f = e := by
  cases e <;> simp only [mapDisplay, Msg.mapDisplay_eq]

/-- The binders of the chain at the head of `e` (binders of `e`'s own kind:
a λ-chain or a ∀-chain), opened from depth `d`, outermost first. -/
def chainFrames (d : Nat) : Expr md → List (Nat × BinderMeta)
  | .lam _ b m => (d, m) :: (if b matches .lam .. then chainFrames (d + 1) b else [])
  | .forallE _ b m => (d, m) :: (if b matches .forallE .. then chainFrames (d + 1) b else [])
  | _ => []

/-- **A failure thrown under the binder chain at the head of `e`, opened
from depth `d`** (display only): the chain's binders before those the display
holds (which were opened inside it). -/
def underChain (d : Nat) (e : Expr md) (err : CheckError md) : CheckError md :=
  err.mapDisplay fun disp => { disp with binders := chainFrames d e ++ disp.binders }

end CheckError

/-- The default rendering: keys as `Key.toName` spells them, as every message
read before step 6. -/
instance : ToString (CheckError md) := ⟨CheckError.render (fun k => toString k)⟩

/-- A failure inside a message (an evidence check's): its verdict's prefix and
its message, as the default rendering spells it. -/
instance : ToMsg md (CheckError md) := ⟨fun e => .text e.verdictPrefix :: e.msg⟩

abbrev CheckM (md : Mode) := Except (CheckError md)

/-- **The verdict at a constant the environment does not know.**

`sorryAx` is the one axiom the checker tolerates as a *declaration*
and installs nothing for (`sorryAxName`,
`IxCK/Kernel/Basis/Names.lean`): an export declares it whenever
its module mentions `sorry`, so the record is skipped and the stream
goes on — but there is no set model for it, so a *use* is a
positively detected unsupported feature and the run DECLINES, at the
record that uses it.  Every other unresolved name is a malformed
stream: a REJECT, with the message unchanged.

This is the choke point, because the guard that keeps unresolved
constants out of stored terms (`Expr.constsResolve`) runs *after* the
annotation pass, and annotation infers every binder domain's sort —
so a `sorryAx` in a domain reaches inference first.  Its companion
`unresolvedConstsError` (`IxCK/Kernel/CheckerBase.lean`) decides
the same question at the guard, for the `sorryAx` occurrences
inference never reaches. -/
def unknownConstError (n : Key md) : CheckError md :=
  if n = sorryAxName then .notImplemented "use of the sorryAx axiom"
  else if n.isCompilerTrust then .notImplemented msg!"use of compiler-trust constant {n}"
  else .invalid msg!"unknown constant {n}"

/-- The record of mutually recursive core entry points.  `whnfCore`
computes a head normal form without delta — its first argument is the
official kernel's `cheap_proj` flag (`whnfCoreBody`); `whnf` is the full reduction
loop; `infer` is type inference;
`defeq` is definitional equality; `annotate` computes binder
annotations (and is the one place typing is checked). -/
structure CoreFns (md : Mode) (m : Type → Type u) where
  whnfCore : Bool → Nat → Expr md → m (Expr md)
  whnf : Nat → Expr md → m (Expr md)
  infer : Nat → Expr md → m (Expr md)
  defeq : Nat → Expr md → Expr md → m Bool
  annotate : Nat → Expr md → m (Expr md)
  /-- Type inference at the **infer-only grade**: the
  official kernel's `infer_type_core(e, infer_only = true)`, the entry
  every *internal* inference call site uses — a subject that already
  carries a validated annotation invariant (`WellDenotedV` in the P
  claims) is re-inferred without re-establishing it.  The knot decides
  the grade's meaning per mode: at a gate-off mode (`μ.betaGate =
  false`) this is the full `infer`, verbatim (the flag is ignored,
  the R clause); at the gated mode (`.verified`, the P core)
  it is the io body, whose application clause skips the per-argument
  certificate at a `.never` binder under the graph-regime license
  (`IxCK/Kernel/Model/IOLicense.lean`).  The **shipped** trusted core
  selects the io body too (`CheckMode.ioGate` is `true` at both
  modes, the licence ruling of 2026-09-06); this mode-parametric
  spelling is not the thing that ships, so `μ.betaGate` here stays the
  P tier's own bit, and the two agree at `.verified`. -/
  inferIO : Nat → Expr md → m (Expr md)

/-- The **io-grade view** of a core record: the record whose full-grade
`infer` slot is the io slot, so that a body written against `r.infer`
recurses at the io grade when handed `r.ioView`.  This is how the io
inference body propagates its own grade (official: `infer_type_core`
passes `infer_only` down) without a textual twin. -/
def CoreFns.ioView {m : Type → Type u} (r : (CoreFns md) m) : (CoreFns md) m :=
  { r with infer := r.inferIO }

/-- Lift a fuel-style partial result; `none` is an internal error. Its
arguments do not name the mode, so it takes the error class in the form whose
error type the monad determines (`MonadExcept`, an `outParam`): a call site's
mode is its monad's. -/
def liftFueled {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (what : String) : Option α → m α
  | some a => pure a
  | none => throw (.internal msg!"fuel exhausted: {what}")

section Bodies

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/- The three-mode setting: definitions below that mention
`mode` take it as their first explicit argument (after the monad
instances).  Only the seven TT-lane check sites branch on it, through
`CheckMode.ttChecks`; at `.ttModel` the checker is exactly the pre-#147
one, at `.verified` (the default) the seven checks are skipped. -/
variable (mode : CheckMode)

with_core_view
/-- Literal acceleration (the official kernel's `reduceNat`, run in the
`whnf` loop *before* delta-unfolding): pack `Nat.succ` applied to a
literal back into a literal.  Binary operations on literal arguments
are added with the verified fast-path capabilities (see DESIGN.md);
until then only the constructor packing reduces. -/
def reduceNat (r : (CoreFns md) m) (env : Env md) (depth : Nat) (e : Expr md) :
    m (Option (Expr md)) := do
  match e with
  | .app (.const c []) a =>
    if c = natSuccName ∧ natLitSupported env then
      -- the argument is reduced first (as for the operations below):
      -- literals reach `succ` wrapped in `OfNat`/instance towers, and a
      -- missed packing here defeats the binary fast paths downstream,
      -- which then delta-grind the `brecOn` below-tower unarily
      match rawNatLit? (← r.whnf depth a) with
      | some n => pure (some (.lit (.natVal (n + 1))))
      | none => pure none
    -- Official `reduce_nat` (`type_checker.cpp:639-668`) has only
    -- `Nat.succ` and the fourteen binary operations (no `Nat.pred` or
    -- `Nat.log2` literal fast paths). `Nat.pred` stays a certified
    -- structural operation because `Nat.sub`'s recurrence names it;
    -- `Nat.log2` is absent entirely.
    else pure none
  | .app (.app (.const c []) a) b =>
    if (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
        c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
        c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
        c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
        c = natShiftLeftName ∨ c = natShiftRightName) ∧
        natOpStored env c = true then
      -- Official `reduce_bin_nat_op` (`type_checker.cpp:606-614`):
      -- the FIRST argument is head-normalised and, unless it is a
      -- literal, the step fails WITHOUT touching the second.  A
      -- two-scrutinee `match` would whnf both up front, evaluating
      -- `slow n` in `Nat.add o (slow n)` with `o` opaque where official
      -- never does.
      match rawNatLit? (← r.whnf depth a) with
      | some n₁ =>
        match rawNatLit? (← r.whnf depth b) with
        | some n₂ => pure (natOpResultExec c n₁ n₂)
        | none => pure none
      | none => pure none
    else if natOpWfNames.contains c ∧ natLitSupported env then
      match rawNatLit? (← r.whnf depth a) with
      | some _ =>
        match rawNatLit? (← r.whnf depth b) with
        | some _ => throw (.notImplemented
            msg!"native Nat computation on literals ({c})")
        | none => pure none
      | none => pure none
    else pure none
  | _ => pure none

with_core_view
/-- Certify a spine against a recursor telescope: each argument's
inferred type is defeq to the corresponding (instantiated) domain.
This is what hands the soundness proof the memberships the iota
equations need, at every level assignment.

**The ι-slot licence**: at a *licensed* walk (`lic = true`, set only by
`iotaRec`'s two calls — the fire-time telescope runs, where the redex
is a subterm of the subject and carries its own `WellDenoted` app slots)
a slot whose `∀`-binder datum is `.never` is skipped: the membership
the run would establish follows from the slot and the head's
membership in the telescope's reading (`io_domain_transfer`,
`Model/IOLicense.lean`, consumed by `Certs.skip_sound` in
`Model/Rules/CertsSound.lean`).  The rescue's
synthetic-spine certifications (`majorToCtor`, the η/unit/K
fabrications) run at `lic = false`: a fabricated spine is not a
subterm of the subject and its grading is *produced* by this very
run, so gating it would be circular.  The fence is
`io_squash_no_transfer`'s witness: at a possibly-zero datum the skip
is unsound model-class-wide, so the licensed fragment is exactly
`.never`. -/
def iotaCerts (r : (CoreFns md) m) (env : Env md) (depth : Nat) (lic : Bool) :
    (Expr md) → List (Expr md) → m Bool
  | _, [] => pure true
  | .forallE ty body mb, arg :: rest =>
    if lic && mb.pw.isNever then
      iotaCerts r env depth lic (body.instantiate1 arg) rest
    else do
      -- the spine certificate's inference at the io grade
      let ta ← r.inferIO depth arg
      if ← r.defeq depth ta ty then
        iotaCerts r env depth lic (body.instantiate1 arg) rest
      else pure false
  | _, _ :: _ => pure false

with_core_view
/-- Pairwise definitional equality of two spines (used to check a
major's constructor parameters against the recursor's). -/
def defEqList (r : (CoreFns md) m) (env : Env md) (depth : Nat) :
    List (Expr md) → List (Expr md) → m Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← r.defeq depth a b then
      defEqList r env depth as bs
    else pure false
  | _, _ => pure false

with_core_view
/-- The canonical-index comparison of a firing ι redex.  Where the recursor has indices (`rP < mI`) the residual of
the constructor's telescope `tyCtor` along the major's spine `margs`
must agree, past the `cnP` parameters, with the recursor's index
arguments `idx` — the model's iota equation only speaks about the
canonical indices.  At `mI = rP` there is nothing to compare (the law's
`IotaIndexPin` is discharged by `Or.inl rfl`) and the block is
skipped. -/
def iotaIndexOk (r : (CoreFns md) m) (env : Env md) (depth : Nat) (mI rP cnP : Nat)
    (tyCtor : Expr md) (margs idx : List (Expr md)) : m Bool :=
  if mI = rP then pure true
  else
    match piResidual tyCtor margs with
    | some residual => defEqList r env depth (residual.getAppArgs.drop cnP) idx
    | none => pure false

with_core_view
/-- Proof irrelevance certification: both sides' types whnf to the
basis unit type (all of whose inhabitants are the proof point in the
model), or both sides' types' *sorts* are `Prop`.  In the model
everything inhabiting a proposition is the proof point, so any two such
terms are equal, and soundness needs no common-type check.  Lean's
kernel does compare the two propositions, and two proofs can reach
conversion with propositions that differ even after their earlier
arguments matched (an argument both propositions depend on, equated by
proof irrelevance itself): `propIrrelCommit`, which `defeqBody` runs
before lazy delta, makes that comparison, and its answer is final. -/
def proofIrrel (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool := do
  -- every inference here is at the io grade (official's
  -- is_def_eq_proof_irrel runs infer_type — always infer_only)
  let ta ← r.inferIO depth a
  if isUnitLikeTy env (← r.whnf depth ta) then
    let tb ← r.inferIO depth b
    if isUnitLikeTy env (← r.whnf depth tb) then
      pure true
    else
      pure false
  else
    match ← r.whnf depth (← r.inferIO depth ta) with
    | .sort uT =>
      let okA ← liftFueled "level comparison" (Level.isEquiv uT .zero)
      let tb ← r.inferIO depth b
      match ← r.whnf depth (← r.inferIO depth tb) with
      | .sort vT =>
        let okB ← liftFueled "level comparison" (Level.isEquiv vT .zero)
        pure (okA && okB)
      | _ => pure false
    | _ => pure false

with_core_view
/-- **The hoisted proof-irrelevance test** (Option U): the
`Prop` branch of `proofIrrel` alone — official's
`is_def_eq_proof_irrel` has no unit-like branch; that test lives in
`stuckIrrel` (official's `is_def_eq_unit_like`, the last test of
`is_def_eq_core`), which `proofIrrel` still serves.

Before the io inferences, the head-symbol readers decide both fast
arms, **in both modes** (user ruling, 2026-09-06: the fast readers are
part of the real checker, and the trusted mode is the real checker
with certification-only work omitted — a reader that replaces
inference is not certification-only work).  The **"not a proof" arm**:
a side whose annotation datum says "not a proposition" refuses the
shortcut outright (`notProofFast`, `IxCK/Kernel/PropRead.lean`).
Refusing is always sound — the P row is stated at `.ok true` — and the
arm's obligation is *agreement* with the slow path, recorded by the
landing census (DESIGN.md: 0 disagreements in 7.5 M calls).
The **"yes" arm** (`isProofFast` on both sides → `true`) is the
squash-regime licence, stage 3 of the same design
(`prf_of_isProofFast`, `IxCK/Kernel/Model/Rules/DefEqSoundKit.lean`), which the
verified mode's `DefEq.proofFast` rule consumes; the trusted mode is unverified and
inherits the arm without a row, as it inherits every other body. -/
def propIrrel (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool := do
  if notProofFast env.find? a || notProofFast env.find? b then
    pure false
  else if isProofFast env.find? a && isProofFast env.find? b then
    -- the yes arm: both heads' validated data say
    -- "a proposition at every valuation" — the squash-regime licence
    -- (`prf_of_isProofFast`, `IxCK/Kernel/Model/Rules/DefEqSoundKit.lean`)
    pure true
  else
  -- every inference here is at the io grade
  let ta ← r.inferIO depth a
  match ← r.whnf depth (← r.inferIO depth ta) with
  | .sort uT =>
    let okA ← liftFueled "level comparison" (Level.isEquiv uT .zero)
    let tb ← r.inferIO depth b
    match ← r.whnf depth (← r.inferIO depth tb) with
    | .sort vT =>
      let okB ← liftFueled "level comparison" (Level.isEquiv vT .zero)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false

with_core_view
/-- **Proof irrelevance as a decision** (official's
`is_def_eq_proof_irrel` and its use in `is_def_eq_core`,
`type_checker.cpp:1202-1203`): when both sides are proofs (`propIrrel`),
the answer is the comparison of their propositions, and it is final;
otherwise the test does not apply (`none`) and the comparison goes on.
A `false` here ends the comparison as Lean's does: two proofs of
propositions that are not definitionally equal are never compared by
their structure afterwards (con-leche's `irrel_commit` fixture, where
congruence would otherwise equate them through an argument the two
propositions depend on).  Lean applies the test whenever the left side
is a proof; this one needs both sides to be, so a proof against a
non-proof is left to the later checks, where it is never equal. -/
def propIrrelCommit (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m (Option Bool) := do
  if ← propIrrel r env depth a b then
    let ta ← r.inferIO depth a
    let tb ← r.inferIO depth b
    pure (some (← r.defeq depth ta tb))
  else pure none

with_core_view
/-- The per-projection telescope certificates of a structural eta
certification at a **projection-function** slot family (the modeled
path's): for every field index, the installed projection function's
telescope is certified against the type's arguments and the stuck
side.  A tower-backed family (the direct install's projection table)
has no per-field telescope and needs no certificate: its η law
(`TowerEtaLaw`) is keyed on the family's typing of the stuck side,
which the caller already holds. -/
def structEtaProjCerts (r : (CoreFns md) m) (env : Env md) (depth : Nat)
    (T : Key md) (us' : List Level) (targs : List (Expr md)) (b : Expr md)
    (lpsT : List LevelParam) : List Nat → m Bool
  | [] => pure true
  | i :: rest => do
    match env.find? (projFnName T i) with
    | some (.recInfo cvp _ _ _) =>
      if cvp.levelParams = lpsT ∧
          (cvp.type.stripPis (targs.length + 1)).isSome = true then
        if ← iotaCerts r env depth false
            (cvp.type.instantiateLevelParams cvp.levelParams us')
            (targs ++ [b]) then
          structEtaProjCerts r env depth T us' targs b lpsT rest
        else pure false
      else pure false
    | _ => pure false

with_core_view
/-- The structure-eta certificate against a *given* weak-head-normal
type of the stuck side (callers that already reduced it — the
stuck-major rescue — pass their own copy, so the certificate's facts
are in terms of that expression). -/
def structEtaCertWith (r : (CoreFns md) m) (env : Env md) (depth : Nat)
    (a b wtb : Expr md) : m Bool := do
  match a.getAppFn with
  | .const c us =>
    match env.find? c with
    | some (.ctorInfo cvc cnP cnF) =>
      if a.getAppArgs.length = cnP + cnF then
        match wtb.getAppFn with
        | .const T us' =>
          match env.find? T with
          | some (.indInfo cvT caps) =>
            if caps.eta = true ∧ caps.etaCtor = some c ∧
                reservedBasisNames.contains T = false ∧
                reservedBasisNames.contains c = false ∧
                wtb.getAppArgs.length = caps.etaParams ∧
                us'.length = cvT.levelParams.length ∧
                cvc.levelParams = cvT.levelParams ∧
                -- the former's telescope arity
                -- `(cvT.type.stripPis caps.etaParams).isSome` is
                -- `EnvWF`'s `IndCapsWF` clause: established at the
                -- block's install, read by the η row from the
                -- invariant
                -- the slot discipline: one entry kind across all fields
                (towerSlotsAll env T caps.etaFields ||
                  recSlotsAll env T caps.etaFields) = true then
              if ← liftFueled "level comparison"
                  (Level.isEquivList us us') then
                if ← iotaCerts r env depth false
                    (cvT.type.instantiateLevelParams cvT.levelParams
                      us') wtb.getAppArgs then
                  -- the per-slot certificates are for the projection-function
                  -- kind only; a tabled family has none
                  if ← (if towerSlotsAll env T caps.etaFields then pure true
                      else structEtaProjCerts r env depth T us'
                        wtb.getAppArgs b cvT.levelParams
                        (List.range caps.etaFields)) then
                    if ← defEqList r env depth
                        (a.getAppArgs.take caps.etaParams) wtb.getAppArgs then
                      -- synthetic-spine certification: the
                      -- fabricated constructor application is certified
                      -- against the constructor's own telescope, here
                      -- rather than at the callers, so that both
                      -- consumers get it (`majorToCtor`'s eta rescue ran
                      -- it already; `defeq`'s `structEtaCert`
                      -- did not).  TT-lane check: skipped
                      -- unless `mode.ttChecks`.
                      if ← (if mode.ttChecks then
                          iotaCerts r env depth false
                            (cvc.type.instantiateLevelParams
                              cvc.levelParams us)
                            (wtb.getAppArgs ++
                              etaProjs env T us' wtb.getAppArgs b
                                caps.etaFields)
                        else pure true) then
                        defEqList r env depth
                          (a.getAppArgs.drop caps.etaParams)
                          (etaProjs env T us' wtb.getAppArgs b
                            caps.etaFields)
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

with_core_view
/-- Structural eta certification for a stored eta-capable structure:
`a` is a fully applied constructor of a structure whose recorded
capabilities include eta, `b` inhabits that structure type, the
constructor's parameters are the type's arguments, and every field is
the corresponding installed projection function applied to `b`.  The
type application is additionally certified against the type former's
telescope (the memberships the stored eta law consumes).  The
parameter and field counts the certificate works at are the
capability RECORD's, which is what the stored law speaks; the
constructor's own counts gate the redex's shape and nothing else
(`etaCtorShape`). -/
def structEtaCert (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool := do
  -- The constructor-shape test FIRST:
  -- official `try_eta_struct_core` (`type_checker.cpp:824-829`) reads
  -- `s`'s head and arity syntactically and infers nothing unless they
  -- fit, avoiding redundant type inference and whnf on stuck pairs.
  if etaCtorShape env a then
    -- io grade
    let tb ← r.inferIO depth b
    let wtb ← r.whnf depth tb
    structEtaCertWith mode r env depth a b wtb
  else pure false

with_core_view
/-- Unit-likeness certification: `a` and `b` inhabit the same stored
unit-like family (the types are definitionally equal and the type
application is certified against the family's telescope), so their
values coincide by the stored unit law. -/
def structUnitCert (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool := do
  -- io grade
  let ta ← r.inferIO depth a
  let wta ← r.whnf depth ta
  match wta.getAppFn with
  | .const T us' =>
    match env.find? T with
    | some (.indInfo cvT caps) =>
      if caps.unitlike = true ∧
          reservedBasisNames.contains T = false ∧
          wta.getAppArgs.length = caps.unitParams ∧
          -- `(cvT.type.stripPis caps.unitParams).isSome` is `EnvWF`'s
          -- `IndCapsWF` clause, established at the block's install
          us'.length = cvT.levelParams.length then
        let tb ← r.inferIO depth b
        let wtb ← r.whnf depth tb
        if ← r.defeq depth wta wtb then
          iotaCerts r env depth false
            (cvT.type.instantiateLevelParams cvT.levelParams us')
            wta.getAppArgs
        else pure false
      else pure false
    | _ => pure false
  | _ => pure false

with_core_view
/-- Eta certification for a one-sided λ against a stuck term `b`: `b`'s
type whnfs to a `∀` whose domain is defeq to the λ's, and the λ's body is
pointwise the application of
`b`.  The λ is then `b`'s eta-expansion (soundness: `SetTheory.lam_eta`). -/
def etaCert (mode : CheckMode) (r : (CoreFns md) m) (_env : Env md) (depth : Nat)
    (ty₁ body₁ : Expr md) (m₁ : BinderMeta) (b : Expr md) :
    m Bool := do
  -- io grade
  let tb ← r.inferIO depth b
  match ← r.whnf depth tb with
  | .forallE ty₂ _ m₂ =>
    -- The λ's prop-ness annotation must agree with the
    -- product it η-expands (`lamR_eta`'s regime agreement) — checked
    -- LAST, like the defeq binder arms, so a mismatch fires only on
    -- an otherwise-successful η certification.  (This is the
    -- validated successor of the cod-agreement comparison that an
    -- earlier change deleted.)
    if ← r.defeq depth ty₂ ty₁ then
      unless ← r.defeq (depth + 1)
          (body₁.instantiate1 (.fvar depth ty₁))
          (.app b (.fvar depth ty₁)) do return false
      if mode.verifiedChecks && !(m₁.pw == m₂.pw) then
        throw (.notImplemented "sort-annotation mismatch (eta)")
      pure true
    else pure false
  | _ => pure false

with_core_view
/-- The fallback for structurally distinct stuck terms: structural eta
in either direction, unit-likeness, else proof irrelevance. -/
def stuckIrrel (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool := do
  if ← structEtaCert mode r env depth a b then pure true
  else if ← structEtaCert mode r env depth b a then pure true
  else if ← structUnitCert r env depth a b then pure true
  else proofIrrel r env depth a b

with_core_view
/-- Stuck-major rescue (`to_cnstr_when_K` and `to_cnstr_when_structure`
in the official kernel): a recursor's major premise that does not whnf
to a constructor application may still be *replaced* by one.  For a
K-flagged inductive proposition the parameters-only application of the
single constructor is fabricated from the major's type and certified by
proof irrelevance (in the model both are the proof point); for an
eta-capable structure the constructor of the major's projections is
fabricated and certified by the structure-eta certificate (in the model
both are the tuple of the major's components); for the pinned `And` —
a proposition, which official never η-rescues — the constructor of the
major's projections is fabricated and certified by proof irrelevance
(the `And` branch below).  An uncertified major stays put — sound, the
reduction simply stays stuck. -/
def majorToCtor (r : (CoreFns md) m) (env : Env md) (depth : Nat)
    (_recName : Key md) (rules : List (RecRule md)) (major : Expr md) : m (Expr md) := do
  -- cheap syntactic gates before any inference: a rescue needs a
  -- single-rule recursor whose rule carries the matching install-time
  -- rescue bit (`RecRule.k`/`RecRule.eta`)
  if isCtorApp env major then pure major else
  match rules with
  | [rl] =>
    match env.find? rl.ctor with
    | some (.ctorInfo cvj cnP _cnF) =>
      match (cvj.type.piResult).getAppFn with
      | .const T _ =>
        match env.find? T with
        | some (.indInfo cvT caps) =>
          if rl.k = true then
            -- io grade (lean4lean toCtorWhenK inferType)
            let tmaj ← r.whnf depth (← r.inferIO depth major)
            match tmaj.getAppFn with
            | .const T' ust =>
              if T' = T ∧ cvj.levelParams.length = ust.length then
                -- no constructor-telescope arity pin: the fabrication
                -- is typed by `iotaCerts` below, and the P row
                -- (`majorToCtorFueled_step`) consumes no such fact
                if cnP ≤ tmaj.getAppArgs.length then
                  let fab := Expr.mkAppN (.const rl.ctor ust)
                    (tmaj.getAppArgs.take cnP)
                  -- scope guard (cf. `annotateProjElim`): scoping of
                  -- the fabricated major is checked syntactically,
                  -- keeping its verification local
                  if fab.wscopedB depth && fab.looseBVarsBounded 0 &&
                      fab.fvarLeaves.all
                        (fun l => major.fvarLeaves.contains l) then
                    -- Synthetic-spine certification: a
                    -- fabricated constructor spine has no annotated
                    -- application chain for the gated fire-path
                    -- certificates to recover memberships from, so
                    -- the *ungated* telescope certificate runs here,
                    -- relocated from the fire path.
                    if ← iotaCerts r env depth false
                        (cvj.type.instantiateLevelParams
                          cvj.levelParams ust)
                        (tmaj.getAppArgs.take cnP) then
                      -- The official `to_cnstr_when_K` type check on
                      -- the fabrication: the constructor
                      -- application's type must be defeq to the
                      -- major's (for `Eq` this is the endpoint
                      -- condition — `Eq.refl a : Eq a a` against the
                      -- major's `Eq a b` forces `a ≡ b`).  A
                      -- reference-kernel check, kept independently of
                      -- the per-fire iota certificates (during the
                      -- earlier gated era it was load-bearing
                      -- on its own — arena bad/098_ruleKbad fires at
                      -- `Eq.rec.{3,3}`).  `proofIrrel` stays as the
                      -- soundness certificate (in the model both
                      -- sides are the proof point).
                      if ← r.defeq depth tmaj (← r.inferIO depth fab) then
                        if ← proofIrrel r env depth fab major then
                          pure fab
                        else pure major
                      else pure major
                    else pure major
                  else pure major
                else pure major
              else pure major
            | _ => pure major
          else if rl.eta = true then
            let tmaj ← r.whnf depth (← r.inferIO depth major)
            match tmaj.getAppFn with
            | .const T' ust =>
              -- The rescue needs the major's sort, at the major type's
              -- levels, to be never zero (`capsNeverZero`).  Lean's
              -- `to_cnstr_when_structure` skips only a sort that
              -- normalizes to zero, so at a parametric `Sort u` Lean
              -- rescues and this branch leaves the major stuck: the
              -- reduction does not fire, and the host declines where
              -- Lean accepts.  The test is the *instantiated* one: a
              -- static `piResultIsProp cvT.type = false` passes a
              -- parametric `Sort u` that a `Prop` instantiation
              -- collapses, and Lean rescues no proposition.
              if T' = T ∧ tmaj.getAppArgs.length = caps.etaParams ∧
                  ust.length = cvT.levelParams.length ∧
                  capsNeverZero cvT.levelParams ust caps = true then
                -- no constructor-telescope arity pin, as in the K
                -- branch, and no level-count pin: the η bit is set
                -- only at a constructor stored with the former's own
                -- level parameters (`RecCtorsStored`), which the
                -- fabrication's levels are those of
                let fab := Expr.mkAppN (.const rl.ctor ust)
                    (etaFabArgsE env T ust tmaj.getAppArgs major
                      caps.etaFields)
                -- scope guard, as in the K branch
                if fab.wscopedB depth && fab.looseBVarsBounded 0 &&
                    fab.fvarLeaves.all
                      (fun l => major.fvarLeaves.contains l) then
                  -- synthetic-spine certification, as in the K
                  -- branch
                  if ← iotaCerts r env depth false
                      (cvj.type.instantiateLevelParams
                        cvj.levelParams ust)
                      (etaFabArgsE env T ust tmaj.getAppArgs major
                        caps.etaFields) then
                    if ← structEtaCertWith mode r env depth fab major
                        tmaj then
                      pure fab
                    -- 0-field rescue for the pinned basis `PUnit`
                    -- (the generic certificate excludes reserved
                    -- names): the fabrication is the bare
                    -- constructor, certified by proof
                    -- irrelevance's unit-likeness branch; the
                    -- instantiated non-Prop test is already in the
                    -- branch guard above
                    else if caps.etaFields = 0 then
                      if ← proofIrrel r env depth fab major then
                        pure fab
                      else pure major
                    else pure major
                  else pure major
                else pure major
              else pure major
            | _ => pure major
          else if T = andName then
            -- THE `And`-ONLY η RESCUE (user ruling: `And` and nothing
            -- else — "this is a hack and we want its blast radius
            -- limited").  `And.rec F h` at a stuck PROOF `h` (a theorem
            -- is opaque to reduction) fires through the fabrication
            -- `And.intro a b (.proj And 0 h) (.proj And 1 h)`,
            -- certified the K branch's way: the synthetic spine against
            -- the constructor's telescope (which types the two `.proj`
            -- nodes through `And`'s projection table), the
            -- fabrication's type against the major's, and proof
            -- irrelevance — sound because in the model every proof is
            -- the point.  Official does not η-rescue a proposition
            -- (`to_cnstr_when_structure` skips a sort that normalizes
            -- to zero),
            -- so this is an accept-superset there, reported per the
            -- `proofIrrel` ruling; it WORKS AROUND the absence of
            -- https://github.com/leanprover/lean4/pull/14925 (upstream
            -- builds `casesOn`/`recOn` of such a proposition from
            -- projections, so no `And.rec` on a proof is emitted), on
            -- top of opaque theorems, which ANTICIPATE
            -- https://github.com/leanprover/lean4/pull/14896.
            let tmaj ← r.whnf depth (← r.inferIO depth major)
            match tmaj.getAppFn with
            | .const T' ust =>
              if T' = T ∧ tmaj.getAppArgs.length = cnP ∧
                  cvj.levelParams.length = ust.length ∧
                  andRescueSlots env rl.ctor cnP ust = true then
                let fab := Expr.mkAppN (.const rl.ctor ust)
                  (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major])
                -- scope guard, as in the K branch
                if fab.wscopedB depth && fab.looseBVarsBounded 0 &&
                    fab.fvarLeaves.all
                      (fun l => major.fvarLeaves.contains l) then
                  -- synthetic-spine certification, as in the K branch
                  if ← iotaCerts r env depth false
                      (cvj.type.instantiateLevelParams
                        cvj.levelParams ust)
                      (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major]) then
                    -- the fabrication's type against the major's, then
                    -- proof irrelevance as the soundness certificate
                    if ← r.defeq depth tmaj (← r.inferIO depth fab) then
                      if ← proofIrrel r env depth fab major then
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

with_core_view
/-- Convert a literal major premise to constructor form: a `Nat`
literal one layer (`litToCtorIfNat`); a `String` literal to its
*reduced* constructor form — the reference kernels re-reduce after
`strLitToConstructor` (lean4lean `Inductive/Reduce.lean`, nanoda
`str_lit_to_ctor_reducing`) since `String.ofList` is a definition, not
a constructor.  An unsupported literal passes through (stuck; sound,
and unreachable for annotated input). -/
def litMajorToCtor (r : (CoreFns md) m) (env : Env md) (depth : Nat) :
    (Expr md) → m (Expr md)
  | .lit (.strVal s) =>
    if strLitSupported env then r.whnf depth (strLitToConstructor s)
    else pure (.lit (.strVal s))
  | e => pure (litToCtorIfNat env e)

with_core_view
/-- Convert a string-literal projection scrutinee to its *reduced*
constructor form — the references' proj expansion site (official
`reduce_proj_core`, `type_checker.cpp:383-384`; lean4lean
`TypeChecker.lean` proj clause; nanoda `tc.rs` `reduce_proj`): the
expansion's head `String.ofList` is a definition, so the whnf grinds it
to the real `String.ofByteArray` constructor form.  Only `String`
literals — no reference touches other scrutinees here.  An unsupported
literal passes through (stuck; sound, and unreachable for annotated
input). -/
def projLitToCtor (r : (CoreFns md) m) (env : Env md) (depth : Nat) :
    (Expr md) → m (Expr md)
  | .lit (.strVal s) =>
    if strLitSupported env then r.whnf depth (strLitToConstructor s)
    else pure (.lit (.strVal s))
  | e => pure e

with_core_view
/-- The major premise's preparation before a rule fires, in the
official kernel's order (`inductive_reduce_rec`,
`src/kernel/inductive.cpp`; lean4lean `Inductive/Reduce.lean:66-72`):

* at a K-flagged recursor the K rescue (`to_ctor_when_K`) runs on the
  **raw** major — it reads only the major's *type* and fabricates the
  constructor from it — and only then is the major head-normalized
  (and its literal converted; a no-op on a proof, kept for the
  site-by-site mirror);
* elsewhere the major is head-normalized first, its literal
  converted, and the structure-eta rescue (`to_ctor_when_structure`)
  tried on the reduct.

The two rescues live in one function (`majorToCtor`); the K branch is
reachable exactly at `recRuleK`, the eta branch never is there (an
inductive proposition fails its provably-nonzero guard), so the split
below dispatches each to its official site and neither is attempted
twice.

Why the order matters (2026-09-06, the Mathlib `decide`-over-`Rat`
frontier): with the whnf *first*, an `Eq.rec` whose major is a
theorem application — `Eq.ndrec … (Int.decEq._proof_1 a b h)` with
`h := Nat.eq_of_beq_eq_true …`, the shape `instDecidableEqRat`'s
`h ▸` produces — delta-unfolds the proofs and iota-grinds
`Nat.eq_of_beq_eq_true`'s `Nat.brecOn` tower unarily down the
`604800` literal: one knot level per `succ`, fuel exhaustion.  The
official order fabricates `Eq.refl` from the type (`a ≡ b` by the
`Nat` literal fast paths) and never opens either proof. -/
def prepareMajor (r : (CoreFns md) m) (env : Env md) (depth : Nat)
    (recName : Key md) (rules : List (RecRule md)) (major : Expr md) : m (Expr md) := do
  if recRuleK rules then
    let majorK ← majorToCtor mode r env depth recName rules major
    let major₀ ← r.whnf depth majorK
    litMajorToCtor r env depth major₀
  else
    let major₀ ← r.whnf depth major
    let major₁ ← litMajorToCtor r env depth major₀
    majorToCtor mode r env depth recName rules major₁

with_core_view
/-- One iota step: the expression is a stored recursor applied to
exactly its telescope (params, motives, minors, indices, major), the
major premise whnfs to a fully applied constructor with a matching
rule (a literal major converts to constructor form — see
`litMajorToCtor` —, a
stuck major may be rescued — see `majorToCtor`), and the spine is
certified against the recursor's own (pinned, annotated) type with
`iotaCerts` (per-slot infer+defeq; the de-gating retired the
possibly-Prop annotation gate — unsound-to-model
under the domain-relative collapse, DESIGN.md).  The
result is the rule's rhs applied to the non-index prefix and the
constructor's fields; over-application is handled by the outer app
recursion. -/
def iotaRec (r : (CoreFns md) m) (env : Env md) (depth : Nat) (e : Expr md) :
    m (Option (Expr md)) := do
  match e.getAppFn with
  | .const c us =>
    match env.find? c with
    | some (.recInfo cv mI rP rules) =>
      let args := e.getAppArgs
      -- checker change #9: the recursor's level arity, guarded as
      -- `unfoldDefinition` guards it (`Core.lean:174`).  The official
      -- kernel tests this immediately before instantiating the rule's
      -- RHS (`src/kernel/inductive.h:105`, present since v4.0.0);
      -- lean4lean does the same (`Inductive/Reduce.lean:98`) and
      -- nanoda's `subst_expr_levels` asserts it.  Without it
      -- `rl.rhs.instantiateLevelParams cv.levelParams us` can leak a
      -- level parameter the subject never had -- refuted concretely
      -- at `Interp/IotaArity.lean`.  Ungated: the reference has it
      -- unconditionally, so a mode gate would break parity.
      if args.length = mI + 1 ∧ us.length = cv.levelParams.length then
        -- the major's preparation (K rescue / whnf / literal / eta) in
        -- the official order — `prepareMajor`'s docstring
        let major ← prepareMajor mode r env depth c rules
          (args.getD mI (.bvar 0))
        match major.getAppFn with
        | .const cj usj =>
          match env.find? cj with
          | some (.ctorInfo cvj _ _) =>
            match rules.find? (fun r' => r'.ctor == cj) with
            | some rl =>
              let margs := major.getAppArgs
              -- the constructor's counts are read off the stored rule
              -- (install-computed); the defensive spine-length check
              -- stays
              if margs.length = rl.ctorParams + rl.nfields then
               -- A matched *inert* rule is a positive detection of an
               -- unsupported feature: the redex demands firing an
               -- uncertified nested-auxiliary rule (e.g.
               -- `Syntax.rec_1` on an `Array.mk` major with the
               -- nested certification absent).  Staying silently
               -- stuck would surface as a spurious *reject*
               -- downstream (defeq failure in the app rule), so
               -- decline here instead.
               if rl.fire = .inert then
                 throw (.notImplemented
                   "iota reduction over a nested auxiliary recursor rule")
               else
                -- the constructor's levels and parameters must agree
                -- with the rule's comparands (canonical: the
                -- recursor's own instantiation and leading arguments;
                -- nested: the stored major-domain instantiations) —
                -- the firing mode was computed once at install
                -- (`Expr.recRulePlain` / the nested certification),
                -- never re-derived per fire
                if ← liftFueled "level comparison" (Level.isEquivList usj
                    (recFireComparands rl cv.levelParams us
                      cvj.levelParams args rP).1) then
                 -- the parameter comparison, run unless the rule is a
                 -- `.plain` one the installing route marked
                 -- `paramsBlind` (`RecRule.compareParams`)
                 if ← (if rl.compareParams then
                    defEqList r env depth (margs.take rl.ctorParams)
                      (recFireComparands rl cv.levelParams us
                        cvj.levelParams args rP).2
                    else pure true) then
                  -- the two telescope runs, *licensed* (`iotaCerts`'
                  -- docstring): the redex is a subterm of the subject.
                  -- The mode read is the β gate's accessor — the one
                  -- place a certificate-skip may read the validated
                  -- datum (`CheckMode.betaGate`'s docstring)
                  if ← iotaCerts r env depth mode.betaGate
                     (cv.type.instantiateLevelParams cv.levelParams us)
                     (args.take mI ++ [major]) then
                   if ← iotaCerts r env depth mode.betaGate
                      (cvj.type.instantiateLevelParams cvj.levelParams usj)
                      margs then
                    -- the recursor's index arguments must match the
                    -- constructor's canonical index tuple, where the
                    -- recursor has indices (`iotaIndexOk`)
                    if ← iotaIndexOk r env depth mI rP rl.ctorParams
                        (cvj.type.instantiateLevelParams cvj.levelParams usj)
                        margs ((args.take mI).drop rP) then
                      pure (some (Expr.mkAppN
                        (rl.rhs.instantiateLevelParams cv.levelParams us)
                        (args.take rP ++ margs.drop rl.ctorParams)))
                    else pure none
                   else pure none
                  else pure none
                 else pure none
                else pure none
              else pure none
            | none => pure none
          | _ => pure none
        | _ => pure none
      else pure none
    | _ => pure none
  | _ => pure none

with_core_view
/-- **The structural projection's certificate** (the
squash-regime licence): the redex `proj_i (C p⃗ x⃗)` fires only after
its constructor spine is certified against `C`'s stored type at the
redex's own levels — `iotaCerts`, each argument's inferred type defeq
to its binder domain, the domains instantiated along the spine.  This
is what makes the rule sound-to-model at a squash instantiation: there
the constructor application is the point and so is every field
(every field of a non-`Prop`-declared family is a proposition where
the family is one, by the O5 bound; at a `Prop`-declared family the
fire guard says so of the projected field), and the certified fit is
what pins the selected argument to its domain — a grading alone pins
nothing at bit `0`.  In the graph regime the fit is redundant with
the application's grading, which the tower law consumes there.

The spine is a subterm of the subject, so the certificate is *licensed*
like the ι slot's (`iotaCerts`' docstring): at the verified mode a
`.never` binder's certificate is skipped (every field binder of an
ordinary `structure`). -/
def projCert (r : (CoreFns md) m) (env : Env md) (depth : Nat) (lic : Bool)
    (c : Key md) (us : List Level) (args : List (Expr md)) : m Bool := do
  match env.find? c with
  | some (.ctorInfo cvC _ _) =>
    iotaCerts r env depth lic
      (cvC.type.instantiateLevelParams cvC.levelParams us) args
  | _ => pure false

with_core_view
/-- **The fire certificate as the mode runs it** (parity mirrors
official, 2026-09-06).  The P core (`verified = true`) certifies the
constructor spine (`projCert`, licensed by the mode's β gate) — the
model's licence for the fire at a squash instantiation.  The parity
core is the official kernel's: `reduce_proj` reduces every
constructor redex with no certificate (`type_checker.cpp`), so at
`verified = false` no certificate runs and the rule fires
unconditionally.  The trusted lane stays an accept-superset of the P
lane, which is all the agreement floor
(`Verify/Cached/AgreeFloor.lean`) asks of it. -/
def projCertAt (r : (CoreFns md) m) (env : Env md) (depth : Nat) (verified lic : Bool)
    (c : Key md) (us : List Level) (args : List (Expr md)) : m Bool :=
  if verified then projCert r env depth lic c us args else pure true

with_core_view
/-- **The projection rule on a reduced scrutinee** (the official
kernel's `reduce_proj_core`): `proj_i (ctor p⃗ x⃗) ↦ x_i`, driven by the
projection table (never by basis names) — the table entry for
(structName, i) supplies the constructor, the counts and the
possibly-Prop level guard.  A string-literal scrutinee first expands to
its reduced constructor form (`projLitToCtor`, official: `whnf
(string_lit_to_constructor c)`).  At the verified mode the fire is
certified (`projCertAt`: the constructor spine against the
constructor's stored type; official certifies nothing).
`none` when the rule does not fire.  Callers: `whnfCoreBody`'s `.proj`
clause and `lazyDeltaProjReduction`. -/
def reduceProjCore (r : (CoreFns md) m) (env : Env md) (depth : Nat) (sn : Key md)
    (i : Nat) (c : Expr md) : m (Option (Expr md)) := do
  let c ← projLitToCtor r env depth c
  match env.findProj? sn i with
  | some entry =>
    match c.getAppFn with
    | .const k us =>
      let args := c.getAppArgs
      if k = entry.ctor ∧ i < entry.numFields ∧
          args.length = entry.numParams + entry.numFields ∧
          us.length = entry.levelParams.length ∧
          entry.fireOk us = true then
        -- The former nonzero-sort gate is unsound-to-model under the
        -- domain-relative collapse, so the certificate runs
        -- unconditionally at the verified mode; the trusted mode runs
        -- none (`projCertAt`: official's `reduce_proj` certifies
        -- nothing).
        if ← projCertAt r env depth mode.verifiedChecks mode.betaGate k us args then
          pure (some (args.getD (entry.numParams + i) (.bvar 0)))
        else pure none
      else pure none
    | _ => pure none
  | none => pure none

with_core_view
/-- The head-normalization body: beta (with the per-redex argument
certificate, unconditional since the task-#100 de-gating), iota (with
the stuck-major machinery) and the native basis pair projection — but
**no delta**; unfolding happens in the `whnf` loop.  Values (sorts,
binders, constants, literals) return themselves.

`cheap` is the official kernel's `cheap_proj` (`whnf_core(e,
cheap_rec = false, cheap_proj)`): a projection's scrutinee is reduced
with `whnfCore` itself instead of `whnf`, and the flag propagates to
every recursive head normalization.  `whnf` runs the full mode;
definitional equality runs the cheap mode on its entry and after every
lazy-delta unfolding, so that `a.i =?= b.i` compares `a =?= b` before
reducing either scrutinee. -/
def whnfCoreBody (r : (CoreFns md) m) (env : Env md) : Bool → Nat → Expr md → m (Expr md) :=
  fun cheap depth e =>
    match e with
    | .sort u => pure (.sort u)
    | .fvar idx ty => pure (.fvar idx ty)
    | .forallE ty body bi => pure (.forallE ty body bi)
    | .lam ty body mb => pure (.lam ty body mb)
    | .const n us => pure (.const n us)
    | .lit l => pure (.lit l)
    | .app f a => do
      match ← r.whnfCore cheap depth f with
      | .lam ty body mb => do
        -- Certify the argument against the domain before reducing
        -- (the soundness proof needs `⟦a⟧ ∈ ⟦ty⟧` at every level
        -- assignment).  An uncertified redex stays stuck — sound, and
        -- unreachable for well-typed input.  De-gating: the
        -- former possibly-Prop annotation gate (skip the certificate
        -- at a provably nonzero codomain sort) is unsound-to-model
        -- under the domain-relative collapse (DESIGN.md), so the
        -- certificate now runs unconditionally — except at the task
        -- #161 β gate, which reads a *validated* annotation instead
        -- (`betaGateFires`, and only at `mode.betaGate`).
        if betaGateFires mode mb.pw then
          r.whnfCore cheap depth (body.instantiate1 a)
        else do
          -- the certificate's inference runs at the io
          -- grade — the argument sits inside a subject whose WellDenotedV
          -- the P claims carry (the user's criterion: WellDenoted is
          -- around), and official's whnf never infers here at all
          let ta ← r.inferIO depth a
          if ← r.defeq depth ta ty then
            r.whnfCore cheap depth (body.instantiate1 a)
          else pure (.app (.lam ty body mb) a)
      | f' => do
        match ← iotaRec mode r env depth (.app f' a) with
        | some e'' => r.whnfCore cheap depth e''
        | none => pure (.app f' a)
    | .proj sn i pe => do
      -- official `reduce_proj`: the scrutinee by `whnf`, or by the
      -- cheap `whnf_core` in the cheap mode; then `reduce_proj_core`.
      -- When it does not fire, the INPUT is returned — its scrutinee as
      -- it was, not the WHNF computed here (official `whnf_core`:
      -- `reduce_proj` fails, `r = e`).  The WHNF has lost the
      -- scrutinee's head constant, and with it the defeq check's
      -- arguments-first comparison of `a.i =?= b.i` (avoiding
      -- exponential blowup on stuck projections).
      let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
      match ← reduceProjCore mode r env depth sn i c with
      | some m' => r.whnfCore cheap depth m'
      | none => pure (.proj sn i pe)
    | .letE _ _ _ _ =>
      -- **Unreachable by construction**.  The former ζ step
      -- (official kernel `whnf_core`, `case expr_kind::Let`; nanoda
      -- `whnf_no_unfolding_aux` `Let`; lean4lean `whnfCore'` `.letE`)
      -- is gone: every expression reduction sees is annotate output or
      -- stored rule data, and both are let-free, because
      -- `annotateBody`'s own `.letE` clause runs the official
      -- `infer_let` triple and returns the ζ *reduct*.
      -- A `letE` here is an invariant violation, not an unsupported
      -- feature, so it is `.internal` (exit 3), never a decline and
      -- never a silent accept.
      throw (.internal "whnfCore: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "whnf beyond the supported fragment")

/-- Step budget of the `whnfCore` head-normalization loop.
Beta, iota and projection steps are *iteration*: the interned
`whnfCoreLoopI` runs them on this budget instead of charging each step
to the shared recursion-depth budget (and to the native stack).  The
`Expr`-level specification below stays chained — the refinement bridge
reproduces a loop run by the chained recursion *at some knot fuel*
(`IxCK/Kernel/Verify/BetaSpine.lean`), so the specification and everything
above it are unchanged.

The three loop budgets (this one, `whnfLoopFuel`, `defeqLoopFuel`) are
finite where Lean's kernel loops are not (upstream con-leche sets them to
`2^62`). Exhaustion is an `.internal` error, never a verdict, so a budget
decides only how long an input that does not finish runs before it is
declined. A computation this checker cannot accelerate (literal arithmetic
on operations the role table does not bind runs in unary, a term with no
weak-head normal form) is then declined in seconds rather than run without
end. The cost is completeness on long chains: a chain of more than 100,000
lazy-delta steps is declined where Lean accepts it. The loops take no native
stack; the knot's recursion depth (`checkFuel`) is a separate bound. -/
@[irreducible] def whnfCoreLoopFuel : Nat := 1000000

/-- Step budget of the `whnf` reduction loop.  Literal-acceleration and delta steps
are *iteration*, not recursion: the official kernel's loop is a
`while (true)` and lean4lean's is a fixed-fuel local loop.  Formerly,
routing them through the knot instead charged every unfolding step to
the shared *recursion depth* budget (and to the native stack), so a
long-but-perfectly-ordinary unfolding chain exhausted `checkFuel`.
Finite, as `whnfCoreLoopFuel` explains. -/
@[irreducible] def whnfLoopFuel : Nat := 100000

with_core_view
/-- One iteration of the reduction loop (the official kernel's `whnf`
body, lean4lean's `whnf'` loop body): head-normalize, try literal
acceleration, unfold one definition — and hand the reduct to the
loop's continuation `k`.  As everywhere in this module, the body never
calls itself: the continuation is abstracted exactly like the record
`r`, so every lemma about the body is proven once, with a hypothesis
about `k`, and the loop lemma is one induction on the budget. -/
def whnfStep (r : (CoreFns md) m) (env : Env md) (depth : Nat)
    (k : Expr md → m (Expr md)) (e : Expr md) : m (Expr md) := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNat r env depth e₁ with
  | some e₂ => k e₂
  | none =>
    match unfoldDefinition env e₁ with
    | some e₂ => k e₂
    | none => pure e₁

with_core_view
/-- The reduction loop: iterate `whnfStep` on its own step budget, so
the whole chain costs one knot level however many steps it takes. -/
def whnfLoop (r : (CoreFns md) m) (env : Env md) (depth : Nat) :
    Nat → Expr md → m (Expr md)
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => whnfStep r env depth (whnfLoop r env depth n) e

with_core_view
/-- The reduction loop's body: run `whnfLoop` at its own step budget. -/
def whnfBody (r : (CoreFns md) m) (env : Env md) : Nat → Expr md → m (Expr md) :=
  fun depth e => whnfLoop r env depth whnfLoopFuel e

with_core_view
/-- Ensure `e` (the type of some expression) is a sort, returning its
level. -/
def ensureSort (r : (CoreFns md) m) (_env : Env md) (depth : Nat) (e : Expr md) :
    m Level := do
  match ← r.whnf depth e with
  | .sort u => pure u
  | _ => throw (.invalid "expected a sort")

with_core_view
/-- The inference body — **infer-only**: the application rule's
argument check ran once, in the annotation pass, and is trusted here
(so speculative inference inside reduction cannot reject). -/
def inferBody (r : (CoreFns md) m) (env : Env md) : Nat → Expr md → m (Expr md) :=
  fun depth e => do
    match e with
    | .sort u => pure (.sort (.succ u))
    | .fvar idx ty =>
      -- Scope check at the leaf of a traversal that happens anyway
      -- (O(1); never a fresh walk): a free variable must refer to an
      -- enclosing opened binder.  On raw (closed) input at depth 0 this
      -- rejects any `fvar` outright; internally the checker only opens
      -- variables below the ambient depth, so for disciplined calls the
      -- check always passes (and inference success implies
      -- well-scopedness, the base case of the cache discipline).
      if idx < depth then pure ty
      else throw (.invalid "free variable out of scope")
    | .const n us => do
      match env.find? n with
      | none => throw (unknownConstError n)
      | some ci =>
        -- a projection table is not a term: `.proj`
        -- nodes read it, no constant names it
        unless !ci.isTowerEntry do
          throw (.invalid msg!"projection table entry used as a constant {n}")
        let cv := ci.toConstantVal
        unless us.length = cv.levelParams.length do
          throw (.invalid msg!"incorrect number of universe levels for {n}")
        pure (cv.type.instantiateLevelParams cv.levelParams us)
    | .lit (.natVal _) => do
      if natLitSupported env then pure (.const natName [])
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) => do
      -- a string literal types as `String` (the reference kernels'
      -- `Literal.typeName`); without the pinned support declarations
      -- this is a positively detected unsupported feature: decline
      if strLitSupported env then pure (.const stringName [])
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .forallE ty body mb => do
      -- The ∀-formation rule, official-kernel style:
      -- the codomain sort is *inferred* from the opened body.  Task
      -- #161: at the verified modes the node's prop-ness annotation is
      -- VALIDATED against the inferred codomain sort — the datum is
      -- canonical, so `==` decides zero-ness agreement, and a mismatch is a decline
      -- (a positively detected annotation the checker cannot certify),
      -- never a reject.  The annotation is never read by reduction.
      match ← r.whnf depth (← r.infer depth ty) with
      | .sort u => do
        let v ← ensureSort r env (depth + 1)
          (← r.infer (depth + 1) (body.instantiate1 (.fvar depth ty)))
        if mode.verifiedChecks then
          unless Level.zeronessOf v == mb.pw do
            throw (.notImplemented "sort-annotation mismatch (forall-cod)")
        pure (.sort (.imax u v))
      | _ => throw (.invalid "expected a sort")
    | .lam ty body mb => do
      -- The domain must be a type (and the model needs its
      -- interpretation defined), exactly as in the ∀ rule.
      match ← r.whnf depth (← r.infer depth ty) with
      | .sort _ => do
        let bt ← r.infer (depth + 1)
          (body.instantiate1 (.fvar depth ty))
        -- The *codomain* sort, at the verified modes only (restoring
        -- the I6/I7 symmetry an earlier ∀-rule change broke): the
        -- ∀ clause's own `ensureSort` move, on the body's inferred
        -- type.  It is what the set lane's annotation pass needs —
        -- `HasSort (A :: Δ) B v` — and what no metatheorem supplies:
        -- validity for `Infer` ("every inferred type has a sort") is
        -- refuted at the application clause, and nothing else in the
        -- checker computes a λ's codomain sort, so the fact has to be
        -- computed here.  The reference kernel's `infer_lambda`
        -- does not run it, so `.trusted` — the trusted lane —
        -- does not either.
        --
        -- It fires once per λ **chain**, at the innermost binder (the
        -- `!body.isLam` guard).  At an outer binder the codomain is
        -- the inner λ's own `∀`-type, whose sort is `imax` of the
        -- inner domain's (checked at that binder) and the chain's
        -- (checked here) — so no fact is lost, and this is the
        -- granularity the interned telescope loop can
        -- reproduce: it opens a whole λ-chain in bulk and never
        -- materializes the intermediate opened types.
        if mode.verifiedChecks then
          match body.lamPw with
          | some pwI =>
            -- The chain rule: an outer λ's codomain is the
            -- inner λ's own ∀-type, whose sort's zero-ness is the
            -- inner codomain's — datum equality with the neighbour,
            -- no inference (this dissolves the #152 chain guard's
            -- information loss: the per-node fact is now checked at
            -- every node, at O(1) each).
            unless mb.pw == pwI do
              throw (.notImplemented
                "sort-annotation mismatch (lam-cod-chain)")
          | none =>
            -- The innermost binder: the task-#152 codomain-sort
            -- computation, now also validating the node's annotation.
            -- the type-of-a-type leaf at the io grade
            -- (the recursive call just established the body type)
            let btt ← r.inferIO (depth + 1) bt
            let vb ← ensureSort r env (depth + 1) btt
            unless Level.zeronessOf vb == mb.pw do
              throw (.notImplemented
                "sort-annotation mismatch (lam-cod-leaf)")
        pure (.forallE ty (bt.abstract1 depth) mb)
      | _ => throw (.invalid "expected a sort")
    | .app f a => do
      let tf ← r.infer depth f
      match ← r.whnf depth tf with
      | .forallE ty body _mt => do
        -- Per-argument re-check (de-gating: the former
        -- possibly-Prop annotation gate is unsound-to-model
        -- under the domain-relative collapse, so the certificate runs
        -- unconditionally; the soundness proof needs `⟦a⟧ ∈ ⟦ty⟧`).
        let ta ← r.infer depth a
        unless ← r.defeq depth ta ty do
          throw (.invalid "application type mismatch")
        pure (body.instantiate1 a)
      | _ => throw (.invalid "function expected")
    | .proj sn i pe => do
      -- A `.proj` node is typed by its projection-table entry: the
      -- stored body, level-instantiated at the subject type's levels
      -- and instantiated at its arguments and the subject.  Only stored
      -- table entries type bare nodes (every stored table is a real
      -- one; the modeled route installs none).
      let te ← r.whnf depth (← r.infer depth pe)
      match te.getAppFn with
      | .const T us =>
        match env.findProj? T i with
        | some entry =>
          -- the node's struct name must be the
          -- subject type's head (official `infer_proj`'s
          -- `const_name(I) == proj_sname(e)`); the readings key the
          -- table on the node's name, the checker on the head's
          if T = sn ∧ te.getAppArgs.length = entry.numParams ∧
              us.length = entry.levelParams.length then do
            -- the official `infer_proj` restriction:
            -- at a `Prop`-declared structure the field —
            -- and every earlier field a later field uses — must be
            -- a proposition at this instantiation; the entry's
            -- guard level joins exactly those sorts
            if Level.isEquiv entry.structSort .zero == some true then
              unless Level.isEquiv
                  (Level.subst entry.levelParams us entry.fieldSort) .zero
                  == some true do
                throw (.invalid
                  "projection from a propositional structure must be a proposition")
            -- instantiate the stored body at the subject type's
            -- arguments and the subject in one `instantiateList`
            pure (entry.typeAt us te.getAppArgs pe)
          else throw (.notImplemented "projection without a native entry")
        | none => throw (.notImplemented "projection without a native entry")
      | _ => throw (.notImplemented "projection without a native entry")
    | .letE _ _ _ _ =>
      -- **Unreachable by construction**.  The official
      -- kernel's `infer_let` triple (`!infer_only`) is not lost: it is
      -- `annotateBody`'s `.letE` clause, which is the one pass that
      -- meets a `let` from the stream and returns the ζ reduct.
      -- Inference therefore only ever sees annotate
      -- output, which is let-free; see the `whnfCore` arm.
      throw (.internal "inferType: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "inferType beyond the supported fragment")

with_core_view
/-- **The io inference body**: `inferBody`
with one clause changed — the application rule's per-argument
certificate is skipped when the ∀'s validated annotation licenses it
(`IxCK/Kernel/CoreIO.lean`'s module docstring holds the design
record).  The gate wraps the *test* only; the computed type
(`body.instantiate1 a`) and the "function expected" rejection are
`inferBody`'s, verbatim, so the lane is annotation-blind in its
results (law 1 (iii)).  Recursion is through `r.infer`: the io knot
ties this body to an io-grade record (`CoreFns.ioView` at the knot's
io slot, or `coreKnotIO`'s leaf lane), which is how the grade
propagates — official's `infer_type_core(e, infer_only)` passing
`infer_only` to every recursive call.

Moved here from `IxCK/Kernel/CoreIO.lean` so the knot
can tie the io slot; the definition is byte-identical to the io-license
batch's. -/
def inferBodyIO (r : (CoreFns md) m) (env : Env md) : Nat → Expr md → m (Expr md) :=
  fun depth e => do
    match e with
    | .sort u => pure (.sort (.succ u))
    | .fvar idx ty =>
      if idx < depth then pure ty
      else throw (.invalid "free variable out of scope")
    | .const n us => do
      match env.find? n with
      | none => throw (unknownConstError n)
      | some ci =>
        -- a projection table is not a term: `.proj`
        -- nodes read it, no constant names it
        unless !ci.isTowerEntry do
          throw (.invalid msg!"projection table entry used as a constant {n}")
        let cv := ci.toConstantVal
        unless us.length = cv.levelParams.length do
          throw (.invalid msg!"incorrect number of universe levels for {n}")
        pure (cv.type.instantiateLevelParams cv.levelParams us)
    | .lit (.natVal _) => do
      if natLitSupported env then pure (.const natName [])
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) => do
      if strLitSupported env then pure (.const stringName [])
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .forallE ty body mb => do
      match ← r.whnf depth (← r.infer depth ty) with
      | .sort u => do
        let v ← ensureSort r env (depth + 1)
          (← r.infer (depth + 1) (body.instantiate1 (.fvar depth ty)))
        if mode.verifiedChecks then
          unless Level.zeronessOf v == mb.pw do
            throw (.notImplemented "sort-annotation mismatch (forall-cod)")
        pure (.sort (.imax u v))
      | _ => throw (.invalid "expected a sort")
    | .lam ty body mb => do
      -- No domain-sort run at the io grade —
      -- official's `infer_lambda` skips it at `infer_only`
      -- (`type_checker.cpp:131`), and the P row (`infer_lam_claimIO`)
      -- never consumed it: the domain's grading comes from the
      -- premise (`WellDenotedV.hoist_lam`).  The codomain validation stays
      -- — it is what makes the λ datum trustworthy.
      let bt ← r.infer (depth + 1)
        (body.instantiate1 (.fvar depth ty))
      if mode.verifiedChecks then
        match body.lamPw with
        | some pwI =>
          unless mb.pw == pwI do
            throw (.notImplemented
              "sort-annotation mismatch (lam-cod-chain)")
        | none =>
          let btt ← r.infer (depth + 1) bt
          let vb ← ensureSort r env (depth + 1) btt
          unless Level.zeronessOf vb == mb.pw do
            throw (.notImplemented
              "sort-annotation mismatch (lam-cod-leaf)")
      pure (.forallE ty (bt.abstract1 depth) mb)
    | .app f a => do
      let tf ← r.infer depth f
      match ← r.whnf depth tf with
      | .forallE ty body mt => do
        -- **THE io SITE.**  At a ∀ whose datum is `never` the
        -- certificate is dead weight: the premise-form io claim
        -- derives `⟦a⟧ ∈ ⟦ty⟧` from the subject's own `WellDenoted` app
        -- slot (`io_domain_transfer` + `piR_dom_unique`,
        -- side-condition free).  At a possibly-zero datum the
        -- certificate runs unconditionally — the squash regime's
        -- membership is model-class-wide unrecoverable
        -- (`io_membership_fails_at_squash`), and that fence is
        -- absolute.  The read is the DATUM ALONE (the licence ruling
        -- of 2026-09-06): it used to carry a `mode.verifiedChecks`
        -- conjunct, which inverted the trusted mode into running a
        -- certificate the verified mode skips.  Validating the datum
        -- is certification-only work; consuming it is not.  The
        -- licensing theorem never read the mode either.
        unless mt.pw.isNever do
          let ta ← r.infer depth a
          unless ← r.defeq depth ta ty do
            throw (.invalid "application type mismatch")
        pure (body.instantiate1 a)
      | _ => throw (.invalid "function expected")
    | .proj sn i pe => do
      let te ← r.whnf depth (← r.infer depth pe)
      match te.getAppFn with
      | .const T us =>
        match env.findProj? T i with
        | some entry =>
          -- the node's struct name must be the
          -- subject type's head (official `infer_proj`'s
          -- `const_name(I) == proj_sname(e)`); the readings key the
          -- table on the node's name, the checker on the head's
          if T = sn ∧ te.getAppArgs.length = entry.numParams ∧
              us.length = entry.levelParams.length then do
            -- the official `infer_proj` restriction, as in `inferBody`
            if Level.isEquiv entry.structSort .zero == some true then
              unless Level.isEquiv
                  (Level.subst entry.levelParams us entry.fieldSort) .zero
                  == some true do
                throw (.invalid
                  "projection from a propositional structure must be a proposition")
            -- instantiate the stored body at the arguments and the
            -- subject, as in `inferBody`
            pure (entry.typeAt us te.getAppArgs pe)
          else throw (.notImplemented "projection without a native entry")
        | none => throw (.notImplemented "projection without a native entry")
      | _ => throw (.notImplemented "projection without a native entry")
    | .letE _ _ _ _ =>
      -- unreachable by construction, as in `inferBody`
      throw (.internal "inferType: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "inferType beyond the supported fragment")

/-- **The eq-true shortcut**: official
`is_def_eq_core`'s second clause (`type_checker.cpp:1093-1101`) — when
the right side is the constant `Bool.true` and the left side has no
free variables, the left side is fully head-normalised (`whnf`, the
cached loop) and the verdict is `true` iff the reduct is `Bool.true`; on
failure the comparison continues.  Only the reduction is here; the
guard is `defeqBody`'s.
Verdict-neutral against lazy delta (a `whnf` reduct is what the
unfolding loop reaches, one step at a time), one memoised `whnf`
instead of one loop iteration per unfolding. -/
def boolTrueShortcut (r : (CoreFns md) m) (depth : Nat) (a : Expr md) : m Bool := do
  let w ← r.whnf depth a
  pure w.isBoolTrue

with_core_view
/-- Levels-and-spine congruence for two applications of the same
stored constant — the lazy delta *same-head short-circuit* (the
official kernel's `try_eq_const_app`): before unfolding both sides of
`f as ≡ f bs`, try pairwise definitional equality of the levels and
the spine arguments.  A `false` verdict is never final — the caller
falls back to unfolding — so an inconclusive level comparison simply
answers `false` here. -/
def defeqSpine (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool := do
  match a.getAppFn with
  | .const n us =>
    match b.getAppFn with
    | .const n' us' =>
      if n = n' ∧ a.getAppArgs.length = b.getAppArgs.length then
        match Level.isEquivList us us' with
        | some true => defEqList r env depth a.getAppArgs b.getAppArgs
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false

/-- **The easy cases** (the official kernel's `quick_is_def_eq`): the
syntactic fast path, and the pairs whose verdict is decided on the spot
— two sorts (level equivalence), two literals, two `∀`s and two `λ`s
(binder congruence: domains, then bodies opened at the RIGHT domain,
then, at the verified modes, the prop-ness annotations).
`none` is "not an easy case".  `defeqBody` runs it after the cheap
head normalization, and `lazyDeltaStep` after every unfolding.  (The
positive `is_def_eq` cache of official's version is the cached core's
`defeq` memo.)

The annotation comparison runs LAST — only a pair that is otherwise
definitionally equal can reach it, so a firing mismatch is exactly the
cross-provenance coherence corner, declined loudly.  (The official
kernel compares no annotations.) -/
def quickDefEq (r : (CoreFns md) m) (depth : Nat) (a b : Expr md) : m (Option Bool) :=
  if a == b then pure (some true) else
  match a, b with
  | .sort u, .sort v => do
    let ok ← liftFueled "level comparison" (Level.isEquiv u v)
    pure (some ok)
  | .lit l₁, .lit l₂ => pure (some (l₁ == l₂))
  | .forallE ty₁ body₁ m₁, .forallE ty₂ body₂ m₂ => do
    unless ← r.defeq depth ty₁ ty₂ do return some false
    unless ← r.defeq (depth + 1)
        (body₁.instantiate1 (.fvar depth ty₂))
        (body₂.instantiate1 (.fvar depth ty₂)) do return some false
    if mode.verifiedChecks && !(m₁.pw == m₂.pw) then
      throw (.notImplemented "sort-annotation mismatch (defeq-forall)")
    pure (some true)
  | .lam ty₁ body₁ m₁, .lam ty₂ body₂ m₂ => do
    unless ← r.defeq depth ty₁ ty₂ do return some false
    unless ← r.defeq (depth + 1)
        (body₁.instantiate1 (.fvar depth ty₂))
        (body₂.instantiate1 (.fvar depth ty₂)) do return some false
    if mode.verifiedChecks && !(m₁.pw == m₂.pw) then
      throw (.notImplemented "sort-annotation mismatch (defeq-lam)")
    pure (some true)
  | _, _ => pure none

/-- `Nat.zero` or the literal `0` (official `is_nat_zero`). -/
def Expr.isNatZero : Expr md → Bool
  | .lit (.natVal 0) => true
  | .const c [] => c == natZeroName
  | _ => false

/-- Is `e` a literal? -/
def Expr.isLit : Expr md → Bool
  | .lit _ => true
  | _ => false

/-- The predecessor of a successor form (official `is_nat_succ`): a
nonzero literal, or `Nat.succ x`. -/
def Expr.natPred? : Expr md → Option (Expr md)
  | .lit (.natVal (n + 1)) => some (.lit (.natVal n))
  | .app (.const c []) x => if c = natSuccName then some x else none
  | _ => none

/-- **Offsets** (the official kernel's `is_def_eq_offset`, the first
check of each lazy-delta iteration): two zeros are equal, two
successor forms compare their predecessors.  Two literals never reach
it (`quickDefEq` decides them first), and are left out so that the
predecessor comparison only ever pairs a literal with a `Nat.succ`. -/
def defeqOffset (r : (CoreFns md) m) (depth : Nat) (a b : Expr md) : m (Option Bool) :=
  if a.isNatZero && b.isNatZero then pure (some true) else
  if a.isLit && b.isLit then pure none else
  match a.natPred?, b.natPred? with
  | some x, some y => do
    let ok ← r.defeq depth x y
    pure (some ok)
  | _, _ => pure none

/-- Is the head of the application spine a projection? -/
def Expr.headIsProj (e : Expr md) : Bool :=
  match e.getAppFn with
  | .proj _ _ _ => true
  | _ => false

/-- Official `try_unfold_proj_app`: a term whose head is a projection
is put through the FULL `whnfCore` (the scrutinee reduced with
`whnf`); `some` whenever that changed it — also when only the
scrutinee moved and the projection did not fire. -/
def tryUnfoldProjApp (r : (CoreFns md) m) (depth : Nat) (e : Expr md) : m (Option (Expr md)) :=
  if e.headIsProj then do
    let e' ← r.whnfCore false depth e
    if e' == e then pure none else pure (some e')
  else pure none

/-- The outcome of one lazy-delta step (official `reduction_status`):
continue with the reduced pair, or a verdict, or "neither side
unfolds". -/
inductive DeltaStep (md : Mode) where
  | cont (a b : Expr md)
  | eq
  | diff
  | unknown

/-- The end of a lazy-delta step: `quick_is_def_eq` on the new pair. -/
def deltaQuick (r : (CoreFns md) m) (depth : Nat) (a b : Expr md) : m (DeltaStep md) := do
  match ← quickDefEq mode r depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)

with_core_view
/-- **One lazy-delta step** (the official kernel's
`lazy_delta_reduction_step`): read the two heads' unfoldability and
hints, unfold the side with the greater height (both at equal hints,
after the same-head argument shortcut at equal *regular* hints), put
the unfolded side through the cheap `whnfCore`, and finish with
`quickDefEq`.  With one side unfoldable, a projection application on
the other side is reduced instead (`tryUnfoldProjApp`): `expensive =?=
inst.1 a` must not unfold `expensive` lazily to the bottom.

The same-head shortcut's `sameRegular` guard mirrors the reference
kernels and is deliberate: at equal `abbrev` (or `opaque`) hints both
sides unfold eagerly instead (abbrevs are meant to unfold; a spine
attempt on abbrev-headed applications risks reduction bombs).  Do not
generalize it.  The `.unknown` exits under a successful
`unfoldableHead` are unreachable (`unfoldableHead env e` is
`(unfoldDefinition env e).isSome`). -/
def lazyDeltaStep (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m (DeltaStep md) := do
  match unfoldableHead env a, unfoldableHead env b with
  | false, false => pure .unknown
  | true, false =>
    match ← tryUnfoldProjApp r depth b with
    | some b₂ => deltaQuick mode r depth a b₂
    | none =>
      match unfoldDefinition env a with
      | some a₂ => do
        let a₃ ← r.whnfCore true depth a₂
        deltaQuick mode r depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← tryUnfoldProjApp r depth a with
    | some a₂ => deltaQuick mode r depth a₂ b
    | none =>
      match unfoldDefinition env b with
      | some b₂ => do
        let b₃ ← r.whnfCore true depth b₂
        deltaQuick mode r depth a b₃
      | none => pure .unknown
  | true, true =>
    let ha := headHint env a
    let hb := headHint env b
    if ReducibilityHint.lt hb ha then
      match unfoldDefinition env a with
      | some a₂ => do
        let a₃ ← r.whnfCore true depth a₂
        deltaQuick mode r depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match unfoldDefinition env b with
      | some b₂ => do
        let b₃ ← r.whnfCore true depth b₂
        deltaQuick mode r depth a b₃
      | none => pure .unknown
    else if ← (if ReducibilityHint.sameRegular ha hb && sameConstHeads a b then
        defeqSpine r env depth a b else pure false) then pure .eq
    else
      match unfoldDefinition env a, unfoldDefinition env b with
      | some a₂, some b₂ => do
        let a₃ ← r.whnfCore true depth a₂
        let b₃ ← r.whnfCore true depth b₂
        deltaQuick mode r depth a₃ b₃
      | _, _ => pure .unknown

/-- The outcome of the lazy-delta loop: a verdict, or the pair it got
stuck on (official `lazy_delta_reduction` returns `l_undef` and updates
`t_n`, `s_n`). -/
inductive LazyRes (md : Mode) where
  | verdict (v : Bool)
  | unknown (a b : Expr md)

/-- Step budget of the two lazy-delta loops. Finite, as
`whnfCoreLoopFuel` explains; exhaustion is an internal error, never a
verdict. -/
@[irreducible] def defeqLoopFuel : Nat := 100000

with_core_view
/-- **The lazy-delta loop** (the official kernel's
`lazy_delta_reduction`): per iteration the offset check, the literal
acceleration — guarded on both sides being free of free variables, as
in the official kernel and lean4lean (an open `Int32`/`Int64` pair
would otherwise delta-grind the `Nat.brecOn` tower; the whnf-loop
`reduceNat` stays unguarded, as the official whnf loop is) — whose
reduct restarts the comparison (`defeq`, official `is_def_eq_core`),
then one `lazyDeltaStep`.  Each unfolding is one iteration of this
loop on its own step budget (not one unit of the knot's recursion
depth). -/
def lazyDeltaReduction (r : (CoreFns md) m) (env : Env md) (depth : Nat) :
    Nat → Expr md → Expr md → m (LazyRes md)
  | 0, _, _ => throw (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b => do
    match ← defeqOffset r depth a b with
    | some v => pure (.verdict v)
    | none =>
    match ← (if !a.hasFvar && !b.hasFvar then reduceNat r env depth a
        else pure none) with
    | some a₂ => do
      let v ← r.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if !a.hasFvar && !b.hasFvar then reduceNat r env depth b
        else pure none) with
    | some b₂ => do
      let v ← r.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStep mode r env depth a b with
    | .cont a' b' => lazyDeltaReduction r env depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

with_core_view
/-- **`a.i =?= b.i` by its scrutinees** (the official kernel's
`lazy_delta_proj_reduction`): lazy-delta steps on the two scrutinees;
when neither unfolds any more (or the step found them different), the
projection is tried on both (`reduceProjCore`) and only the projected
fields are compared; failing that, the scrutinees themselves. -/
def lazyDeltaProjReduction (r : (CoreFns md) m) (env : Env md) (depth : Nat)
    (sn : Key md) (i : Nat) : Nat → Expr md → Expr md → m Bool
  | 0, _, _ => throw (.internal "fuel exhausted: lazy delta projection loop")
  | n + 1, a, b => do
    match ← lazyDeltaStep mode r env depth a b with
    | .cont a' b' => lazyDeltaProjReduction r env depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match ← reduceProjCore mode r env depth sn i a with
      | some x =>
        match ← reduceProjCore mode r env depth sn i b with
        | some y => r.defeq depth x y
        | none => r.defeq depth a b
      | none => r.defeq depth a b

with_core_view
/-- The proj/proj check of `is_def_eq_core`: two projections at the
same slot go through `lazyDeltaProjReduction` on their scrutinees. -/
def defeqProjPair (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReduction mode r env depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false

with_core_view
/-- **The stuck comparison** (the tail of the official kernel's
`is_def_eq_core`, after lazy delta, the proj/proj check and the full
`whnf_core` restart): the same constant at equivalent levels, the same
free variable, a string literal against `String.ofList`
(`try_string_lit_expansion`), the application spine
(`is_def_eq_app`), η on a one-sided λ; every failing arm ends in
`stuckIrrel` (proof irrelevance, structure η, unit-likeness).  Two
constants or two free variables are inert under `whnfCore`, so checking
them here, after the restart, instead of before it is the same
verdict. -/
def defeqStuck (r : (CoreFns md) m) (env : Env md) (depth : Nat) (a b : Expr md) :
    m Bool :=
  match a, b with
  -- a string literal against a unary `String.ofList` application:
  -- expand the literal to its constructor form and compare — the
  -- reference kernels' `tryStringLitExpansion` (lean4lean
  -- `TypeChecker.lean`, nanoda `try_string_lit_expansion`), which
  -- fires exactly when the other side's function part is the bare
  -- `String.ofList` constant
  | .lit l, .app f x =>
    match l, f with
    | .strVal st, .const cO usO =>
      if cO = stringOfListName ∧ usO = [] ∧ strLitSupported env then
        r.defeq depth (strLitToConstructor st) (.app (.const cO usO) x)
      else stuckIrrel mode r env depth (.lit (.strVal st)) (.app (.const cO usO) x)
    | _, _ => stuckIrrel mode r env depth (.lit l) (.app f x)
  | .app f x, .lit l =>
    match l, f with
    | .strVal st, .const cO usO =>
      if cO = stringOfListName ∧ usO = [] ∧ strLitSupported env then
        r.defeq depth (.app (.const cO usO) x) (strLitToConstructor st)
      else stuckIrrel mode r env depth (.app (.const cO usO) x) (.lit (.strVal st))
    | _, _ => stuckIrrel mode r env depth (.app f x) (.lit l)
  | .fvar i ty₁, .fvar j ty₂ =>
    if i == j then pure true
    else stuckIrrel mode r env depth (.fvar i ty₁) (.fvar j ty₂)
  | .const n us, .const n' us' =>
    if n = n' then do
      if ← liftFueled "level comparison" (Level.isEquivList us us') then
        pure true
      else stuckIrrel mode r env depth (.const n us) (.const n' us')
    else stuckIrrel mode r env depth (.const n us) (.const n' us')
  | .app f₁ a₁, .app f₂ a₂ => do
    -- Stuck applications: **spine-wise** congruence (the official
    -- kernel's `is_def_eq_app`, lean4lean's `isDefEqApp`, nanoda's
    -- `def_eq_app`): equal spine lengths, one head comparison, then
    -- the argument lists pairwise (never the partial applications
    -- one by one).
    if (Expr.app f₁ a₁).getAppArgs.length =
        (Expr.app f₂ a₂).getAppArgs.length then
      if ← r.defeq depth (Expr.app f₁ a₁).getAppFn
          (Expr.app f₂ a₂).getAppFn then
        if ← defEqList r env depth (Expr.app f₁ a₁).getAppArgs
            (Expr.app f₂ a₂).getAppArgs then pure true
        else stuckIrrel mode r env depth (.app f₁ a₁) (.app f₂ a₂)
      else stuckIrrel mode r env depth (.app f₁ a₁) (.app f₂ a₂)
    else stuckIrrel mode r env depth (.app f₁ a₁) (.app f₂ a₂)
  -- One-sided λ: eta, else the stuck fallbacks.  (Two λs never get
  -- here: `quickDefEq` decides them.)
  | .lam ty₁ body₁ m₁, b₂ => do
    if ← etaCert mode r env depth ty₁ body₁ m₁ b₂ then pure true
    else stuckIrrel mode r env depth (.lam ty₁ body₁ m₁) b₂
  | a₁, .lam ty₂ body₂ m₂ => do
    if ← etaCert mode r env depth ty₂ body₂ m₂ a₁ then pure true
    else stuckIrrel mode r env depth a₁ (.lam ty₂ body₂ m₂)
  -- Distinct whnf-stuck head symbols: only the stuck fallbacks can
  -- equate them; `false` is always sound.
  | e₁, e₂ => stuckIrrel mode r env depth e₁ e₂

with_core_view
/-- **The definitional-equality body** (the official kernel's
`is_def_eq_core`, clause for clause): the syntactic fast path; the
`Bool.true` shortcut (`boolTrueShortcut`: right side `Bool.true`,
left side fvar-free — official's `(!has_fvar(t) || m_eager_reduce) &&
is_constant(s, Bool.true)`; the eager flag is not mirrored); the cheap
head normalization of both sides (`whnfCore` with `cheap_proj`);
`quickDefEq`; proof irrelevance (`propIrrelCommit`, official's
`is_def_eq_proof_irrel`, after the cheap head normalization and before
any delta, in Lean's order); the lazy-delta loop
(`lazyDeltaReduction`); the proj/proj check (`defeqProjPair`); the
FULL `whnfCore` of both sides and, if either changed, a restart; and
the stuck comparison (`defeqStuck`).  The restarts — after a literal
acceleration in the loop and after the full `whnfCore` — are `defeq`
calls, as official's are `is_def_eq_core` calls, so every entry runs
the prefix (proof irrelevance included) exactly once, by construction;
the long chains — the unfoldings — are iterations of the lazy loops. -/
def defeqBody (r : (CoreFns md) m) (env : Env md) : Nat → Expr md → Expr md → m Bool :=
  fun depth a b => do
    if a == b then pure true else
    if ← (if b.isBoolTrue && !a.hasFvar then boolTrueShortcut r depth a
        else pure false) then pure true else
    let a' ← r.whnfCore true depth a
    let b' ← r.whnfCore true depth b
    match ← quickDefEq mode r depth a' b' with
    | some v => pure v
    | none =>
    match ← propIrrelCommit r env depth a' b' with
    | some v => pure v
    | none =>
    match ← lazyDeltaReduction mode r env depth defeqLoopFuel a' b' with
    | .verdict v => pure v
    | .unknown a₁ b₁ =>
    if ← defeqProjPair mode r env depth a₁ b₁ then pure true else
    -- the full `whnfCore` can only differ from the cheap one where the
    -- cheap mode left a projection stuck, which is then the spine head
    -- (`whnfCore` stops there); without one, the restart's test
    -- would find both sides unchanged, so it is skipped (cost only)
    if !a₁.headIsProj && !b₁.headIsProj then defeqStuck mode r env depth a₁ b₁ else
    let a₂ ← r.whnfCore false depth a₁
    let b₂ ← r.whnfCore false depth b₁
    if a₂ == a₁ && b₂ == b₁ then defeqStuck mode r env depth a₁ b₁
    else r.defeq depth a₂ b₂

with_core_view
/-- Check that a (raw) type is a `Prop` by annotating it and inferring
its sort. -/
def isPropType (r : (CoreFns md) m) (env : Env md) (depth : Nat) (ty : Expr md) :
    m Bool := do
  let ty' ← r.annotate depth ty
  -- io grade: `ty'` is the pass's own output, already
  -- annotated — the bottom-up circularity guard: annotation of a node
  -- consults `inferIO` only on subterms whose annotation is complete
  let s ← ensureSort r env depth (← r.inferIO depth ty')
  liftFueled "level comparison" (Level.isEquiv s Level.zero)

/-! ### The untrusted annotation writes

The pass is the existing normalizer: at the verified modes its ∀/λ
clauses *write* the `pw` datum the front door then *validates*.  The
write is untrusted by design — a wrong datum declines, never
unsoundness — and it is a no-op wherever the input already carries a
non-placeholder annotation (`pwWritten`): explicit input annotations
are judged by validation, never overwritten.  The parser's placeholder
for an absent `"pw"` field is `.never`, which is also a legitimate
value; the pass therefore recomputes over `.never` unconditionally
(harmless: a genuinely never-zero codomain recomputes to `.never`),
and the *only* input annotations preserved are the `ifAllZero` ones.
-/

with_core_view
/-- The ∀ node's datum: the zero-ness of the *codomain*'s sort, on the
already-annotated opened body — exactly the value `inferBody`'s ∀
clause validates against (`(forall-cod)`).

**The chain read (proof-lane repair).**  A ∀ body that is
itself a ∀ reuses its inner neighbour's datum instead of inferring:
`zeronessOf (imax u v) = zeronessOf v`, so every node of a telescope
carries the *leaf* codomain sort's zero-ness.  This is the same rule
`annotPwLam` already applies through `lamPw`, and it is what makes the
spec pass pay **one** inference per ∀ telescope, as the design's
telescope-collapse paragraph claims — and what makes it agree with the
interned pass, which computes at the leaf and threads outward
(`annotateBindersOutI`).

Without it the spec inferred the whole inner telescope at every node,
so it *failed* on terms the interned pass accepts — e.g.
`∀ (x : Prop), ∀ (y : Foo), Prop` with `Foo` absent from the
environment: `annotate` never looks a constant up, but inferring the
inner ∀ node does.  See the proof-lane finding in DESIGN.md. -/
def annotPwPi (r : (CoreFns md) m) (env : Env md) (depth : Nat) (body' : Expr md) :
    m PropWhen := do
  -- The head-symbol reader first.  It subsumes the
  -- chain read (`typeSortPW` of a ∀ IS its `forallPw`) and answers
  -- most leaves without inference; the pass is untrusted — `infer`
  -- validates every datum it writes — so the reader owes no licence
  -- here, only the datum's agreement (census: 0 non-equivalent data).
  match typeSortPW env.find? body' with
  | some pw => pure pw
  | none => do
    -- io grade: `body'` is already annotated (bottom-up)
    let v ← ensureSort r env depth (← r.inferIO depth body')
    pure (Level.zeronessOf v)

with_core_view
/-- The λ node's datum: the zero-ness of the sort of the *body's type*.
Mirrors `inferBody`'s λ clause exactly — a λ body reuses its inner
neighbour's datum (the chain rule, no inference), any other body pays
one leaf computation (`(lam-cod-leaf)`). -/
def annotPwLam (r : (CoreFns md) m) (env : Env md) (depth : Nat) (body' : Expr md) :
    m PropWhen := do
  -- the reader first (it subsumes the `lamPw`
  -- chain read), as in `annotPwPi`
  match proofPW env.find? body' with
  | some pw => pure pw
  | none => do
    -- io grade: `body'` is already annotated (bottom-up)
    let bt ← r.inferIO depth body'
    let vb ← ensureSort r env depth (← r.inferIO depth bt)
    pure (Level.zeronessOf vb)

with_core_view
/-- The annotation body: compute the codomain-sort annotations of every
binder, bottom-up, by real inference on the opened (already annotated)
body.  For a `forallE` the annotation is the body's sort (so this also
checks that the body *is* a type — the ∀-formation rule); for a `lam`
it is the sort of the body's type.  The `.app` clause is structural:
the application rule is not checked here.  The inference sweep that
follows re-checks every application and every binder body and
validates each annotation against its own result; what it takes from
the annotations is a licence to skip a *certificate* at a binder whose
datum is `never`, never a typing it does not redo. -/
def annotateBody (r : (CoreFns md) m) (env : Env md) : Nat → Expr md → m (Expr md) :=
  fun depth e =>
    match e with
    | .bvar i => pure (.bvar i)
    | .fvar idx ty =>
      -- Leaf scope check, as in `inferBody`: annotation is the pass raw
      -- input enters through, so a dangling free variable in the input
      -- is rejected here (depth 0: any `fvar` fails).
      if idx < depth then pure (.fvar idx ty)
      else throw (.invalid "free variable out of scope")
    | .sort u => pure (.sort u)
    | .const n us => pure (.const n us)
    | .lit (.natVal n) => do
      -- a literal is well-formed exactly when its type's declarations
      -- are stored in the expected shape
      if natLitSupported env then pure (.lit (.natVal n))
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal s) => do
      -- as for `Nat` literals; the missing-support verdict is a
      -- decline (exit 2), the feature being positively detected
      if strLitSupported env then pure (.lit (.strVal s))
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .app f a => do
      -- structural (the application rule's checks
      -- moved to the driver's inference sweep — `inferBody`'s app
      -- clause re-checks every argument unconditionally)
      let f' ← r.annotate depth f
      let a' ← r.annotate depth a
      pure (.app f' a')
    | .forallE ty body mb => do
      -- structural (no annotation to compute and no
      -- checks — the driver's inference sweep re-checks every binder
      -- body via the ∀/λ rules)
      let ty' ← r.annotate depth ty
      let body' ← r.annotate (depth + 1) (body.instantiate1 (.fvar depth ty'))
      let pw ← if !pwWritten mb.pw then
          annotPwPi r env (depth + 1) body'
        else pure mb.pw
      pure (.forallE ty' (body'.abstract1 depth) { mb with pw })
    | .lam ty body mb => do
      let ty' ← r.annotate depth ty
      let body' ← r.annotate (depth + 1) (body.instantiate1 (.fvar depth ty'))
      let pw ← if !pwWritten mb.pw then
          annotPwLam r env (depth + 1) body'
        else pure mb.pw
      pure (.lam ty' (body'.abstract1 depth) { mb with pw })
    | .letE ty v b _ => do
      -- The body is annotated *with the value transparent* — nanoda's
      -- `infer_let` instantiates the body with the value and recurses
      -- (the official kernel gets the same transparency from valued
      -- let-fvars in its local context).  Ix.Kernel fvars carry no value,
      -- so the body is annotated as its zeta reduct; an opened opaque
      -- variable was tried and rejects real streams (elaborated `let`
      -- bodies rely on the value definitionally — see DESIGN.md).
      --
      -- The official `infer_let` triple — `ensure_sort_core(infer(type))`,
      -- `infer(val)`, `is_def_eq(val_type, type)` — runs HERE, on the
      -- annotated annotation and the annotated value, before the reduct
      -- is taken. Because this clause returns the ζ reduct, downstream
      -- `inferBody` only ever sees let-free terms; without this check,
      -- an ill-typed unused binding like `let y : Nat := Bool.true; Nat.zero`
      -- would be accepted where the official kernel rejects it.
      let ty' ← r.annotate depth ty
      let _ ← ensureSort r env depth (← r.infer depth ty')
      let v' ← r.annotate depth v
      let tv ← r.infer depth v'
      unless ← r.defeq depth tv ty' do
        throw (.invalid "let value type mismatch")
      r.annotate depth (b.instantiate1 v)
    | .proj sn i pe => do
      let e' ← r.annotate depth pe
      -- Run the projection rule (the one place it is checked; this
      -- establishes the semantic proj clause of `AnnotOk`).  A table
      -- entry types the node directly (the display name is normalized
      -- to the type's head, so reduction's table lookup is complete on
      -- annotated terms); a family without a table is a modeled one
      -- and has no `.proj` typing at all.
      let te ← r.whnf depth (← r.inferIO depth e')
      match te.getAppFn with
      | .const T _ =>
        match env.findProj? T i with
        | some entry => do
          -- Issue #7: the node's OWN structure name is
          -- official's `infer_proj` premise `const_name(I) ==
          -- proj_sname(e)`, and it is checked HERE and not only on the
          -- annotated term: the normalization to the type's head below
          -- would otherwise repair a node that names another
          -- inductive, and official rejects it ("invalid projection").
          unless T = sn do
            throw (.invalid "invalid projection: the node names another structure")
          unless te.getAppArgs.length = entry.numParams do
            throw (.invalid "projection parameter mismatch")
          pure (.proj T i e')
        | none =>
          -- Every supported projection is a native table entry (no
          -- elimination fallbacks). An out-of-range index on a
          -- projectable structure (its field 0 has an entry) is invalid;
          -- a shape without any projection support declines.
          throw (if (env.findProj? T 0).isSome then
              CheckError.invalid "projection index out of range"
            else .notImplemented "projection on a non-structure-like type")
      | _ => throw (.notImplemented "projection on a non-structure type")

end Bodies

with_core_view
/-- Tie the bodies together at a monad: the record whose entry points
are the bodies applied to the record one fuel level down.  Fuel is
*only* here — exhaustion is an internal error, never a verdict.  The
next level is constructed lazily, inside each entry point's closure
(constant work per call; an eager tower would cost `fuel` allocations
per instantiation). -/
def coreKnot {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (mode : CheckMode) (env : Env md)
    (wrap : (CoreFns md) m → (CoreFns md) m) : Nat → (CoreFns md) m
  | 0 =>
    { whnfCore := fun _ _ _ => throw (.internal "fuel exhausted: whnfCore")
      whnf := fun _ _ => throw (.internal "fuel exhausted: whnf")
      infer := fun _ _ => throw (.internal "fuel exhausted: infer")
      defeq := fun _ _ _ => throw (.internal "fuel exhausted: defeq")
      annotate := fun _ _ => throw (.internal "fuel exhausted: annotate")
      inferIO := fun _ _ => throw (.internal "fuel exhausted: infer") }
  | fuel + 1 =>
    wrap
      { whnfCore := fun c d e =>
          whnfCoreBody mode (coreKnot mode env wrap fuel) env c d e
        whnf := fun d e => whnfBody (coreKnot mode env wrap fuel) env d e
        infer := fun d e =>
          inferBody mode (coreKnot mode env wrap fuel) env d e
        defeq := fun d a b =>
          defeqBody mode (coreKnot mode env wrap fuel) env d a b
        annotate := fun d e =>
          annotateBody (coreKnot mode env wrap fuel) env d e
        -- **The io slot**.  The grade's meaning is
        -- the mode's: at the gated mode the io body, tied to the io-grade
        -- view of the knot one level down (the grade propagates, as
        -- official's `infer_only` does); at every other mode the full
        -- inference body, verbatim — "in R mode infer_only is just
        -- equivalent to infer" (the task-#170 order).  The selection
        -- reads mode-and-datum-free data (`mode.betaGate`, the same bit
        -- the β gate reads) and is made once per knot level.
        inferIO := fun d e =>
          if mode.betaGate then
            inferBodyIO mode
              (CoreFns.ioView (coreKnot mode env wrap fuel)) env d e
          else inferBody mode (coreKnot mode env wrap fuel) env d e }

/-- The shared fuel for the checker core: bounds the recursion depth of
reduction, inference and definitional equality.  Exhaustion is an
internal error, never a verdict. -/
def checkFuel : Nat := 100000

end Ix.Kernel
