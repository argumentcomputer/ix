module

public import IxCK.Kernel.Checker.CoreFinal
public import IxCK.Kernel.Checker.NativeFast
public import IxCK.Kernel.Checker.EvidencePure
public import IxCK.Kernel.Cached.Policy

@[expose] public section

/-!
# Shard-immutable `FinalEnv` declaration checker

Checks declarations in `SilentM md` (`Unit`-error, `Msg`/`String`-free) against
ONE shard-wide immutable `FinalTrie md` bundled with three monotone capability
booleans (`ctx : FinalEnv md`) plus a declaration-boundary slot counter
`limit : Nat`:
* Inside `CoreFinal` (`whnfFinal`, `inferFinal`, `inferIOFinal`,
  `isDefEqFinal`, `ensureSortFinal`, `annotateFinal`), NO `limit` parameter is
  threaded and NO trie mutation occurs. Once `Nat`, `String`, and `PUnit` are
  installed, `refreshFinalEnvCaps` returns the exact same `ctx` pointer across
  all subsequent declarations, maximizing cross-declaration trace memoization.
* At declaration boundaries, `constsResolveIdx ctx.trie limit` is enforced
  before entering `CoreFinal`, `addedNoBackAuxIdx` and `addedRecCtorsOkIdx`
  guard inductive/assumed block boundaries, and `slotAdvance?`/`slotAdvanceRev?`
  advance `limit` monotonically.
* `advanceAssumedListFinal` provides the matching assumed-constant installation
  step for interleaved assumed/owned shard verification loops.

Soundness into `Rules.DeclRunJ`, `Model.EnvModelT`, `Cached.StrongModel`,
`Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty` is proved in
`IxCK/Kernel/Verify/FinalCheck.lean`, `IxCK/Kernel/Verify/Cached/FinalRef.lean`,
and `IxCK/Kernel/Audit/FinalAudit.lean`.
-/

namespace Ix.Kernel

/-! ## Assumed-constant block advancement (for interleaved shard loops) -/

/-- Idempotently advance `(limit, env)` across a chronological list `cis` of
already-authenticated constants in `final`, skipping constants already visible
at `≤ limit`, enforcing `addedNoBackAuxOneIdx final limit0` on each newly
exposed constant against the block's starting `limit0`, and checking
`slotAdvance?` on each newly exposed constant. -/
def advanceAssumedIdempLoop (final : FinalTrie md) (limit0 : Nat) :
    Nat → Env md → List (ConstantInfo md) → Option (Nat × Env md) := sorry

/-- First-order membership check on a short canonical basis `List (ConstantInfo md)`
using exact structural equality `constantInfoEqFO`. -/
def constantInfoListContainsEqFO (ci : ConstantInfo md) : List (ConstantInfo md) → Bool := sorry

/-- First-order kernel invariant for assumed constants (`advanceAssumedListFinal`):
whenever `ci.name` is one of the 19 `reservedBasisNames` (roles `0..3, 8..17, 32..36`),
`ci` MUST be structurally identical (`constantInfoEqFO`) to its canonical pinned
`BasisKind.*.declsA` entry. Non-basis keys pass in O(1) without scanning any list. -/
def assumedReservedBasisOkFO (ci : ConstantInfo md) : Bool := sorry

/-- First-order list lift of `assumedReservedBasisOkFO`. -/
def assumedReservedBasisListOkFO : List (ConstantInfo md) → Bool := sorry

/-- First-order test for any of the 15 kernel-accelerated `Nat` operation roles
(`Role.natPred` = 41 through `Role.natShiftRight` = 55: `natOpNames ++ natDivModNames`). -/
def isNatOpRoleKeyFO (k : Key md) : Bool := sorry

/-- First-order test for whether a batch of assumed constants installs any
kernel-accelerated `Nat` operation role (`41..55`). -/
def listHasNatOpRoleFO : List (ConstantInfo md) → Bool := sorry

/-- Advance `(ctx, limit, env)` across a chronological list `cis` of
already-authenticated constants: advances slots idempotently (checking
`addedNoBackAuxOneIdx` at the starting `limit` for every newly exposed constant),
checks `addedRecCtorsOkIdx` at the ending `limit'` and `assumedReservedBasisListOkFO`
(requiring every `reservedBasisNames` entry to match its canonical pinned `BasisKind.*.declsA`
structurally), refreshes `ctx`'s monotone capability flags, and disables native `Nat`-op
reduction (`disableNatOpsFinalEnv`) whenever an uncertified `Nat` op role (`41..55`) is
assumed without `ctx.prim.natAssumed = true` (Finding 55). -/
def advanceAssumedListFinal (st : FinalEnv md × Nat × Env md)
    (cis : List (ConstantInfo md)) : Option (FinalEnv md × Nat × Env md) := sorry

/-! ## Pinned basis installation against `FinalEnv` -/

/-- Install one pinned basis constant against `final` at slot `limit + 1`. -/
def installBasisDeclFinal (final : FinalTrie md) (st : Nat × Env md)
    (ci : ConstantInfo md) : SilentM md (Nat × Env md) := sorry

/-- Install a chronological list of pinned basis constants against `final`. -/
def installBasisListFinal (final : FinalTrie md) :
    Nat × Env md → List (ConstantInfo md) → SilentM md (Nat × Env md) := sorry

/-- Check and install a pinned basis block against `(ctx, limit, env)`,
refreshing `ctx`'s monotone capability flags once at the block boundary. -/
def checkBasisDeclFinal (st : FinalEnv md × Nat × Env md)
    (kind : BasisKind) : SilentM md (FinalEnv md × Nat × Env md) := sorry

/-! ## Declaration-value checkers over `CoreFinal` (zero `limit` inside `CoreFinal`) -/

/-- Check a `ConstantVal` header against `(ctx, limit)`: enforces
`constsResolveIdx ctx.trie limit cv.type` before calling `annotateFinal`, then
checks the annotated type via `inferFinal` and `ensureSortFinal`. -/
def checkConstantValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (cv : ConstantVal md) :
    SilentM md (ConstantVal md) := sorry

/-- Check a definition body against `(ctx, limit)`, advance slot `limit + 1`,
and refresh `ctx` capability flags. -/
def checkDefnValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint) :
    SilentM md (FinalEnv md × Nat × Env md × Expr md) := sorry

/-- Check a theorem body against `(ctx, limit)`, verify `Prop` type via
zero-fuel `Level.isAlwaysZero`, advance slot `limit + 1`, and refresh capability flags. -/
def checkThmValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (FinalEnv md × Nat × Env md) := sorry

/-- Check an opaque body against `(ctx, limit)`, install `.axiomInfo cv`,
advance slot `limit + 1`, and refresh capability flags. -/
def checkOpaqueValFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (env : Env md)
    (cv : ConstantVal md) (value : Expr md) :
    SilentM md (FinalEnv md × Nat × Env md) := sorry

/-! ## `Nat` recurrence and `Nat.div`/`Nat.mod` certification over `CoreFinal` -/

/-- Limit-free `Nat` recurrence certification using `isDefEqFinal`. -/
def certifyNatEqsFinal (fuel : Nat) (ctx : FinalEnv md) :
    List (Expr md × Expr md) → SilentM md Bool := sorry

/-- Single-cert annotation + inference + definitional-equality check for one
substituted `Nat` div/mod proof certificate (`applied : rhs`). -/
def checkDivModAppliedFinal (fuel : Nat) (pre : Bool) (ctx : FinalEnv md)
    (applied rhs : Expr md) : SilentM md Bool := sorry

/-- Single-pass `Nat.div`/`Nat.mod` certificate checker over `CoreFinal`.
Computes `sp`, `hyps'`, and `rhs` once per certificate, validates the
syntactic/resolution guards once (zero duplicate `exprSubstConstAllFO` or
`constsResolveIdx` passes), and retries only the failing certificate's
`annotateFinal`/`inferFinal`/`isDefEqFinal` when `preAnnotated = true` fails. -/
def checkDivModCertsFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (c : Key md) (annVal : Expr md)
    (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)) : SilentM md Bool := sorry

/-- Fallback retry for `checkDivModEvidenceFinal` when `preAnnotated = true` fails. -/
@[inline] def checkDivModRetryFinal (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalEnv md) (limit : Nat) (c : Key md) (value' : Expr md)
    (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)) : SilentM md Unit := sorry

/-- Check `Nat.div`/`Nat.mod` evidence against pre-install `(ctx, limit)` and
post-install `limit2` in a single pass via `checkDivModCertsFinal`.
Omits the closure-only refusal filter `evidenceLocalIdx` (unused by the model
and incompatible with erased assumed theorem proof bodies on sharded claims). -/
def checkDivModEvidenceFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ctx : FinalEnv md) (limit limit2 : Nat) (c : Key md) (value' : Expr md) :
    SilentM md Unit := sorry

/-! ## Single-declaration and fold entrypoints over shard-immutable `FinalEnv` -/

/-- Check one declaration against shard-immutable `(ctx, limit, env)` using
limit-free `CoreFinal` and advancing `limit` via `slotAdvance?`/`slotAdvanceRev?`.
Enforces `declAnchorOkFO` (`Declaration.anchorMismatch?` + never-installed role
guards for `sorryAx` and compiler-trust roles `103..107`) before dispatch. -/
def checkDeclTrieFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : FinalEnv md × Nat × Env md) (d : Declaration md) :
    SilentM md (FinalEnv md × Nat × Env md) := sorry

/-- Policy-parameterized shard-immutable declaration checker (explicit 7-ctor
`Declaration` dispatch, zero wildcard join points). -/
def checkDeclTrieFinalUnder (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md)
    (st : FinalEnv md × Nat × Env md) (d : Declaration md) :
    SilentM md (FinalEnv md × Nat × Env md) := sorry

/-- Fold `checkDeclTrieFinal` over `ds` against shard-immutable `(ctx, limit, env)`. -/
def checkDeclsTrieFinalLoop (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md) :
    FinalEnv md × Nat × Env md → List (Declaration md) →
    SilentM md (FinalEnv md × Nat × Env md) := sorry

/-- Fold `checkDeclTrieFinalUnder` over `ds` against shard-immutable `(ctx, limit, env)`. -/
def checkDeclsTrieFinalUnderLoop (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) :
    FinalEnv md × Nat × Env md → List (Declaration md) →
    SilentM md (FinalEnv md × Nat × Env md) := sorry

/-- Zero-rebuild compositional shard-immutable checker starting from an
already-constructed `(ctx, limit, env₀)`. -/
def checkDeclsTrieFinalFromFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ctx : FinalEnv md) (limit : Nat) (env₀ : Env md)
    (ds : List (Declaration md)) : SilentM md (FinalEnv md × Nat × Env md) := sorry

/-- Compositional assumption-frontier shard-immutable checker returning
`(ctx', env')`: builds ONE immutable `FinalTrie` from `(env₀, plannedNew)`,
checks `ds`, verifies the final slot ceiling equals `env₀.consts.length + plannedNew.length`
(discharging `NoLateAux`), and returns `(ctx', env')` for subsequent limit-free
`CoreFinal` queries (`Eval`/`Binding`). -/
def checkDeclsTrieFinalFromWithFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md)) : SilentM md (FinalEnv md × Env md) := sorry

/-- Compositional assumption-frontier shard-immutable checker returning `env'`. -/
def checkDeclsTrieFinalFrom (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md))
    (ds : List (Declaration md)) : SilentM md (Env md) := sorry

/-- Full-proof shard-immutable checker from `Env.empty`, returning `(ctx', env')`. -/
def checkDeclsTrieFinalWithFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (FinalEnv md × Env md) := sorry

/-- Full-proof shard-immutable checker from `Env.empty`, returning `env'`. -/
def checkDeclsTrieFinal (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (Env md) := sorry

/-- Policy-parameterized shard-immutable checker from `env₀`, returning `(ctx', env')`. -/
def checkDeclsTrieFinalUnderFromWithFinal (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (FinalEnv md × Env md) := sorry

/-- Policy-parameterized shard-immutable checker from `env₀`, returning `env'`. -/
def checkDeclsTrieFinalUnderFrom (policy : Cached.AxiomPolicy) (fuel : Nat)
    (preAnnotated : Bool) (ev : Evidences md) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (Env md) := sorry

end Ix.Kernel
