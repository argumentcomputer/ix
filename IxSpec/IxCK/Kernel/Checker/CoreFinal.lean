module

public import IxCK.Kernel.Env.FinalEnv
public import IxCK.Kernel.Checker.CoreHelpers

@[expose] public section

/-!
# Shard-immutable limit-free fast checker (`CoreFinal`)

Limit-free twin of `IxCK/Kernel/Checker/CoreFast.lean` operating over a single
shard-immutable `ctx : FinalEnv md` (`FinalTrie` + 3 monotone capability flags).

Design highlights:
* **Zero `limit : Nat` parameter** on all 23 reduction/defeq/inferIO mutual
  functions, all 4 `inferFinal` mutual functions, `annotateFinal`,
  `ensureSortFinal`, and `isDefEqFinal`: `-1` column on every kernel chip and
  100% cross-declaration Formal Aiur trace memoization across a shard.
* **O(1) capability guards**: `ctx.hasNat`, `ctx.hasStr`, `ctx.hasPUnit` replace
  repeated `natLitSupportedIdx`/`strLitSupportedIdx`/`isUnitLikeTyIdx` trie walks.
* **Zero closures, 1-level `match`, shallow mutual AST**: preserves the exact
  constructor-splitting and value-depth profile of `CoreFast.lean`.

Soundness against `Ix.Kernel.Rules` (under `FinalEnvAgree ∧ EnvWF ∧
RecCtorsResolved ∧ NatOpGuardInv ∧ constsResolve`) and exact counter-`0`
equality with `CoreFast` are proved in `IxCK/Kernel/Verify/CoreFinal.lean`.
-/

namespace Ix.Kernel

/-! ## Limit-free head/plan helpers over `FinalEnv` -/

/-- Limit-free direct constant-head delta unfolding without `getAppFn`/`mkAppN`. -/
def unfoldConstHeadFinal (ctx : FinalEnv md) : Expr md → Option (Expr md) := sorry

/-- Limit-free saturated/over-applied recursor arity check. -/
def recArityFinal (ctx : FinalEnv md) (n : Key md) (us : List Level)
    (nArgs : Nat) : Option Nat := sorry

/-- Limit-free classification of `majorToCtorFinal` rescue dispatch. -/
def rescuePlanFinal (ctx : FinalEnv md) (rules : List (RecRule md))
    (major : Expr md) : RescuePlan md := sorry

/-- Limit-free validated recursor-head lookup for `iotaRecFinal`. -/
def iotaRecHeadFinal (ctx : FinalEnv md) (e : Expr md) : Option (IotaRecHead md) := sorry

/-- Limit-free validated constructor-major rule match for `iotaRecFinal`. -/
def iotaMajorRuleFinal (ctx : FinalEnv md) (rules : List (RecRule md))
    (major : Expr md) : Option (IotaMajorRule md) := sorry

/-- Limit-free validated header check for `structEtaCertWithFinal`. -/
def structEtaHeadFinal (ctx : FinalEnv md) (a wtb : Expr md) : Option (StructEtaHead md) := sorry

/-- Limit-free validated header check for `structUnitHeadFinal`. -/
def structUnitHeadFinal (ctx : FinalEnv md) (wta : Expr md) : Option (StructUnitHead md) := sorry

/-- Limit-free, zero-fuel single `And` rescue slot guard (`j ∈ {0, 1}`). -/
def andRescueSlotOkFinal (ctx : FinalEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) (j : Nat) : Bool := sorry

/-- Limit-free, zero-fuel `And` rescue slot guard (unrolled over `{0, 1}`). -/
def andRescueSlotsFinal (ctx : FinalEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) : Bool := sorry

/-- Limit-free single-lookup saturated/over-applied recursor head builder.
Accepts `argsRev` directly from 1-arg `collectAppSpineRev`, reversing only when
the head is a saturated recursor. -/
def recHeadFinal (ctx : FinalEnv md) (n : Key md) (us : List Level)
    (argsRev : List (Expr md)) : Option (IotaRecHead md) := sorry

/-- Limit-free twin of `closedCtorHeadIdx`. -/
def closedCtorHeadFinal (ctx : FinalEnv md) (e : Expr md) : Option (Key md) := sorry

/-- Limit-free twin of `classifyCtorPairIdx`. -/
def classifyCtorPairFinal (ctx : FinalEnv md) (a b : Expr md) : CtorPairAction md := sorry

/-- Limit-free O(1) `Red.natAddSucc` major step (`Nat.add b (k+1) ↦ Nat.succ (b + k)`). -/
def natAddSuccStepFinal (ctx : FinalEnv md) (e : Expr md) : Option (Expr md) := sorry

/-- Non-mutual string-literal expansion step for `iotaRecFinal` and `whnfCoreFinal`. -/
def strLitWhnfStepFinal (ctx : FinalEnv md) (s : String) : StrLitStep md := sorry

/-- Non-mutual left string-literal expansion step for `defeqStuckFinal`. -/
def strLitDefEqStepLFinal (ctx : FinalEnv md) (st : String) (b' : Expr md) :
    Option (ExprPair md) := sorry

/-- Non-mutual right string-literal expansion step for `defeqStuckFinal`. -/
def strLitDefEqStepRFinal (ctx : FinalEnv md) (a' : Expr md) (st : String) :
    Option (ExprPair md) := sorry

/-! ## Limit-free core reduction, definitional equality, and inference -/

/-- First-order `reduceNat` (and 19 non-`Nat` native ops) over `FinalEnv`. -/
def reduceNatFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option (Expr md)) := sorry

/-- Limit-free `Nat` literal extraction directly or after `whnfFinal`. -/
def extractNatFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option Nat) := sorry

/-- Limit-free signed integer literal extraction (`Int.ofNat n` / `Int.negSucc n`). -/
def extractIntFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option SignedNat) := sorry

/-- Limit-free `BitVec.ofNat w n` extraction using non-delta `whnfCoreFinal`
plus guarded delta so `BitVec.ofNat` itself is never unfolded. -/
def extractBvOfNatFinal : Nat → FinalEnv md → Nat → Nat → Expr md → SilentM md (Option Nat) := sorry

/-- Limit-free `Char.ofNat n` extraction using non-delta `whnfCoreFinal` plus
guarded prim/delta so `Char.ofNat` itself is never unfolded. -/
def extractCharFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option Nat) := sorry

/-- Limit-free `List Char` folding into a proof-carrying valid UTF-8 byte buffer
(`Utf8Buf`) for `String.ofList` folding. -/
def foldCharListFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option Utf8Buf) := sorry

/-- Limit-free arity-1 non-`Nat` primitive reduction. -/
def reducePrimUn1Final : Nat → FinalEnv md → Nat → Role → Expr md → SilentM md (Option (Expr md)) := sorry

/-- Limit-free arity-2 non-`Nat` primitive reduction. -/
def reducePrimBin2Final : Nat → FinalEnv md → Nat → Role → Expr md → Expr md →
    SilentM md (Option (Expr md)) := sorry

/-- Limit-free arity-3 non-`Nat` primitive reduction (`BitVec.ult`). -/
def reducePrimTri3Final : Nat → FinalEnv md → Nat → Role → Expr md → Expr md → Expr md →
    SilentM md (Option (Expr md)) := sorry

/-- Limit-free top-level non-`Nat` primitive reduction dispatcher across all 19 ops
(zero `finalFind?` trie lookups). -/
def reducePrimFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Option (Expr md)) := sorry

/-- First-order `iotaRec` (at `.verified`, taking pre-validated `IotaRecHead`,
direct K-major without `whnf`, `slotsNeverFO` O(1) cert skip, single `ctorTyInst`,
and direct `.never`-λ peeling via `iotaApplyRhsFO`). -/
def iotaRecFinal : Nat → FinalEnv md → Nat → IotaRecHead md → SilentM md (Option (Expr md)) := sorry

/-- First-order `majorToCtor` (K rescue, structure-η rescue, `And` rescue) with
shared `inferIOFinal`/`whnfFinal`/`collectAppSpineAcc` header to stay shallow. -/
def majorToCtorFinal : Nat → FinalEnv md → Nat → List (RecRule md) → Expr md →
    SilentM md (Expr md) := sorry

/-- First-order `structEtaCertWith` (at `.verified`, where `ttChecks = false`). -/
def structEtaCertWithFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → Expr md →
    SilentM md Bool := sorry

/-- First-order definitional equality core operating on ALREADY-`whnfCoreFinal`'d
`a'` and `b'`, using merged single-lookup `unfoldInfoFinal` + deferred `applyUnfoldInfo`. -/
def defeqCoreFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md → SilentM md Bool := sorry

/-- Spine-based `whnfCoreFinal`: decomposes application spines once via
`collectAppSpineAcc`, batches multi-λ β-reduction via `whnfBetaSpineFinal`,
dispatches saturated/over-applied recursors in one `recArityFinal` check, and
returns stuck applications verbatim with zero re-allocation. -/
def whnfCoreFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md) := sorry

/-- First-order io-grade type inference (`inferBodyIO` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. -/
def inferIOFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md) := sorry

/-- First-order `structUnitCert`. -/
def structUnitCertFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool := sorry

/-- First-order `proofIrrel` (unit-like + `Prop`). -/
def proofIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool := sorry

/-- First-order hoisted `propIrrel` with 1-pass `proofFastPairFinal`. -/
def propIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool := sorry

/-- First-order `stuckIrrel` (structEta both ways, structUnit, proofIrrel). -/
def stuckIrrelFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool := sorry

/-- First-order structural / stuck definitional equality step via non-mutual
`classifyStuckFO` and telescope-batched `defeqTeleFinal`. -/
def defeqStuckFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → SilentM md Bool := sorry

/-- First-order `whnf` loop with direct `.constHead` unfolding via
`unfoldConstHeadFinal`, `isNatRedCandidate` filtering, and closed-subterm
`depth := 0` rebasing. -/
def whnfFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md) := sorry

/-- Delayed-substitution first-order telescope spine certification (`iotaCerts`):
skips all `instantiate1` work on `.never` slots when `lic = true`. -/
def iotaCertsSpineFinal : Nat → FinalEnv md → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool := sorry

/-- First-order `structEtaProjCerts`. -/
def structEtaProjCertsFinal : Nat → FinalEnv md → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool := sorry

/-- First-order `etaCert` (at `.verified`, validating `pwEqFO m₁.pw m₂.pw`). -/
def etaCertFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool := sorry

/-- First-order pairwise definitional equality on expression lists (`defEqList`). -/
def defEqListFinal : Nat → FinalEnv md → Nat → List (Expr md) → List (Expr md) → SilentM md Bool := sorry

/-- First-order definitional equality (`defeqBody` at `.verified`) with
closed-subterm `depth := 0` rebasing, pre-`whnfCore` 1-pass `proofFastPairFinal`,
generalized closed-ctor shortcut, and value `whnfCore` skip. -/
def defeqFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md → SilentM md Bool := sorry

/-- Batched multi-λ β-reduction over a spine: accumulates closed arguments into
`subsRev` and performs a single `instantiateListClosedFO` once the λ-prefix ends. -/
def whnfBetaSpineFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) := sorry

/-- Delayed-substitution io-grade application spine inference: skips `.never`
binders with zero intermediate `instantiate1` or argument checks. -/
def inferIOAppSpineFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) := sorry

/-- Telescope-batched io-grade `∀` sort inference (zero intermediate `instantiate1`). -/
def inferIOForallTeleFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    SilentM md Level := sorry

/-- Telescope-batched io-grade `λ` inference: zero domain `abstract1` calls and
one bulk `abstractRangeFO` on the leaf body type. -/
def inferIOLamTeleFinal : Nat → FinalEnv md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md) := sorry

/-- Telescope-batched definitional equality for consecutive `∀` or `λ` binders
(one bulk `instantiateListClosedFO` per domain and body). -/
def defeqTeleFinal : Nat → FinalEnv md → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool := sorry

/-- `.pass` wrapper preserving `iotaCertsFinal` signature over `iotaCertsSpineFinal`. -/
def iotaCertsFinal (fuel : Nat) (ctx : FinalEnv md) (depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool := sorry

/-- First-order left-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFinal._mutual`). -/
def defeqEtaLFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool := sorry

/-- First-order right-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFinal._mutual`). -/
def defeqEtaRFinal : Nat → FinalEnv md → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool := sorry

/-- First-order full-grade type inference (`inferBody` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. Lives in its own compact 4-function
`mutual` block outside `reduceNatFinal._mutual`. -/
def inferFinal : Nat → FinalEnv md → Nat → Expr md → SilentM md (Expr md) := sorry

/-- Delayed-substitution full-grade application spine inference. -/
def inferAppSpineFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) := sorry

/-- Telescope-batched full-grade `∀` sort inference. -/
def inferForallTeleFinal : Nat → FinalEnv md → Nat → Expr md → List (Expr md) →
    SilentM md Level := sorry

/-- Telescope-batched full-grade `λ` inference: validates every domain sort,
performs zero domain `abstract1` calls, and runs one bulk `abstractRangeFO` on
the leaf body type. -/
def inferLamTeleFinal : Nat → FinalEnv md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md) := sorry

/-- First-order annotation pass with O(1) pre-annotated let-free zero-walk
skip, guarded `SubstFast`, and closed-subterm `depth := 0` rebasing. Standalone
`.peel` recursion outside `reduceNatFinal._mutual`. -/
def annotateFinal : Nat → FinalEnv md → Bool → Nat → Expr md → SilentM md (Expr md) := sorry

/-- `.pass` wrapper: ensure `e` head-normalizes to a sort. -/
def ensureSortFinal (fuel : Nat) (ctx : FinalEnv md) (depth : Nat)
    (e : Expr md) : SilentM md Level := sorry

/-- `.pass` wrapper: top-level definitional equality (`pi := true`). -/
def isDefEqFinal (fuel : Nat) (ctx : FinalEnv md) (depth : Nat)
    (a b : Expr md) : SilentM md Bool := sorry

end Ix.Kernel
