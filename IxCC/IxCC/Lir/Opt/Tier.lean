import IxCC.Lir.Opt.Driver

/-!
# Local-optimisation tiers (`Lir.Opt.optimizeFuncTier`, report only)

`optimizeFuncWithPlan` tries a function's full local pipeline first, then the full pipeline with the
conditional terminators the validator refused left as written, and keeps a weaker candidate
(pure LICM, GVN alone, unreachable-block pruning, or nothing) when the validator rejects the
stronger one. `optimizeFuncTier` makes the same choices and also says which tier it kept and,
for each stronger tier, whether the validator rejected it or it was not tried because its
candidate coincided with another one (`optimizeFuncTier_eq`). The traced optimiser records these
as it goes (`Lir.Opt.runTracedReport`); nothing here is consulted by any check.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Func)

/-- The candidate `optimizeFuncWithPlan` keeps for a function. -/
inductive LocalTier where
  /-- Not attempted (`isTrivialStub` or more than `maxLocalOptBlocks` blocks). -/
  | skipped
  /-- The full pipeline leaves the function as it is. -/
  | unchanged
  /-- The full pipeline's result is accepted. -/
  | full
  /-- The full pipeline rerun with its refused conditional terminators left as written is
  accepted (`repairFullWithPlan`). -/
  | fullKeep
  /-- Fallback: GVN with pure LICM (no bounds-check versioning or guard hoisting). -/
  | pureLicm
  /-- Fallback: GVN alone. -/
  | gvnOnly
  /-- Fallback: only unreachable blocks are pruned. -/
  | prune
  /-- Every candidate is rejected; the function is kept unoptimised. -/
  | rejected
  deriving DecidableEq, Repr

def LocalTier.text : LocalTier → String
  | .skipped => "skipped" | .unchanged => "unchanged" | .full => "full" | .fullKeep => "full-keep"
  | .pureLicm => "pure-licm" | .gvnOnly => "gvn-only" | .prune => "prune" | .rejected => "none"

/-- Whether the validator rejected the full pipeline's result. -/
def LocalTier.isFallback : LocalTier → Bool
  | .pureLicm | .gvnOnly | .prune | .rejected => true
  | _ => false

/-- A stronger tier than the one kept, and why it was not kept. -/
inductive TierAttempt where
  /-- The validator rejected the tier's candidate. -/
  | rejected (t : LocalTier)
  /-- Not tried: the tier's candidate equals a stronger candidate or the input function. -/
  | same (t : LocalTier)
  deriving DecidableEq, Repr

def TierAttempt.text : TierAttempt → String
  | .rejected t => s!"{t.text} rejected"
  | .same t => s!"{t.text} not tried (same candidate)"

/-- `optimizeFuncWithPlan F` with the tier it keeps and the stronger tiers it passed over. -/
def optimizeFuncTier (F : Func) (sums : Array (Option CallSummary) := #[]) :
    Func × Option FuncPlan × LocalTier × List TierAttempt :=
  let F1 := gvnFunc F (sums := sums)
  let F2 := hoistInvariantLoadsFunc (licmFunc F1)
  let F3 := gvnFunc F2 (sums := sums)
  let G := hoistLargeConstsFunc F3
  let prune (tried : List TierAttempt) : Func × Option FuncPlan × LocalTier × List TierAttempt :=
    let r := pruneFuncWithPlan F sums
    (r.1, r.2, if r.2.isSome then .prune else .rejected, tried)
  let gvnTried : TierAttempt := if F1 != F then .rejected .gvnOnly else .same .gvnOnly
  if G == F then (F, none, .unchanged, [])
  else
    let plG := inferFuncPlan F G sums
    if checkFuncWithPlan F G plG sums then (G, some plG, .full, [])
    else match repairFullWithPlan F sums repairRounds [] G plG with
    | some (Gk, plK) => (Gk, some plK, .fullKeep, [.rejected .full])
    | none =>
      let F2p := licmPureFunc F1
      let Gp := hoistLargeConstsFunc (gvnFunc F2p (sums := sums))
      if Gp != G && Gp != F && Gp != F1 then
        let plP := inferFuncPlan F Gp sums
        if checkFuncWithPlan F Gp plP sums then (Gp, some plP, .pureLicm, [.rejected .full])
        else
          let pl1 := inferFuncPlan F F1 sums
          if F1 != F && checkFuncWithPlan F F1 pl1 sums then
            (F1, some pl1, .gvnOnly, [.rejected .full, .rejected .pureLicm])
          else prune [.rejected .full, .rejected .pureLicm, gvnTried]
      else if F1 != G then
        let pl1 := inferFuncPlan F F1 sums
        if F1 != F && checkFuncWithPlan F F1 pl1 sums then
          (F1, some pl1, .gvnOnly, [.rejected .full, .same .pureLicm])
        else prune [.rejected .full, .same .pureLicm, gvnTried]
      else prune [.rejected .full, .same .pureLicm, .same .gvnOnly]

/-- `optimizeFuncTier` keeps exactly what `optimizeFuncWithPlan` keeps. -/
theorem optimizeFuncTier_eq (F : Func) (sums : Array (Option CallSummary) := #[]) :
    ((optimizeFuncTier F sums).1, (optimizeFuncTier F sums).2.1) =
      optimizeFuncWithPlan F sums := by
  unfold optimizeFuncTier optimizeFuncWithPlan
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

/-- Why the local pipeline was not attempted on `F`, if it was not. -/
def localSkipReason (F : Func) : Option String :=
  if isTrivialStub F then some "trivial stub or large parameterless initialiser"
  else if F.blocks.size > maxLocalOptBlocks then some s!"more than {maxLocalOptBlocks} blocks"
  else none

/-- One run of the local pipeline on one function, as the traced optimiser saw it. `applied`
is false when the kept candidate was then dropped by a later gate (interface, SSA or
well-formedness check, or a plan that cannot be coded within its bound). -/
structure TierEntry where
  fi : FunId
  blocks : Nat
  tier : LocalTier
  tried : List TierAttempt := []
  skip : Option String := none
  applied : Bool := false
  deriving Repr

/-- The entry for running the local pipeline on `F` (function `fi`), with the candidate and plan
it keeps under the call summaries `sums`; the candidate is `none` when the pipeline was not
attempted. -/
def tierEntry (fi : FunId) (F : Func) (sums : Array (Option CallSummary) := #[]) :
    TierEntry × Option (Func × Option FuncPlan) :=
  match localSkipReason F with
  | some why => ({ fi, blocks := F.blocks.size, tier := .skipped, skip := some why }, none)
  | none =>
      let (G, pl, t, tried) := optimizeFuncTier F sums
      ({ fi, blocks := F.blocks.size, tier := t, tried }, some (G, pl))

/-- The last entry of each function, with the number of local runs it had, by function. -/
def lastTiers (es : List TierEntry) : List (TierEntry × Nat) :=
  let m := es.foldl (init := (.leaf : Src.NatMap (TierEntry × Nat))) fun m e =>
    m.insert e.fi (e, ((m.get? e.fi).map (·.2)).getD 0 + 1)
  let top := es.foldl (fun t e => max t (e.fi + 1)) 0
  (List.range top).filterMap m.get?

/-- One line per function: the tier its last local run kept, the stronger tiers passed over and
why, or why the pipeline was not attempted. -/
def TierEntry.line (e : TierEntry) (runs : Nat) : String :=
  let head := s!"lir.opt tier: f{e.fi} ({e.blocks} blocks, {runs} local run(s)): "
  match e.skip with
  | some why => head ++ s!"skipped: {why}"
  | none =>
      let tried := if e.tried.isEmpty then "" else
        "; " ++ ", ".intercalate (e.tried.map TierAttempt.text)
      let dropped := if e.applied || e.tier == .unchanged || e.tier == .rejected then ""
        else "; dropped by a later gate"
      head ++ s!"keeps {e.tier.text}{tried}{dropped}"

/-- Diagnostic text of a tier report: a summary line, then a line for every function whose last
local run did not keep the full tier (all functions when `all`). -/
def renderTierReport (es : List TierEntry) (all : Bool := false) : List String :=
  let last := lastTiers es
  let count (t : LocalTier) : Nat := last.countP (·.1.tier == t)
  let summary :=
    [LocalTier.full, .fullKeep, .unchanged, .pureLicm, .gvnOnly, .prune, .rejected, .skipped].map
      fun t => s!"{t.text} {count t}"
  let shown := last.filter fun (e, _) => all || !(e.tier == .full && e.applied)
  s!"lir.opt tiers: {last.length} function(s) ran the local pipeline: {", ".intercalate summary}; \
    {last.countP (·.1.tier.isFallback)} fall back" :: shown.map fun (e, n) => e.line n

end IxCC.Lir.Opt
