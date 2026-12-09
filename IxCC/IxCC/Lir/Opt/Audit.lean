import IxCC.Lir.Opt.Driver

/-!
# Local-optimisation tier audit (`Lir.Opt.auditLines`, report only)

`optimizeFuncWithPlan` tries a function's full local pipeline (GVN, LICM with bounds-check
versioning, GVN) first and keeps a weaker candidate (pure LICM, GVN alone, unreachable-block
pruning, or nothing) when the validator rejects the stronger one. A rejection is silent: the
program stays correct but loses that optimisation. `auditLines` makes it visible in
`ixcc compile --stats`.

The audit runs `optimizeFuncWithPlan` once more on every function of the optimised program and
names the candidate it keeps by comparing its result with each candidate. So it reports what the
local pipeline does to the program as delivered, not the history of the stages that made it: a
function whose stronger tier is rejected now was very likely rejected the same way during
`Lir.Opt.run`. Nothing here is consulted by compilation or by any check.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (Func Program)

/-- The candidate `optimizeFuncWithPlan` keeps for a function. -/
inductive LocalTier where
  /-- Not attempted (`isTrivialStub` or more than `maxLocalOptBlocks` blocks). -/
  | skipped
  /-- The full pipeline leaves the function as it is. -/
  | unchanged
  /-- The full pipeline's result is accepted. -/
  | full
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
  | .skipped => "skipped" | .unchanged => "unchanged" | .full => "full"
  | .pureLicm => "pure-licm" | .gvnOnly => "gvn-only" | .prune => "prune" | .rejected => "none"

/-- Whether the validator rejected the full pipeline's result. -/
def LocalTier.isFallback : LocalTier → Bool
  | .pureLicm | .gvnOnly | .prune | .rejected => true
  | _ => false

/-- The tier `optimizeFuncWithPlan F` keeps, identified from its result. -/
def localTier (F : Func) : LocalTier :=
  if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then .skipped
  else
    let F1 := gvnFunc F
    let G := hoistLargeConstsFunc (gvnFunc (licmFunc F1))
    if G == F then .unchanged
    else match optimizeFuncWithPlan F with
      | (_, none) => .rejected
      | (H, some _) =>
          if H == G then .full
          else if H == hoistLargeConstsFunc (gvnFunc (licmPureFunc F1)) then .pureLicm
          else if H == F1 then .gvnOnly
          else .prune

/-- `--stats` lines: how many functions keep each tier, and every function that falls back. -/
def auditLines (p : Program) : List String :=
  let tiers := (List.range p.funcs.size).filterMap fun fi =>
    (p.funcs[fi]?).map fun F => (fi, F, localTier F)
  let count (t : LocalTier) : Nat := tiers.countP (·.2.2 == t)
  let summary := [LocalTier.full, .unchanged, .pureLicm, .gvnOnly, .prune, .rejected, .skipped].map
    fun t => s!"{t.text} {count t}"
  let fallbacks := tiers.filter (·.2.2.isFallback)
  s!"lir.opt audit: {p.funcs.size} functions, local tier on the optimised program: \
    {", ".intercalate summary}; {fallbacks.length} fall back" ::
  fallbacks.map fun (fi, F, t) =>
    let named := if F.name == s!"f{fi}" || F.name.isEmpty then "" else s!" {F.name}"
    s!"lir.opt audit: f{fi}{named} ({F.blocks.size} blocks): full pipeline rejected, keeps {t.text}"

end IxCC.Lir.Opt
