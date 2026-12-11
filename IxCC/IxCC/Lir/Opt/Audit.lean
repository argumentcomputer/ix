import IxCC.Lir.Opt.Tier

/-!
# Local-optimisation tier audit (`Lir.Opt.auditLines`, report only)

`optimizeFuncWithPlan` tries a function's full local pipeline (GVN, LICM with bounds-check
versioning, GVN) first, then the same pipeline with the conditional terminators the validator
refused left as written, and keeps a weaker candidate (pure LICM, GVN alone, unreachable-block
pruning, or nothing) when the validator rejects the stronger one. A rejection is silent: the
program stays correct but loses that optimisation. `auditLines` makes it visible in
`ixcc compile --stats`.

The audit runs `optimizeFuncTier` (the same choices as `optimizeFuncWithPlan`) once more on every
function of the optimised program, so it reports what the local pipeline does to the program
as delivered, not the history of the stages that made it: a function whose stronger tier is
rejected now was very likely rejected the same way during `Lir.Opt.run`. Nothing here is consulted by compilation or by any check.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (Func Program)

/-- The tier `optimizeFuncWithPlan` keeps for `F`. -/
def localTier (F : Func) : LocalTier :=
  if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then .skipped
  else (optimizeFuncTier F).2.2.1

/-- `--stats` lines: how many functions keep each tier, and every function that falls back. -/
def auditLines (p : Program) : List String :=
  let tiers := (List.range p.funcs.size).filterMap fun fi =>
    (p.funcs[fi]?).map fun F => (fi, F, localTier F)
  let count (t : LocalTier) : Nat := tiers.countP (·.2.2 == t)
  let summary :=
    [LocalTier.full, .fullKeep, .unchanged, .pureLicm, .gvnOnly, .prune, .rejected, .skipped].map
      fun t => s!"{t.text} {count t}"
  let fallbacks := tiers.filter (·.2.2.isFallback)
  s!"lir.opt audit: {p.funcs.size} functions, local tier on the optimised program: \
    {", ".intercalate summary}; {fallbacks.length} fall back" ::
  fallbacks.map fun (fi, F, t) =>
    let named := if F.name == s!"f{fi}" || F.name.isEmpty then "" else s!" {F.name}"
    s!"lir.opt audit: f{fi}{named} ({F.blocks.size} blocks): full pipeline rejected, keeps {t.text}"

end IxCC.Lir.Opt
