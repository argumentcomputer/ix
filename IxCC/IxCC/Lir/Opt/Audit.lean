import IxCC.Lir.Opt.Tier
import IxCC.Lir.Print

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

open IxCC.Lir (Func Program Label Term Edge)

/-- Why `checkEntails` refuses an edge into a block with invariant `inv`, as text. -/
def entailsReason (srcEnv1 : Src.NatMap SymExpr) (srcDef1 : Src.NatSet)
    (tgtEnv1 : Src.NatMap SymExpr) (allFacts : List PFact) (smem : SymMem)
    (memEq0 : List MemFact) (inv : BlockInv) : String :=
  let one (part : String) (ok : Bool) : Option String := if ok then none else some part
  let short (f : Std.Format) : String := ((toString f).take 240).toString
  let parts := [
    one "memory in the invariant" inv.isMemFree,
    one "a source register the invariant needs is undefined"
      (inv.srcDef.all srcDef1.contains),
    (inv.tgtOf.find? fun (y, expr) =>
      !(expr.isTotal && expr.vars.all srcDef1.contains &&
        match tgtEnv1.get? y with
        | none => false
        | some ty => exprEquivFactsEx allFacts (expr.subst (srcLookup srcEnv1)) ty)).map
      fun (y, expr) =>
        s!"target register v{y} does not match its source expression {short (repr expr)} \
          (target value {short (repr (tgtEnv1.get? y))})",
    (inv.srcEq.find? fun (x, expr) =>
      !(expr.isTotal && srcDef1.contains x && expr.vars.all srcDef1.contains &&
        exprEquivFactsEx allFacts (srcLookup srcEnv1 x) (expr.subst (srcLookup srcEnv1)))).map
      fun (x, expr) =>
        s!"source equality v{x} = {short (repr expr)} not implied: source value \
          {short (repr (srcLookup srcEnv1 x))}, expression evaluates to \
          {short (repr (expr.subst (srcLookup srcEnv1)))}; \
          v{x} defined: {srcDef1.contains x}, expression total: {expr.isTotal}, its registers \
          defined: {expr.vars.all srcDef1.contains}",
    one "a branch fact of the invariant is not implied"
      (checkEntails srcEnv1 srcDef1 tgtEnv1 allFacts smem memEq0
        { inv with memEq := [] }),
    one "a memory fact of the invariant is not implied"
      (checkEntails srcEnv1 srcDef1 tgtEnv1 allFacts smem memEq0 inv)]
  match parts.findSome? id with
  | some p => p
  | none => "accepted"

/-- Why `checkEdge` refuses source edge `e` against target edge `e'` when the target edge goes
straight to a planned block, as text (a hop through a preheader block is reported as such). -/
def edgeReason (F G : Func) (plan : FuncPlan) (st : SegState) (facts : List PFact)
    (curL' : Label) (needCharge : Bool) (e e' : Edge) : String :=
  let pre := s!"edge b{e.target} vs b{e'.target}: "
  match F.blocks[e.target]? with
  | none => pre ++ "source target missing"
  | some fTgt =>
    match plan.findPlan e.target e'.target with
    | none => pre ++ "no plan pairs these blocks (or a preheader hop fails)"
    | some bp =>
      match G.blocks[bp.target]?, evalTgtArgs st.tgtEnv e'.args with
      | some gTgt, some tArgs =>
        if needCharge && !decide (e'.target ≤ curL') then pre ++ "back-edge charge"
        else if e.args.length != fTgt.params.length || e'.args.length != gTgt.params.length then
          pre ++ "argument count"
        else
          let sArgs := e.args.map (fun a => (argToSym (srcLookup st.srcEnv) a).norm)
          let srcEnv1 := bindNatMap st.srcEnv fTgt.params sArgs
          let srcDef1 := insertDefs st.srcDef fTgt.params
          let tgtEnv1 := bindNatMap st.tgtEnv gTgt.params tArgs
          pre ++ entailsReason srcEnv1 srcDef1 tgtEnv1 facts st.smem1 st.memEq0 bp.entryInv
      | _, _ => pre ++ "target block missing or an argument does not evaluate"

/-- Why `checkTerm` refuses a pair of conditional branches, as text. -/
def termReason (F G : Func) (plan : FuncPlan) (L L' : Label) (st : SegState) (t1 t2 : Term) :
    String :=
  match t1, t2 with
  | .br c1 w1 a1 b1 tt1 ff1, .br c2 w2 a2 b2 tt2 ff2 =>
    match evalTgtArg st.tgtEnv a2, evalTgtArg st.tgtEnv b2 with
    | some ea2, some eb2 =>
      let ea1 := (argToSym (srcLookup st.srcEnv) a1).norm
      let eb1 := (argToSym (srcLookup st.srcEnv) b1).norm
      let arm (fs : List PFact) (s t : Edge) (side : String) : Option String :=
        if checkEdge F G plan st.srcEnv st.srcDef st.tgtEnv fs st.smem1 st.memEq0 L'
            (decide (s.target ≤ L)) s t maxEdgeHops then none
        else some s!"{side} arm: {edgeReason F G plan st fs L' (decide (s.target ≤ L)) s t}"
      match checkCondRelation st.facts c1 w1 ea1 eb1 c2 w2 ea2 eb2 with
      | some false =>
        let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 true
        let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 false
        ((arm fsT tt1 tt2 "true").orElse fun _ => arm fsF ff1 ff2 "false").getD "accepted"
      | some true =>
        let fsT := addFact (addFact st.facts c1 w1 ea1 eb1 true) c2 w2 ea2 eb2 false
        let fsF := addFact (addFact st.facts c1 w1 ea1 eb1 false) c2 w2 ea2 eb2 true
        ((arm fsT tt1 ff2 "true (swapped)").orElse fun _ => arm fsF ff1 tt2 "false (swapped)").getD
          "accepted"
      | none =>
        s!"conditions not related: source `{(toString (repr ea1)).take 160}` vs target `{(toString (repr ea2)).take 160}` (split-arm path)"
    | _, _ =>
      let unbound := [a2, b2].filterMap fun a =>
        match a with
        | .v r => if (st.tgtEnv.get? r).isNone then some r else none
        | _ => none
      let planned : List Nat :=
        match plan.blocks[L]? with
        | some (some bp) => bp.entryInv.tgtOf.map (·.1)
        | _ => []
      let tgtParams : List Nat := ((G.blocks[L']?).map (·.params)).getD []
      s!"target condition operands do not evaluate: unbound {unbound.map (s!"v{·}")}; the \
        invariant binds {planned.map (s!"v{·}")}; target block parameters \
        {tgtParams.map (s!"v{·}")}; the target block defines \
        {(((G.blocks[L']?).map fun b => b.body.toList.filterMap fun s =>
            match s with | .assign r _ => some s!"v{r}" | _ => none).getD [])}"
  | _, _ => s!"terminator `{t1.text}` vs `{t2.text}`"

/-- The first call split of a block that `checkCallsAndTerm` refuses, and the part refused. -/
def callsReason (F G : Func) (plan : FuncPlan) (L L' : Label) (t1 t2 : Term) (st : SegState) :
    Nat → List CallSplit → List CallSplit → List BlockInv → String
  | _, [], [], [] =>
    if checkTerm F G plan L L' st t1 t2 then "accepted"
    else termReason F G plan L L' st t1 t2
  | i, c1 :: rest1, c2 :: rest2, inv :: invs =>
    if !(c1.fn == c2.fn && c1.rs.length == c2.rs.length) then s!"call {i}: callee or results"
    else if !checkArgsEquiv st c1.args c2.args then s!"call {i}: arguments"
    else if !checkAfterCall #[] st c1.fn c1.args c1.rs c2.rs inv then
      s!"call {i}: invariant after the call"
    else match checkSeg (funcRegBound F) inv c1.after c2.after with
      | none => s!"call {i}: statements after the call"
      | some st' => callsReason F G plan L L' t1 t2 st' (i + 1) rest1 rest2 invs
  | i, _, _, _ => s!"call {i}: call count or plan length"

/-- Why `checkBlock F G plan L bp` refuses, as text. -/
def blockReason (F G : Func) (plan : FuncPlan) (L : Label) (bp : BlockPlan) : String :=
  match F.blocks[L]?, G.blocks[bp.target]? with
  | some b1, some b2 =>
    if !bp.entryInv.isMemFree then "entry invariant holds memory facts"
    else
      let (seg1, calls1) := splitByCalls b1.body.toList
      let (seg2, calls2) := splitByCalls b2.body.toList
      match checkSeg (funcRegBound F) bp.entryInv seg1 seg2 with
      | none => "statements before the first call"
      | some st =>
        callsReason F G plan L bp.target b1.term b2.term st 0 calls1 calls2 bp.afterCalls
  | _, _ => "missing block"

/-- The first part of `checkFuncWithPlan F G plan` that fails, as text. -/
def rejectReason (F G : Func) (plan : FuncPlan) : String :=
  if !(G.params == F.params && G.results == F.results && G.conv == F.conv) then "interface"
  else if plan.blocks.size != F.blocks.size then "plan size"
  else
    let bad := (List.range F.blocks.size).filter fun L =>
      match plan.blocks[L]? with
      | some (some bp) => !checkBlock F G plan L bp
      | some none => false
      | none => true
    let lines := (bad.take 4).map fun L =>
      match plan.blocks[L]? with
      | some (some bp) => s!"block b{L} (target b{bp.target}): {blockReason F G plan L bp}"
      | _ => s!"block b{L}: no plan"
    if !lines.isEmpty then s!"{bad.length} block(s) refused; " ++ " | ".intercalate lines
    else
      match plan.extra.find? fun (L, bp) => !checkBlock F G plan L bp with
      | some (L, bp) => s!"versioned block b{L} (target b{bp.target}): {blockReason F G plan L bp}"
      | none =>
        if checkFuncWithPlan F G plan then "accepted" else "entry block or entry invariant"

/-- The tier `optimizeFuncWithPlan` keeps for `F`. -/
def localTier (F : Func) : LocalTier :=
  if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then .skipped
  else (optimizeFuncTier F).2.2.1

/-- At the first block `rejectReason` refuses, `plan` with every parameter of the target block
that the entry invariant leaves unbound paired with the source block's parameter at the same
position: what the checker says then names the incoming edge that cannot establish the pairing. -/
def pairUnboundParams (F G : Func) (plan : FuncPlan) : Option (Label × List Nat × FuncPlan) :=
  let bad := (List.range F.blocks.size).find? fun L =>
    match plan.blocks[L]? with
    | some (some bp) => !checkBlock F G plan L bp
    | _ => false
  bad.bind fun L =>
    match plan.blocks[L]?, F.blocks[L]? with
    | some (some bp), some fb =>
      match G.blocks[bp.target]? with
      | some gb =>
        let missing := (gb.params.zip fb.params).filter fun (gp, _) =>
          !(bp.entryInv.tgtOf.any (·.1 == gp))
        if missing.isEmpty then none
        else
          let inv := { bp.entryInv with
            tgtOf := bp.entryInv.tgtOf ++ missing.map fun (gp, fp) => (gp, SymExpr.reg fp) }
          some (L, missing.map (·.1),
            { plan with blocks := plan.blocks.set! L (some { bp with entryInv := inv }) })
      | none => none
    | _, _ => none

/-- `--stats` lines: how many functions keep each tier, the call summaries `progSums` finds, and
every function that falls back. -/
def auditLines (p : Program) : List String :=
  let tiers := (List.range p.funcs.size).filterMap fun fi =>
    (p.funcs[fi]?).map fun F => (fi, F, localTier F)
  let count (t : LocalTier) : Nat := tiers.countP (·.2.2 == t)
  let summary :=
    [LocalTier.full, .fullKeep, .unchanged, .pureLicm, .gvnOnly, .prune, .rejected, .skipped].map
      fun t => s!"{t.text} {count t}"
  let fallbacks := tiers.filter (·.2.2.isFallback)
  let sums := progSums p
  let summarised := (List.range sums.size).filterMap fun g =>
    match sums[g]? with
    | some (some s) => some s!"f{g} (odd parameters {s.odd})"
    | _ => none
  let sumLine :=
    s!"lir.opt audit: call summaries of the optimised program: {(sumCandidates p).length} \
      odd-entry dispatch(es), {summarised.length} summarised\
      {if summarised.isEmpty then "" else ": " ++ ", ".intercalate summarised}"
  s!"lir.opt audit: {p.funcs.size} functions, local tier on the optimised program: \
    {", ".intercalate summary}; {fallbacks.length} fall back" ::
  sumLine ::
  fallbacks.flatMap fun (fi, F, t) =>
    let named := if F.name == s!"f{fi}" || F.name.isEmpty then "" else s!" {F.name}"
    s!"lir.opt audit: f{fi}{named} ({F.blocks.size} blocks): full pipeline rejected, keeps {t.text}" ::
    let G := hoistLargeConstsFunc (gvnFunc (licmFunc (gvnFunc F)))
    let F1 := gvnFunc F
    let plG := inferFuncPlan F G
    let paired := match pairUnboundParams F G plG with
      | some (L, gps, pl') =>
        [s!"lir.opt audit: f{fi} full candidate with b{L}'s unbound target parameters \
          {gps.map (s!"v{·}")} paired: {rejectReason F G pl'}"]
      | none => []
    s!"lir.opt audit: f{fi} full candidate: {rejectReason F G plG}" ::
    s!"lir.opt audit: f{fi} gvn-only candidate: {rejectReason F F1 (inferFuncPlan F F1)}" ::
    paired

end IxCC.Lir.Opt
