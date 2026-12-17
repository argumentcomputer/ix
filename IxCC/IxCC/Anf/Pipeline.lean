import IxCC.Anf.Convert
import IxCC.Anf.Shrink
import IxCC.Anf.Inline
import IxCC.Anf.Specialize
import IxCC.Anf.Prune
import IxCC.Anf.Defun
import IxCC.Anf.Pipeline.PostCert

/-! # The Phase 1 middle end

`Anf.Pipeline` (Phase 1): P1, then the steps of a
certificate. `produce` follows the Phase 1 schedule

  P1 → P2⁺ → prune → (P3 → P2⁺)* → P4 → P2⁺ → (P3 → P2⁺)* → prune

(the designed order `P1 → P2 → P3 → P2 → P4 → P2 → P3 → P2`, with each inlining invocation
iterated as rounds, each round followed by a shrink, until the default
oracle has nothing left to inline or the round budget is spent), making every
heuristic choice natively; the recheck (`run`) re-runs the proved passes on
those choices (D17: P1 has no certificate; P2 reads rounds per global and two
size bounds; P3 inline rounds; P4 its decisions). `run` never searches, so it
is the function `Recheck.run` evaluates in the kernel.

`P2⁺` is a shrink step repeated while it still changes the program
(`shrinkFixpoint`): one step threads its work budget (`maxStepWork`) through
the globals in id order, so on a large program it stops before the later
globals reach their fixpoint, and what it leaves undone is what the next
inline round's oracle and P8 then see. On the arithmetic library the residue
of single steps was 704 closure alternatives, every one a known function
(a by-name thunk or a matcher alternative applied where it is bound, the
`fun h => …` branch of a `dite` returned by such a thunk, a function global
applied in place) that the shrink rules remove once they run to their
fixpoint. A program whose shrink steps reach their fixpoint gets no extra
step, so its certificate and its program are unchanged.

Pruning the globals unreachable from the roots (an addition to the designed order)
runs after the first shrink (erasure's unused helpers), inside every P3 and
P4 step (inlining and specialisation leave the originals behind: the step
drops them before the back end's work is measured, `checkReachable`, so a
round or a specialisation is taken or refused on what the roots reach, and
the steps after it neither walk nor count dead globals) and last (what the
shrink steps since have cut off). A program that still has an
`fn`, an `app` or a function-valued `glob` is not `FirstOrder`; the
Anf → Fir boundary declines it in
Phase 1 (`residual` reports what remains). -/

namespace IxCC.Anf.Pipeline

/-- One certified step. -/
inductive Step where
  | shrink (cert : Shrink.Cert)
  | inline (round : Inline.Round)
  | specialize (cert : Specialize.Cert)
  | prune
  deriving Inhabited

/-- The middle end's certificate (the oracle decisions the Phase 1 passes read,
plus optional post-P8 optimization decisions omitted for plain programs). -/
structure Cert where
  shrink : Shrink.Params := {}
  steps : List Step := []
  post : Option PostCert := none
  deriving Inhabited

/-- A step, then the size check (P2, P3 and P4 can grow the program; pruning
only removes globals). P3 and P4 leave behind the globals whose every use they
replaced, so their check is `checkReachable`: the step's result is what the
roots reach of the pass's output, and the back end's work is measured on that.
The ids a later step names are therefore those of the pruned program. -/
def Step.run (p : Shrink.Params) (s : Step) (P : Program) (cap : Nat := maxBackWork) :
    Except String Program :=
  match s with
  | .shrink c =>
    -- one round count per global id
    if c.length ≤ P.size then Shrink.run p c P >>= fun Q => checkGlobalNodes Q cap
    else .error "shrink: the certificate lists more globals than the program has"
  | .inline r =>
    -- a round lists each caller once, so no more callers than the program has globals
    if r.length ≤ P.size then Inline.round P r >>= fun x => checkReachable x.1 cap
    else .error "inline: a round lists more callers than the program has globals"
  | .specialize c => Specialize.run c P >>= fun Q => checkReachable Q cap
  | .prune => pure (Prune.run P)

def Step.name : Step → String
  | .shrink _ => "P2"
  | .inline _ => "P3"
  | .specialize _ => "P4"
  | .prune => "prune"

/-- Refuse a Lam program holding a global over `maxLamNodes` or deeper than
`maxLamDepth` (both counted over worklists with an early exit), before ANF
conversion recurses over it. -/
def checkLamNodes (L : Lam.Program) : Except String Lam.Program :=
  if L.globalList.all fun (_, gl) => lamNodesUpTo maxLamNodes gl.body ≤ maxLamNodes then
    if L.globalList.all fun (_, gl) => lamDepthUpTo maxLamDepth maxLamNodes gl.body ≤ maxLamDepth then .ok L
    else .error "middle end: a Lam global exceeds the depth budget"
  else .error "middle end: a Lam global exceeds the node budget"

/-- The recheck: the Lam size check, P1 and the size check, then the
certificate's steps. -/
def run (cert : Cert) (L : Lam.Program) (cap : Nat := maxBackWork) : Except String Program := do
  let P ← checkLamNodes L >>= convert >>= fun Q => checkGlobalNodes Q cap
  cert.steps.foldlM (fun P s => s.run cert.shrink P cap) P

structure Budgets where
  shrink : Shrink.Budgets := {}
  inline : Inline.Budgets := {}
  spec : Specialize.Budgets := {}
  /-- Retry an inline round the re-run refuses, without the callers whose
  walk it refuses alone (`produce`). Producer only. -/
  retryInline : Bool := true
  /-- With `retryInline`: when the re-run refuses the default oracle's round
  even after the retry, take the part of it that removes closures instead
  (`closurePart`, `Inline.produceClosureRound`: per caller, the callees it
  passes a known closure to). Like the retry it gives the steps after it a
  larger program, which may fail a budget checked later, so the run without
  the retry (`withRetryFallback`) takes neither. Producer only. -/
  closureRound : Bool := true
  deriving Inhabited

/-- What `produce` did: the certificate, the program after each step (for
the differential tests) and the shrink rule counts. -/
structure Trace where
  cert : Cert
  stages : List (String × Program)
  fires : Walk.Fires
  /-- When `firstOrder P = false`, the producer's post-P8 output matching
  `cert.post` (untrusted producer metadata; never recorded in `Cert`). -/
  postOut : Option Program := none

/-- The most steps a certificate may hold (the cap `Recheck.checkMidCert`
applies to every certificate's middle end). -/
def maxSteps : Nat := 64

/-- Count non-`tick` nodes of `todo`, stopping as soon as the count passes `cap`. -/
private def countNonTickUpTo (cap : Nat) : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    if acc > cap then acc
    else
      match e with
      | .bind _ b body =>
        match b with
        | .fn _ fb => countNonTickUpTo cap fuel (fb :: body :: todo) (acc + 2)
        | .con _ as | .prim _ as | .call _ as | .app _ as =>
          countNonTickUpTo cap fuel (body :: todo) (acc + as.length + 2)
        | .atom _ | .glob _ | .proj .. => countNonTickUpTo cap fuel (body :: todo) (acc + 2)
      | .join _ _ b body => countNonTickUpTo cap fuel (b :: body :: todo) (acc + 1)
      | .jump _ as => countNonTickUpTo cap fuel todo (acc + as.length + 1)
      | .case _ alts d => countNonTickUpTo cap fuel (alts.map Alt.body ++ d.toList ++ todo) (acc + 1)
      | .ret _ | .trap => countNonTickUpTo cap fuel todo (acc + 1)
      | .tick body => countNonTickUpTo cap fuel (body :: todo) acc

private def nonTickNodesLe (e : Exp) (cap : Nat) : Bool :=
  countNonTickUpTo cap (maxGlobalNodes + 2) [e] 0 ≤ cap

/-- Total call-site count per global across `P`. -/
private def callSiteCounts (P : Program) : Src.NatMap Nat :=
  P.globalList.foldl (fun m (_, gd) =>
    gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) m) .leaf

/-- Post-P5 inline oracle: inlines non-recursive, non-dispatcher callees that are
single-call-site helpers (≤ 512 nodes, zero code duplication) or small bodies
ignoring `tick` inflation (≤ 160 non-tick nodes). -/
private def producePostExtraRound (P : Program) (B : Inline.Budgets) : Inline.Round :=
  let recs := Inline.directRecursive P
  let counts := callSiteCounts P
  let inl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Inline.isNoInlineKey B.noInline gd.key &&
        !Walk.isDispatchKey gd.key &&
        !recs.contains g &&
        ((gd.ps.isEmpty && (Inline.hasFnOrApp gd.body || (!Inline.hasArrAlloc gd.body && nonTickNodesLe gd.body 16))) ||
          (!gd.ps.isEmpty && (nonTickNodesLe gd.body 160 ||
            (counts.getD g 0 == 1 && gd.body.nodesLe 512 && !P.roots.contains g))) ||
          (match gd.key with
           | .byName .. | .wrapper .. => true
           | _ => false))
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if Walk.isDispatchKey gd.key then none
    else
      let sites : Src.NatSet := gd.body.sites.foldl (fun s g => s.insert g) .leaf
      let refs := (gd.body.refs.foldl (init := ((.leaf : Src.NatSet), ([] : List GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && (match P.global? g with
          | some gd' =>
            inl.getD g false && Inline.inlineAllowedFor B gd.key gd'.key &&
              (gd'.ps.isEmpty || sites.contains g)
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Inline.maxCertCallees)

/-- Keep only the callees in `r` whose body has at most `cap` nodes (wrappers,
identities like `Fin.val`/`BitVec.toFin`, `Nat.decLe`, etc.). -/
private def trimSmallCallees (P : Program) (cap : Nat) (r : Inline.Round) : Inline.Round :=
  r.filterMap fun (f, cs) =>
    let cs' := cs.filter fun g =>
      match P.global? g with
      | some gd => gd.body.nodesLe cap
      | none => false
    if cs'.isEmpty then none else some (f, cs')

/-- The measures `Step.run`'s check of an inline round takes of each global of `P`
(ids `0 … P.size - 1`), so that a round with one caller is checked by measuring only the
caller's new body. -/
private structure InlineBase where
  /-- `body.nodesUpTo maxProgramNodes`: `Inline.round`'s and `checkSizes`' node count. -/
  nodes : Array Nat
  total : Nat
  /-- The global is within `checkSizes`' per-global node and depth budgets. -/
  fits : Array Bool
  unfit : Nat
  /-- The global's term of `backWork`. -/
  work : Array Nat
  refs : Array (List GlobalId)
  refTotal : Nat
  present : Array Bool

private def bodyNodes (e : Exp) : Nat := e.nodesUpTo maxProgramNodes

private def bodyFits (e : Exp) : Bool :=
  e.nodesLe maxGlobalNodes && decide (e.depthUpTo maxDepth maxGlobalNodes ≤ maxDepth)

/-- `backWork`'s term for one global, `nctors` the length of the constructor table. -/
private def bodyWork (nctors : Nat) (e : Exp) : Nat :=
  let n := e.nodesUpTo maxGlobalNodes
  n * n + (n + Exp.caseWorkGo (n + 1) [e] 0) * (nctors + 1)

private def InlineBase.ofProgram (P : Program) : InlineBase :=
  let gs := (List.range P.size).toArray.map P.global?
  let k := P.ctors.length
  let nodes := gs.map fun g? => match g? with | some gd => bodyNodes gd.body | none => 0
  let fits := gs.map fun g? => match g? with | some gd => bodyFits gd.body | none => true
  { nodes, total := nodes.foldl (· + ·) 0, fits, unfit := (fits.filter (!·)).size,
    work := gs.map fun g? => match g? with | some gd => bodyWork k gd.body | none => 0
    refs := gs.map fun g? => match g? with | some gd => gd.body.refs | none => []
    refTotal := gs.foldl (fun n g? => n + match g? with | some gd => gd.body.refs.length | none => 0) 0
    present := gs.map (·.isSome) }

/-- `backWork` of `Prune.run` of the program whose globals are those of `b`, with global `f`'s
refs and work replaced by `fRefs` and `fWork`: the work of the globals the roots reach. -/
private def InlineBase.reachedWork (b : InlineBase) (roots : List GlobalId) (f : GlobalId)
    (fRefs : List GlobalId) (fWork : Nat) : Nat := Id.run do
  let n := b.present.size
  let mut seen : Array Bool := Array.replicate n false
  let mut todo : Array GlobalId := roots.toArray
  let mut acc := 0
  -- every iteration pops one entry, and at most the roots and each global's refs once are
  -- ever pushed
  for _ in [0:roots.length + b.refTotal + fRefs.length + 1] do
    let some g := todo.back? | break
    todo := todo.pop
    if g < n && b.present[g]! && !seen[g]! then
      seen := seen.set! g true
      let (rs, w) := if g == f then (fRefs, fWork) else (b.refs[g]!, b.work[g]!)
      acc := acc + w
      for r in rs do todo := todo.push r
  return acc

/-- `(Step.run p (.inline [(f, cs)]) P).isOk` (`Inline.round`, then `checkReachable`), from
`b = InlineBase.ofProgram P` and a walk of `f` alone: the round walks only `f`, so every other
global keeps its body and its measures in `b`, and pruning renames references without
changing any global's nodes, depth or `case`s. -/
private def InlineBase.stepOk (b : InlineBase) (P : Program) (e : GlobalId × List GlobalId) :
    Bool :=
  let (f, cs) := e
  if P.size < 1 then false
  else
    let walked : Option (Option (Exp × Nat)) :=
      match cs, P.global? f with
      | _ :: _, some gd =>
        if f < P.size then
          match ((Walk.global { prog := P, inline := cs } gd).run {}) with
          | .ok (gd', fi) => some (some (gd'.body, fi.work))
          | .error _ => none
        else some none
      | _, _ => some none
    match walked with
    | none => false
    | some none =>
      decide (b.total ≤ maxProgramNodes) && b.unfit == 0 &&
        decide (b.reachedWork P.roots P.size [] 0 ≤ maxBackWork)
    | some (some (body, work)) =>
      let total := b.total - b.nodes[f]! + bodyNodes body
      let unfit := b.unfit - (if b.fits[f]! then 0 else 1) + (if bodyFits body then 0 else 1)
      decide (total ≤ maxProgramNodes) && decide (work ≤ maxStepWork) && unfit == 0 &&
        decide (b.reachedWork P.roots f body.refs (bodyWork P.ctors.length body) ≤ maxBackWork)

/-- `xs.filter p`, each `p x` evaluated on a task of its own (the verdicts read back in
order, so the result is `xs.filter p`). -/
private def parFilter {α : Type} (p : α → Bool) (xs : List α) : List α :=
  ((xs.map fun x => (x, Task.spawn fun _ => p x)).filter fun (_, t) => t.get).map (·.1)

/-- `xs.filterMap f`, each `f x` evaluated on a task of its own (read back in order, so the
result is `xs.filterMap f`). -/
private def parFilterMap {α β : Type} (f : α → Option β) (xs : List α) : List β :=
  (xs.map fun x => Task.spawn fun _ => f x).filterMap Task.get

/-- Halve `r` until `run` accepts a non-empty prefix (each element of `r` is assumed
individually accepted when called from `fitCandidate`, so a size-1 prefix succeeds). -/
private def fitPrefix (run : Inline.Round → Except String Program) :
    Nat → Inline.Round → Option (Inline.Round × Program)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, r =>
    match run r with
    | .ok P3 => some (r, P3)
    | .error _ =>
      let k := r.length / 2
      if k == 0 then none else fitPrefix run fuel (r.take k)

private def fitCandidate (run : Inline.Round → Except String Program)
    (ok1 : GlobalId × List GlobalId → Bool) (r : Inline.Round) :
    Option (Inline.Round × Program) :=
  if r.isEmpty then none
  else match run r with
    | .ok P3 => some (r, P3)
    | .error _ =>
      let solo := parFilter ok1 r
      if solo.isEmpty then none
      else fitPrefix run (solo.length + 1) solo

/-- Halve a single caller's callee list until `run [(f, cs)]` accepts a non-empty prefix. -/
private def fitCalleePrefix (ok1 : GlobalId × List GlobalId → Bool) (f : GlobalId) :
    Nat → List GlobalId → Option (List GlobalId)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, cs =>
    if ok1 (f, cs) then some cs
    else
      let k := cs.length / 2
      if k == 0 then none else fitCalleePrefix ok1 f fuel (cs.take k)

/-- Salvage a caller `(f, cs)` that exceeded a single-walk budget (`maxCopy` / `maxWalkWork`)
when inlining all `cs` at once, by keeping a fitting prefix of individually-accepted callees
ordered smallest-first (so tiny `byName`/wrapper thunks inline before large helpers inflate depth). -/
private def fitCaller (P : Program) (ok1 : GlobalId × List GlobalId → Bool)
    (e : GlobalId × List GlobalId) : Option (GlobalId × List GlobalId) :=
  if ok1 e then some e
  else
    let (f, cs) := e
    if cs.length ≤ 1 then none
    else
      let costOf (c : GlobalId) : Nat :=
        match P.global? c with
        | some gd =>
          let n := gd.body.nodesUpTo 1024
          match gd.key with
          | .byName .. | .wrapper .. => n
          | _ => 2000 + n
        | none => 4000
      let csOrdered := (cs.toArray.qsort fun a b => costOf a < costOf b).toList
      let csSolo := parFilter (fun c => ok1 (f, [c])) csOrdered
      if csSolo.isEmpty then none
      else (fitCalleePrefix ok1 f (csSolo.length + 1) csSolo).map (f, ·)

/-- Fit an inline round into the re-run's budgets (`Step.run` or `PostStep.run`).
Preserves the original behavior identically whenever the full round `r` or its
individually-accepted subset `solo` succeeds as a whole. Only when both fail
(e.g. combined `backWork` overflows before shrink), tries restricting to small
callees (≤ 48 nodes, so wrappers, `Fin.val`, `BitVec.toFin`, and `Nat.decLe`
still inline into large callers and fold `natAdd + natBle → natBlt`), then
falls back to halving `solo` to fit within the whole-program budget. `ok1 e` is
`(run [e]).isOk`, possibly computed without running the whole round. -/
private def fitInlineRound (P : Program) (run : Inline.Round → Except String Program)
    (ok1 : GlobalId × List GlobalId → Bool) (r : Inline.Round) : Option (Inline.Round × Program) :=
  match run r with
  | .ok P3 => some (r, P3)
  | .error _ =>
    let solo := parFilterMap (fitCaller P ok1) r
    let wholeSolo :=
      if solo.isEmpty then none
      else (run solo).toOption.map (solo, ·)
    wholeSolo.orElse fun _ =>
      (fitCandidate run ok1 (trimSmallCallees P 48 r)).orElse fun _ =>
        if solo.isEmpty then none else fitPrefix run (solo.length + 1) solo

/-- Halve a specialization decision list until `run` accepts a non-empty prefix. -/
private def fitSpecPrefix (run : List Specialize.Decision → Except String (Program × Program)) :
    Nat → List Specialize.Decision → Option (List Specialize.Decision × Program × Program)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, ds =>
    match run ds with
    | .ok res => some (ds, res)
    | .error _ =>
      let k := ds.length / 2
      if k == 0 then none else fitSpecPrefix run fuel (ds.take k)

/-- Fit a specialization batch into `Specialize.run` + `checkReachable` budgets.
Preserves exact behavior when the full batch succeeds; when it overflows a work
or back-end budget, drops individually-failing decisions and halves to a fitting
prefix instead of aborting specialization entirely. -/
private def fitSpec (P : Program) (sc : Specialize.Cert) :
    Option (Specialize.Cert × Program × Program) :=
  let runDs (ds : List Specialize.Decision) : Except String (Program × Program) := do
    let S ← Specialize.run { sc with decisions := ds } P
    let allKeys := S.globalList.map (·.2.key)
    if allKeys.length != allKeys.eraseDups.length then
      throw "specialize: duplicate global keys"
    let P4 ← checkReachable S
    return (S, P4)
  match runDs sc.decisions with
  | .ok (S, P4) => some (sc, S, P4)
  | .error _ =>
    let solo := sc.decisions.filter fun d =>
      match runDs [d] with
      | .ok (S, _) => S.size > P.size
      | .error _ => false
    if solo.isEmpty then none
    else
      match fitSpecPrefix runDs (solo.length + 1) solo with
      | some (ds', S, P4) => some ({ sc with decisions := ds' }, S, P4)
      | none => none

private def refinePostExtraLoop (B : Budgets) :
    Nat → Program → List PostStep → Program × List PostStep
  | 0, P, revSteps => (P, revSteps)
  | rem + 1, P, revSteps =>
    if revSteps.length + 3 > maxPostSteps then (P, revSteps)
    else
      let r := producePostExtraRound P B.inline
      if r.isEmpty || !Inline.checkCert r then (P, revSteps)
      else
        let res := fitInlineRound P (fun rnd => PostStep.run B.shrink.params (.inline rnd) P)
          (fun e => (PostStep.run B.shrink.params (.inline [e]) P).isOk) r
        match res with
        | none => (P, revSteps)
        | some (r', P3) =>
          if !Inline.checkCert r' then (P, revSteps) else
          let steps1 := PostStep.inline r' :: revSteps
          let (P2, steps2) :=
            match Shrink.produce B.shrink P3 with
            | .ok (c, P2', _) =>
              if c.any (· > 0) && c.length ≤ P3.size && Shrink.checkCert c then
                match checkGlobalNodes P2' with
                | .ok P2'' => (P2'', PostStep.shrink c :: steps1)
                | .error _ => (P3, steps1)
              else (P3, steps1)
            | .error _ => (P3, steps1)
          let (P4, steps3) :=
            if steps2.length + 1 ≤ maxPostSteps then
              let Pp := Prune.run P2
              if Pp.size < P2.size then (Pp, PostStep.prune :: steps2) else (P2, steps2)
            else (P2, steps2)
          refinePostExtraLoop B rem P4 steps3

/-- Follow `producePostBy` with up to 4 rounds of post-P5 single-use / tick-free
inlining + shrink + prune, keeping the original `(pc, Qout)` if any budget check fails. -/
private def refinePostExtra (B : Budgets) (pc : PostCert) (Qout : Program) : PostCert × Program :=
  let (Q', revSteps) := refinePostExtraLoop B 4 Qout pc.steps.reverse
  let pc' : PostCert := { pc with steps := revSteps.reverse }
  if checkPostCert pc' && firstOrder Q' then
    match checkGlobalNodes Q' with
    | .ok Q'' => (pc', Q'')
    | .error _ => (pc, Qout)
  else (pc, Qout)

/-- A shrink step repeated while it still changes the program (`P2⁺` in the
module note): each repetition is an ordinary certificate step, taken while the
certificate keeps `reserve` steps (this one included) for what follows, and
only if the re-run's program check (`checkGlobalNodes`) accepts its result; it
stops at the first step in which no global's rounds fire. Producer only (the
re-run replays each step as any other `shrink` step); structural on `fuel`, with
no map. -/
def shrinkFixpoint (B : Budgets) (reserve : Nat) :
    Nat → Program → Array Step → Array (String × Program) → Walk.Fires →
      (cap : Nat := maxBackWork) →
      Program × Array Step × Array (String × Program) × Walk.Fires
  | 0, P, steps, stages, fires, _ => (P, steps, stages, fires)
  | fuel + 1, P, steps, stages, fires, cap =>
    if steps.size + reserve > maxSteps then (P, steps, stages, fires)
    else
      match Shrink.produce B.shrink P with
      | .error _ => (P, steps, stages, fires)
      | .ok (c, P2, f) =>
        if c.all (· == 0) then (P, steps, stages, fires)
        else
          match checkGlobalNodes P2 cap with
          | .error _ => (P, steps, stages, fires)
          | .ok P2 =>
            shrinkFixpoint B reserve fuel P2 (steps.push (.shrink c)) (stages.push ("P2", P2))
              (fires.add f) cap

/-- An inline round through the re-run's own step (`Step.run`), and the
program it makes; a round the re-run refuses is retried once without the
callers whose walk the re-run refuses alone (each caller's walk is independent
of the others': at most one re-run per caller and one of the rest), when
`Budgets.retryInline`. -/
def takeRound (B : Budgets) (P : Program) (r : Inline.Round) : Option (Inline.Round × Program) :=
  match Step.run B.shrink.params (.inline r) P with
  | .ok P3 => some (r, P3)
  | .error _ =>
    if !B.retryInline then none else
    let base := InlineBase.ofProgram P
    fitInlineRound P (fun rnd => Step.run B.shrink.params (.inline rnd) P) (base.stepOk P) r

/-- The part of round `r` that removes closures: per caller, the callees of `r`
that the closure round `rc` lists for it (`Inline.produceClosureRound`), in
`rc`'s order. -/
def closurePart (r rc : Inline.Round) : Inline.Round :=
  let m := Inline.calleeMap r
  rc.filterMap fun (f, cs) =>
    let ok := (m.get? f).getD []
    let cs := cs.filter (ok.contains ·)
    if cs.isEmpty then none else some (f, cs)

/-- Producer-only helper: collect one-step `.recStar` unfoldings into non-self
callers where unfolding + shrinking strictly reduces the caller's calls to those
`.recStar` globals (e.g. non-recursive sparse `casesOn` matches whose inductive
hypothesis thunk becomes dead after beta-reduction). Genuinely recursive callers
and callers whose shrink hits a budget are left untouched. -/
private def recStarUnfoldRound (B : Budgets) (P : Program) : Inline.Round :=
  let recStars : Src.NatSet :=
    P.globalList.foldl (init := Src.NatSet.ofList []) fun s (g, gd) =>
      match gd.key with | .recStar .. => Src.NatSet.insert s g | _ => s
  if recStars.toList.isEmpty then []
  else
    P.globalList.filterMap fun (f, gd) =>
      let cs := (gd.body.sites.foldl (init := (Src.NatSet.ofList [], ([] : List GlobalId)))
        fun (seen, acc) g =>
          if g != f && recStars.contains g && !seen.contains g then
            match P.global? g with
            | some gd' =>
              if Inline.inlineAllowedFor B.inline gd.key gd'.key then
                (Src.NatSet.insert seen g, g :: acc)
              else (seen, acc)
            | none => (seen, acc)
          else (seen, acc)).2.reverse.take Inline.maxCertCallees
      if cs.isEmpty then none
      else
        let beforeSites := (gd.body.sites.filter (cs.contains ·)).length
        match Inline.round P [(f, cs)] with
        | .error _ => none
        | .ok (p1, _) =>
          match p1.global? f with
          | none => none
          | some gd1 =>
            let (gd2, _, _) :=
              Shrink.fixpointChecked p1 B.shrink.params gd1 B.shrink.rounds 0 0
            let afterSites := (gd2.body.sites.filter (cs.contains ·)).length
            if afterSites < beforeSites then some (f, cs) else none

/-- The Phase 1 schedule with the default oracles, within what the re-run
accepts: P1 and every shrink step are followed by the re-run's size, depth
and back-end work check (`checkGlobalNodes`), and a program that fails it is
refused here, with the re-run's message, before the back end runs; an inline
round or a specialisation is taken through the re-run's own step
(`Step.run`: the pass, then `checkReachable`, which measures the back end's
work on the globals the roots still reach and keeps only those), and one it
refuses (a walk, step or program past its budgets)
is not taken: a refused round is retried once without the callers whose walk
the re-run refuses alone (`Budgets.retryInline`, `takeRound`); if it is still
refused, the part of it that removes closures is taken instead, through the
same retry and in the run with the retry only (`closurePart`: the callees each
caller passes a known closure to, `Budgets.closureRound`), and the phase's
rounds end when that is refused or empty too. Each phase after the first
begins with a specialisation, recorded only when the re-run accepts it and it
adds a global; from the third phase on, a phase that records neither a
specialisation nor a round ends the phases. Non-recursive closure callees are
left to the inline rounds while those rounds work: the first specialisation
takes none (`Specialize.Budgets.allowNonRecClosure`) and later ones only
callees over `Inline.Budgets.size` nodes, unless the preceding phase's rounds
ended on a round the re-run refused, when the callees that round would have
inlined are still there and the specialisation takes them as well. A round or
specialisation is only begun while the certificate has room
for its two steps and the final prune (`maxSteps`). Every shrink step is
repeated while it still changes the program (`shrinkFixpoint`), so the next
inline round's oracle, the specialiser and P8 see each global at its shrink
fixpoint whatever the step's work budget left undone. Where the re-run would
accept every step anyway, none of these checks changes a choice. -/
def produceOnce (B : Budgets := {}) (L : Lam.Program) : Except String Trace := do
  let p1 ← checkLamNodes L >>= convert >>= checkGlobalNodes
  let mut P := p1
  let mut steps : Array Step := #[]
  let mut stages : Array (String × Program) := #[("P1", p1)]
  let mut fires : Walk.Fires := {}
  -- P2⁺, then drop what the roots never reach (erasure's wrappers and helpers)
  let (c, P2, f) ← Shrink.produce B.shrink P
  P ← checkGlobalNodes P2; fires := fires.add f
  steps := steps.push (.shrink c); stages := stages.push ("P2", P)
  (P, steps, stages, fires) := shrinkFixpoint B 3 maxSteps P steps stages fires
  P := Prune.run P
  steps := steps.push .prune; stages := stages.push ("prune", P)
  -- whether the last phase's inline rounds ended on a round the re-run refused
  let mut refused := false
  for phase in [0:6] do
    let mut progressed := false
    if phase > 0 then
      -- P4, then P2
      if steps.size + 3 > maxSteps then break
      let specBud : Specialize.Budgets :=
        if phase == 1 then
          if refused then B.spec else { B.spec with allowNonRecClosure := false }
        else
          { B.spec with
            minNonRecClosureNodes :=
              if refused then B.spec.minNonRecClosureNodes
              else max B.spec.minNonRecClosureNodes B.inline.size
            maxNonRecClosureNodes :=
              if B.spec.maxNonRecClosureNodes == 0 then 384 else B.spec.maxNonRecClosureNodes
            maxNonRecClosureArgs :=
              if B.spec.maxNonRecClosureArgs == 0 then 3 else B.spec.maxNonRecClosureArgs
            maxNonRecClosureSites :=
              if B.spec.maxNonRecClosureSites == 0 then 2 else B.spec.maxNonRecClosureSites }
      let sc0 := Specialize.produce specBud (phase - 1) P
      -- the re-run's step (`Step.run`) in its two halves: the pass, whose
      -- output still holds the originals, so that its size says whether it
      -- added a global; then the step's check, which keeps what the roots reach
      match fitSpec P sc0 with
      | none => pure ()
      | some (sc, S, P4) =>
        if S.size == P.size then pure ()
        else
          match Shrink.produce B.shrink P4 >>= fun (c, P2, f) =>
              (checkGlobalNodes P2).map fun P2' => (c, P2', f) with
          | .ok (c, P2', f) =>
            steps := steps.push (.specialize sc); stages := stages.push ("P4", P4)
            P := P2'; fires := fires.add f
            steps := steps.push (.shrink c); stages := stages.push ("P2", P)
            (P, steps, stages, fires) := shrinkFixpoint B 2 maxSteps P steps stages fires
            progressed := true
          | .error _ => pure ()
    -- (P3, P2⁺) rounds
    refused := false
    for _ in [0:B.inline.rounds] do
      if steps.size + 3 > maxSteps then break
      let r := Inline.produce B.inline P
      if r.isEmpty then break
      -- the default oracle's round (retried without the callers the re-run
      -- refuses alone), else the part of it that removes closures: the
      -- callees each caller passes a known closure to
      let commitInline (cand : Option (Inline.Round × Program)) :
          Option (Inline.Round × Program × Shrink.Cert × Program × Walk.Fires) :=
        cand.bind fun (r', P3) =>
          match Shrink.produce B.shrink P3 >>= fun (c, P2, f) =>
              (checkGlobalNodes P2).map fun P2' => (c, P2', f) with
          | .ok (c, P2', f) => some (r', P3, c, P2', f)
          | .error _ => none
      let picked :=
        (commitInline (takeRound B P r)).orElse fun _ =>
          if !B.retryInline then none else
          let viaClosure :=
            if !B.closureRound then none else
            let rc := closurePart r (Inline.produceClosureRound B.inline P)
            if rc.isEmpty then none else commitInline (takeRound B P rc)
          viaClosure.orElse fun _ =>
            let rs256 := trimSmallCallees P 256 r
            let via256 := if rs256.isEmpty then none else commitInline (takeRound B P rs256)
            via256.orElse fun _ =>
              let rs := trimSmallCallees P 48 r
              if rs.isEmpty then none else commitInline (takeRound B P rs)
      if picked.isNone then
        refused := true
        break
      let some (r, P3, c, P2', f) := picked | break
      steps := steps.push (.inline r); stages := stages.push ("P3", P3)
      P := P2'; fires := fires.add f
      steps := steps.push (.shrink c); stages := stages.push ("P2", P)
      (P, steps, stages, fires) := shrinkFixpoint B 2 maxSteps P steps stages fires
      progressed := true
    if phase > 1 && !progressed then break
  if !firstOrder P && steps.size + 3 ≤ maxSteps then
    let rr := recStarUnfoldRound B P
    if !rr.isEmpty then
      if let some (r, P3) := takeRound B P rr then
        match Shrink.produce B.shrink P3 >>= fun (c, P2, f) =>
            (checkGlobalNodes P2).map fun P2' => (c, P2', f) with
        | .ok (c, P2', f) =>
          steps := steps.push (.inline r); stages := stages.push ("P3", P3)
          P := P2'; fires := fires.add f
          steps := steps.push (.shrink c); stages := stages.push ("P2", P)
          (P, steps, stages, fires) := shrinkFixpoint B 2 maxSteps P steps stages fires
        | .error _ => pure ()
  P := Prune.run P
  steps := steps.push .prune; stages := stages.push ("prune", P)
  let (post, postOut) : Option PostCert × Option Program :=
    if firstOrder P then (none, none)
    else match defun P with
      | .ok Q8 =>
        let postNoInline := Inline.expandNoInline B.inline Q8
        let (pc0, Qout0) := producePostBy B.shrink.params
          (fun Q => match Shrink.produce B.shrink Q with
            | .ok (c, Q', _) => .ok (c, Q')
            | .error e => .error e)
          P.size Q8 postNoInline
        let (pc, Qout) := refinePostExtra
          { B with inline := { B.inline with noInline := postNoInline } } pc0 Qout0
        (some pc, some Qout)
      | .error _ => (none, none)
  return { cert := { shrink := B.shrink.params, steps := steps.toList, post }
           stages := stages.toList, fires, postOut }

/-- Run `attempt` with the inline-round retry if `retry`, and without it when
that fails: a retried round's larger program may fail a budget checked later
(the whole program's nodes or back-end work after the next shrink step, or a
later stage), where the run without the retry would not. -/
def withRetryFallback {ε α : Type} (retry : Bool) (attempt : Bool → Except ε α) : Except ε α :=
  match attempt retry with
  | .ok a => .ok a
  | .error e =>
    if retry then
      match attempt false with
      | .ok a => .ok a
      | .error _ => .error e
    else .error e

mutual

private def hoExp (P : Program) : Exp → Nat
  | .bind _ b e => hoBind P b + hoExp P e
  | .join _ _ b e => hoExp P b + hoExp P e
  | .case _ alts d => hoAlts P alts + hoOpt P d
  | .tick e => hoExp P e
  | .jump .. | .ret _ | .trap => 0

private def hoBind (P : Program) : Bind → Nat
  | .fn _ b => 1 + hoExp P b
  | .app .. => 1
  | .glob g => if (P.arity? g).any (· > 0) then 1 else 0
  | _ => 0

private def hoAlts (P : Program) : List Alt → Nat
  | [] => 0
  | .mk _ _ b :: rest => hoExp P b + hoAlts P rest

private def hoOpt (P : Program) : Option Exp → Nat
  | none => 0
  | some e => hoExp P e

end

/-- Total residual higher-order sites (`fn`, `app`, escaping function `glob`) in a trace's
pre-P8 program, used by `produce` to prefer a tighter inline budget when aggressive inlining
causes `Shrink` to hit `maxWalkWork` and strand closures behind P8 dispatchers. -/
private def traceHoScore (tr : Trace) : Nat :=
  match tr.stages.getLast? with
  | none => 0
  | some (_, P) => P.globalList.foldl (fun acc (_, gd) => acc + hoExp P gd.body) 0

mutual

/-- Whether `e` contains a jump to join point `j` passing a variable bound to a
constructor (`.con`), with `isCon` tracking constructor-bound value variables. -/
private def hasCtorJumpTo (j : Nat) (isCon : List Bool) : Exp → Bool
  | .bind _ b e =>
    let bCon := match b with
      | .con .. => true
      | .atom (.var i) => isCon.getD i false
      | _ => false
    hasCtorJumpTo j (bCon :: isCon) e
  | .join n _ b e =>
    hasCtorJumpTo (j + 1) (List.replicate n false ++ isCon) b ||
    hasCtorJumpTo (j + 1) isCon e
  | .case _ alts d =>
    hasCtorJumpToAlts j isCon alts || hasCtorJumpToOpt j isCon d
  | .tick e => hasCtorJumpTo j isCon e
  | .jump j' [.var i] => j' == j && isCon.getD i false
  | .jump .. | .ret _ | .trap => false

private def hasCtorJumpToAlts (j : Nat) (isCon : List Bool) : List Alt → Bool
  | [] => false
  | .mk _ n b :: rest =>
    hasCtorJumpTo j (List.replicate n false ++ isCon) b ||
    hasCtorJumpToAlts j isCon rest

private def hasCtorJumpToOpt (j : Nat) (isCon : List Bool) : Option Exp → Bool
  | none => false
  | some e => hasCtorJumpTo j isCon e

/-- Count non-recursive 1-parameter join points receiving a constructor-bound argument
(e.g. small boolean/option join points kept un-inlined by `tick` inflation under a
tight `smallJoin` threshold or premature outer inlining). -/
private def ctorJoinCountExp (isCon : List Bool) : Exp → Nat
  | .bind _ b e =>
    let bCon := match b with
      | .con .. => true
      | .atom (.var i) => isCon.getD i false
      | _ => false
    ctorJoinCountBind isCon b + ctorJoinCountExp (bCon :: isCon) e
  | .join n r b e =>
    let here := if n == 1 && !r && hasCtorJumpTo 0 isCon e then 1 else 0
    here + ctorJoinCountExp (List.replicate n false ++ isCon) b + ctorJoinCountExp isCon e
  | .case _ alts d => ctorJoinCountAlts isCon alts + ctorJoinCountOpt isCon d
  | .tick e => ctorJoinCountExp isCon e
  | .jump .. | .ret _ | .trap => 0

private def ctorJoinCountBind (isCon : List Bool) : Bind → Nat
  | .fn ps b => ctorJoinCountExp (List.replicate ps.length false ++ isCon) b
  | _ => 0

private def ctorJoinCountAlts (isCon : List Bool) : List Alt → Nat
  | [] => 0
  | .mk _ n b :: rest =>
    ctorJoinCountExp (List.replicate n false ++ isCon) b +
    ctorJoinCountAlts isCon rest

private def ctorJoinCountOpt (isCon : List Bool) : Option Exp → Nat
  | none => 0
  | some e => ctorJoinCountExp isCon e

end

private def traceCtorJoinCount (tr : Trace) : Nat :=
  match tr.stages.getLast? with
  | none => 0
  | some (_, P) => P.globalList.foldl (fun acc (_, gd) =>
      acc + ctorJoinCountExp (List.replicate gd.ps.length false) gd.body) 0

/-- `produceOnce`, falling back to the run without the inline-round retry
when the run with it fails (`withRetryFallback`). On higher-order closures
(`post.isSome`), retries with `inline.size := 48` if aggressive inlining stranded
residual closures (adopting the tighter budget when it eliminates closures or
reaches first-order). Also retries with `smallJoin := Shrink.maxCertSmallJoin` (64)
when `post.isSome` or when tick-inflated constructor-passing join points remain,
adopting the wider bound (and `inline.size := 48` if premature inlining still
trapped constructor-passing joins) for first-order programs only when it stays
first-order and strictly reduces constructor-passing join points. -/
def produce (B : Budgets := {}) (L : Lam.Program) : Except String Trace := do
  let tr0 ← withRetryFallback B.retryInline fun retry => produceOnce { B with retryInline := retry } L
  let isFo (tr : Trace) : Bool :=
    match tr.stages.getLast? with
    | some (_, Q) => firstOrder Q
    | none => true
  let (B, tr) ←
    if !isFo tr0 && B.inline.size > 48 then
      let B48 : Budgets := { B with inline := { B.inline with size := 48 } }
      match withRetryFallback B48.retryInline fun retry => produceOnce { B48 with retryInline := retry } L with
      | .ok tr' =>
        let better :=
          isFo tr' ||
          (tr0.cert.post.isNone && tr'.cert.post.isSome) ||
          (tr'.cert.post.isSome && traceHoScore tr' < traceHoScore tr0) ||
          (tr0.cert.post.isNone && traceHoScore tr' < traceHoScore tr0)
        if better then pure (B48, tr')
        else pure (B, tr0)
      | .error _ => pure (B, tr0)
    else pure (B, tr0)
  let cj0 := traceCtorJoinCount tr
  if (tr.cert.post.isSome || cj0 > 0) && B.shrink.params.smallJoin < Shrink.maxCertSmallJoin then
    let B' : Budgets :=
      { B with shrink := { B.shrink with params := { B.shrink.params with smallJoin := Shrink.maxCertSmallJoin } } }
    let (tr1, cj1) :=
      match withRetryFallback B'.retryInline fun retry => produceOnce { B' with retryInline := retry } L with
      | .ok tr' =>
        let cj' := traceCtorJoinCount tr'
        if tr.cert.post.isSome || (isFo tr' && cj' < cj0) then (tr', cj')
        else (tr, cj0)
      | .error _ => (tr, cj0)
    if isFo tr1 && cj1 > 0 && B'.inline.size > 48 then
      let B48' : Budgets := { B' with inline := { B'.inline with size := 48 } }
      match withRetryFallback B48'.retryInline fun retry => produceOnce { B48' with retryInline := retry } L with
      | .ok tr2 =>
        if isFo tr2 && traceCtorJoinCount tr2 < cj1 then return tr2
        else return tr1
      | .error _ => return tr1
    else
      return tr1
  else
    return tr

/-! ## What the Anf → Fir boundary will decline -/

/-- Residual higher-order forms of a program (P8's input in Phase 2): local
closures, unknown calls and function-valued `glob`s, with the global they
occur in. -/
structure Residual where
  fns : List GlobalId := []
  apps : List GlobalId := []
  globs : List GlobalId := []
  deriving Inhabited

mutual

def countFn : Exp → Nat × Nat × List GlobalId
  | .bind _ b e =>
    let (a, c, gs) := countFnBind b
    let (a', c', gs') := countFn e
    (a + a', c + c', gs ++ gs')
  | .join _ _ b e =>
    let (a, c, gs) := countFn b
    let (a', c', gs') := countFn e
    (a + a', c + c', gs ++ gs')
  | .case _ alts d =>
    let (a, c, gs) := countFnAlts alts
    let (a', c', gs') := match d with
      | some e => countFn e
      | none => (0, 0, [])
    (a + a', c + c', gs ++ gs')
  | .tick e => countFn e
  | .jump .. | .ret _ | .trap => (0, 0, [])

def countFnBind : Bind → Nat × Nat × List GlobalId
  | .fn _ b => let (a, c, gs) := countFn b; (a + 1, c, gs)
  | .app .. => (0, 1, [])
  | .glob g => (0, 0, [g])
  | _ => (0, 0, [])

def countFnAlts : List Alt → Nat × Nat × List GlobalId
  | [] => (0, 0, [])
  | .mk _ _ b :: as =>
    let (a, c, gs) := countFn b
    let (a', c', gs') := countFnAlts as
    (a + a', c + c', gs ++ gs')

end

/-- The residual higher-order forms. -/
def residual (P : Program) : Residual :=
  P.globalList.foldl (fun r (g, gd) =>
    let (fns, apps, globs) := countFn gd.body
    let fnGlobs := globs.filter fun h => (P.arity? h).any (· > 0)
    { fns := if fns > 0 then r.fns ++ [g] else r.fns
      apps := if apps > 0 then r.apps ++ [g] else r.apps
      globs := if fnGlobs.isEmpty then r.globs else r.globs ++ [g] }) {}

end IxCC.Anf.Pipeline
