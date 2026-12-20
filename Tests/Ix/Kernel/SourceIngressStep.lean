import Ix.CanonM
import Ix.GraphM
import Ix.CondenseM
import Ix.Compile.FrontEnd
import Ix.LeanIngress
import Benchmarks.Kernel.CheckIxeStep

/-! # The Source-mode check one group at a time (untrusted harness)

`Ix.LeanIngress.checkSource` is all or nothing: the first group the ingress
refuses, or the first declaration the fold refuses, ends it. This driver
gives every declaration group of an environment its own verdict, as the
environment check does for Ixon records (`Benchmarks.Kernel.CheckIxeStep`):

* the groups (`groupsOf`) are converted (`convert`, on a pool of workers when
  asked), ordered (`graphOf`, `scheduleOf`) and lowered from the prelude's
  reader state (`lower`, `State.commit`), exactly as `leanIngress` does, except
  that a refused group does not end the run;
* the lowered declarations are prepared by `Frontend.preparePrelude` as the
  check prepares them, and checked one declaration at a time with
  `stepSource` (phase A of the fold, then phase B on what it left pending),
  continuing past failures;
* a group that references a refused or blocked group is blocked and not
  checked; a group is accepted when every one of its declarations is;
* a tier group (`isTierGroup`: `partial` or `unsafe` definitions, an unsafe
  opaque, an unsafe axiom) is converted by the tier's conversion
  (`convertTier`) and, after the step check, checked by the typing tier at
  the checked environment's index, staged as `checkSourceTiered` stages it
  (`typed`, reason its safety; a failure declines, `tier (<safety>): …`); a
  logical group that references one is declined (`fence: …`).

With a fiber map (`collapse`), the run is quotient Source's (`Ix.LeanIngress.checkSourceCollapsed`),
step for step as `Ix.LeanIngress.lowerAllCollapsed` runs it: each group is renamed
to its fibers' representatives, with canonical levels, before it is lowered
(`graphCollapsed`'s `Converted.quotient`), and taken by
`Ix.LeanIngress.collapseGroup`. An inductive group that is a kept block is that
group's alias, not lowered or checked, with its verdict; a lowered
group's declarations equal to kept ones are dropped (a group all of whose
declarations are dropped is their group's alias; one with some dropped is
blocked behind their groups); a group that meets a kept name otherwise declines
(`collapse: alias fiber mismatch`).

None of this is a certified verdict; `checkSource` is. -/

namespace Tests.Ix.Kernel.SourceIngressStep

open Ix.LeanIngress
open Ix.Kernel.Reader (ReadError State Read CDecl CName Prelude)
open Benchmarks.Kernel.CheckIxeStep (Checker)
open Ix.Kernel.Tier (TierDecl)

/-- Source ingress lowers Lean declarations directly and has no Ixon records.
Use the same declaration-only step as `Ix.LeanIngress.checkSource`. -/
def stepSource (ev : Ix.Kernel.Evidences .source) (c : Checker .source) (d : CDecl .source) :
    Checker .source × Option (Ix.Kernel.CheckError .source) :=
  c.stepWith fun p => Ix.Kernel.Cached.annotDeclStep .verified ev p d

/-- An environment of Lean constants, canonicalized on `workers` workers. -/
def canon (consts : Array (Lean.Name × Lean.ConstantInfo)) (workers : Nat := 1) : Ix.Environment :=
  let size := (consts.size + workers - 1) / max workers 1
  let chunks := Ix.CanonM.chunks consts (max size 1)
  let tasks := chunks.map fun chunk => Task.spawn fun _ => Ix.CanonM.canonChunk chunk
  { consts := tasks.foldl (init := {}) fun m t => t.get.foldl (fun m (n, c) => m.insert n c) m }

/-- The condensation of an environment's reference graph, as the compiler's
driver computes it (`Ix.GraphM`, `Ix.CondenseM`). -/
def condense (env : Ix.Environment) (parallel : Bool := false) : Ix.CondensedBlocks :=
  Ix.CondenseM.run (if parallel then Ix.Compile.FrontEnd.graph env else Ix.GraphM.envSerial env)

/-- `groups.map convert` on `workers` workers. -/
def convertAll (groups : Array Group) (workers : Nat) : Array (Except ReadError Converted) :=
  if workers ≤ 1 then groups.map convert else
  let size := (groups.size + workers - 1) / workers
  let tasks := (Ix.CanonM.chunks groups (max size 1)).map fun chunk =>
    Task.spawn fun _ => chunk.map convert
  tasks.flatMap Task.get

def kindOf : Group → String
  | .inductive .. => "inductive"
  | .definitions ms => match ms with
    | #[.defnInfo _] => "definition"
    | #[.thmInfo _] => "theorem"
    | #[.opaqueInfo _] => "opaque"
    | _ => s!"block({ms.size})"
  | .axiom _ => "axiom"
  | .quot _ => "quotient"
  | .invalid .. => "unplaced"

/-- One group's verdict. -/
structure Row where
  group : Nat
  names : Array (CName .source)
  kind : String
  /-- `accept`, `typed`, `decline`, `reject` or `blocked` -/
  outcome : String
  reason : String
  micros : Nat := 0

def readOutcome : ReadError → String × String
  | .malformed m => ("reject", s!"ingress: {m}")
  | .declined m => ("decline", s!"ingress: {m}")

/-- What a run produced: the graph, the order (group indices), the rows by
group, the prepared declarations, and the times of its phases (ms). -/
structure Run where
  graph : Graph
  order : Array Nat
  rows : Array Row
  decls : Nat
  generated : Nat
  projRewrites : Nat
  times : Array (String × Nat)
  /-- Source mode's evidence (`Ix.LeanIngress.sourceEvidence`), and why each
  well-founded operation without evidence has none -/
  evidence : Ix.Kernel.Evidences .source := []
  evidenceErrors : List String := []
  /-- the prepared stream the step check ran (`preparePrelude` over the lowered,
  collapsed groups) -/
  prepared : Array (Ix.Kernel.Declaration .source) := #[]
  /-- quotient Source: the groups that were an earlier group's alias -/
  aliases : Nat := 0
  /-- quotient Source: the lowered groups with some declarations kept and some
  dropped, and those whose dropped declarations are several groups' -/
  partialDrops : Nat := 0
  multiDrops : Nat := 0

/-- **The run.** The evidence is Source mode's, from the prepared declarations
(`Ix.LeanIngress.sourceEvidenceReport`): the environment's certificate theorems,
closed, unless `evidence` is given. With `hints`, a definition whose key it
maps runs that hint instead of Lean's (`Ix.LeanIngress.checkSourceHinted`).
With `lowerOnly`, the run stops after the lowering: its rows are the lowering's
refusals and its prepared stream is complete; nothing is checked. -/
def run (pre : Prelude .source) (env : Ix.Environment)
    (blocks : Ix.CondensedBlocks) (workers : Nat := 1) (progress : Bool := false)
    (evidence : Option (Ix.Kernel.Evidences .source) := none)
    (hints : Option (Std.HashMap (CName .source) Ix.Kernel.ReducibilityHint) := none)
    (collapse : Option FiberMap := none) (lowerOnly : Bool := false)
    (persist : Bool := false) : IO Run := do
  let t0 ← IO.monoMsNow
  let groups ← IO.lazyPure fun _ => groupsOf env blocks
  let t1 ← IO.monoMsNow
  let converted ← IO.lazyPure fun _ => convertAll groups workers
  let converted := match hints with
    | some m => converted.map fun c => c.map (Converted.withHints (m[·]?))
    | none => converted
  let t2 ← IO.monoMsNow
  let g ← IO.lazyPure fun _ => graphOf blocks groups converted
  -- quotient Source: every conversion renamed to its fibers' representatives, with
  -- canonical levels, after the hint override, before lowering
  -- (`Ix.LeanIngress.graphCollapsed`'s `Converted.quotient`)
  let g : Graph := match collapse with
    | some ρ =>
      let qConv := if workers ≤ 1 then
          g.converted.map fun c => c.map (Converted.quotient ρ)
        else
          Ix.Compile.Parallel.map 256 (fun c => c.map (Converted.quotient ρ)) g.converted
      { g with converted := qConv }
    | none => g
  -- the tier groups (`isTierGroup`): the tier's conversion; their slots pass
  -- the logical conversion, so that the schedule's verdict on them is the
  -- placement checks alone (`leanIngressTieredOf`); the order is unchanged
  let tierConv : Array (Option (Except ReadError (TierDecl .source))) ←
    IO.lazyPure fun _ => groups.map fun grp =>
      if isTierGroup grp then some (convertTier grp) else none
  let gT : Graph := { g with converted := g.converted.zipIdx.map fun (c, i) =>
    if (tierConv[i]!).isSome then .ok (.definitions #[]) else c }
  let sched ← IO.lazyPure fun _ => scheduleOf gT
  let t3 ← IO.monoMsNow
  let names : Array (Array (CName .source)) := groups.map (·.names.map ingressKey)
  let mut rows : Array (Option Row) := Array.replicate groups.size none
  -- lowering, in order, from the prelude's state
  let mut st : State .source := pre.state
  let mut lowered : Array (CDecl .source) := #[]
  let mut owner : Std.HashMap (CName .source) Nat := {}
  let mut aliasOf : Std.HashMap Nat Nat := {}
  -- quotient Source: the collapse's state and kept blocks (`lowerAllCollapsed`'s), the
  -- group of each kept block, and the groups a partly dropped group's drops belong to
  let mut cs : CollapseState := {}
  let mut kb : KeptBlocks := {}
  let mut blockGroup : Array Nat := #[]
  let mut dropDeps : Std.HashMap Nat (Array Nat) := {}
  let mut partialDrops := 0
  let mut multiDrops := 0
  let mut generated := 0
  let mut rewrites := 0
  let mut tierQueue : Array (Nat × TierDecl .source) := #[]
  let mut tierSet : Std.HashSet Nat := {}
  for ((gi, c), i) in sched.zipIdx do
    if let some t := tierConv[gi]! then
      match c >>= fun _ => t with
      | .error e =>
        let (o, why) := readOutcome e
        rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, o, why, 0⟩)
      | .ok d =>
        tierQueue := tierQueue.push (gi, d)
        tierSet := tierSet.insert gi
      continue
    match collapse with
    | none =>
      match c >>= fun c => lower st c with
      | .error e =>
        let (o, why) := readOutcome e
        rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, o, why, 0⟩)
      | .ok r =>
        st := st.commit r
        generated := generated + r.generated
        rewrites := rewrites + r.projRewrites
        for d in r.decls do
          for n in d.names do owner := owner.insert n gi
        lowered := lowered ++ r.decls.map canonDecl
    | some _ =>
      -- quotient Source, step for step as `lowerAllCollapsed` (`collapseGroup`)
      -- (the collapse's state is threaded: nothing here holds the old one past the call)
      let nb := kb.blocks.size
      match collapseGroup st cs kb groups[gi]!.name i c with
      | .refused e cs' kb' =>
        cs := cs'
        kb := kb'
        let (o, why) := match e with
          | .ingress e => readOutcome e.error
          | e => ("decline", s!"{e}")
        rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, o, why, 0⟩)
      | .alias k cs' kb' =>
        cs := cs'
        kb := kb'
        aliasOf := aliasOf.insert gi blockGroup[k]!
      | .lowered cs' kb' r dropped =>
        if kb'.blocks.size > nb then blockGroup := blockGroup.push gi
        cs := cs'
        kb := kb'
        st := st.commit r
        generated := generated + r.generated
        rewrites := rewrites + r.projRewrites
        for d in r.decls do
          for n in d.names do owner := owner.insert n gi
        -- the groups whose kept declarations the dropped ones are (not this one)
        let dropGroups := dropped.foldl (fun acc n => match owner[n]? with
          | some k => if k == gi || acc.contains k then acc else acc.push k
          | none => acc) #[]
        unless dropGroups.isEmpty do
          if r.decls.isEmpty then
            if let some k := dropGroups[0]? then aliasOf := aliasOf.insert gi k
            if dropGroups.size > 1 then multiDrops := multiDrops + 1
          else
            partialDrops := partialDrops + 1
            dropDeps := dropDeps.insert gi dropGroups
  if collapse.isSome then
    lowered := cs.kept
    -- quotient Source's prelude check (`prepareSourceCollapsed`: `State.keepsPrelude`): a group
    -- whose commit left other entries than the prelude's at a prelude key declines
    let bad := pre.state.keys.filter fun k => !decide (st.SameAt pre.state k)
    for k in bad do
      if let some gi := owner[k]? then
        if rows[gi]!.isNone then
          rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "decline",
            toString SourceError.preludeCopy, 0⟩)
    IO.println s!"source-ingress: the lowering keeps the prelude's entries: {bad.isEmpty} \
      ({bad.length} prelude keys differ, of {pre.state.keys.length})"
  let t4 ← IO.monoMsNow
  if progress then IO.eprintln s!"source-ingress: lowered {lowered.size} declarations in {t4 - t3} ms ({aliasOf.size} alias groups, {partialDrops} partly dropped, {multiDrops} dropped onto several groups)"
  let prepared := Ix.Kernel.Frontend.preparePrelude pre.ix lowered
  if lowerOnly then
    let rows' := rows.zipIdx.map fun (r, gi) => r.getD ⟨gi, names[gi]!, kindOf groups[gi]!, "accept", "", 0⟩
    return { graph := g, order := sched.map (·.1), rows := rows', decls := prepared.size, generated,
             prepared, projRewrites := rewrites, times := #[("lower", t4 - t3)],
             aliases := aliasOf.size, partialDrops, multiDrops }
  let (hoistMoved, hoistGuarded) := Ix.Kernel.Frontend.prepareReport pre.ix lowered
  IO.println s!"source-ingress: hoist would move {hoistMoved} records; guard fired: {hoistGuarded}"
  let (ev, evErrors) ← match evidence with
    | some ev => pure (ev, [])
    | none => IO.lazyPure fun _ => Ix.LeanIngress.sourceEvidenceReport prepared
  let t4e ← IO.monoMsNow
  -- the step check
  let mut checker : Checker .source := {}
  let mut failed : Std.HashMap Nat Nat := {}
  for i in [0:groups.size] do
    if rows[i]!.isSome then failed := failed.insert i i
  let mut started : Std.HashSet Nat := {}
  let mut micros : Array Nat := Array.replicate groups.size 0
  let mut usedParallel := false
  if workers > 1 then
    let feRef ← IO.mkRef (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty : Ix.Kernel.FEnv .source)
    let csRef ← IO.mkRef ({} : Ix.Kernel.Cached.CState .source)
    let mut posP : Nat := 0
    let mut pendP : Array (Ix.Kernel.Cached.PendingCheck .source) := Array.mkEmpty prepared.size
    let mut pendOwners : Array (Option Nat) := Array.mkEmpty prepared.size
    let mut failedP := failed
    let mut startedP := started
    let mut rowsP := rows
    let mut microsP := micros
    let mut countP := 0
    for d in prepared do
      countP := countP + 1
      if progress && countP % 5000 == 0 then
        IO.eprintln s!"source-ingress: installed {countP}/{prepared.size} declarations"
      let gi? := d.names.head?.bind (owner[·]?)
      if let some gi := gi? then
        if failedP.contains gi then continue
        unless startedP.contains gi do
          startedP := startedP.insert gi
          let resolve (j : Nat) : Nat := aliasOf.getD j j
          if let some blocker := (g.hard[gi]! ++ dropDeps.getD gi #[]).find?
              (fun j => failedP.contains (resolve j)) then
            let root := failedP.getD (resolve blocker) (resolve blocker)
            failedP := failedP.insert gi root
            rowsP := rowsP.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "blocked",
              s!"{(names[root]!)[0]?.getD (.id .anonymous)}", 0⟩)
            continue
          if let some t := g.hard[gi]!.find? tierSet.contains then
            failedP := failedP.insert gi gi
            rowsP := rowsP.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "decline",
              s!"fence: references the tier group {(names[t]!)[0]?.getD (.id .anonymous)}", 0⟩)
            continue
      let s0 ← IO.monoNanosNow
      -- Move `fe` and `cs` out of their refs and invoke `annotDeclStep` directly
      -- (without `IO.lazyPure`, whose closure holds `fe0` at RC >= 2) so
      -- `FEnv.push` updates `fe.idx` in place at RC=1, and pass an empty
      -- per-decl `pend` accumulator so `pendP` is never cloned per decl.
      let fe0 ← feRef.modifyGet fun x => (x, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty)
      let cs0 ← csRef.modifyGet fun x => (x, {})
      let before := fe0.env
      let stepRes :=
        Ix.Kernel.Cached.annotDeclStep .verified (md := .source) ev (posP, fe0, #[]) d cs0
      let us := ((← IO.monoNanosNow) - s0) / 1000
      match stepRes with
      | .ok ((pos', fe', recPend), cs') =>
        posP := pos'
        feRef.set fe'
        csRef.set cs'
        for pc in recPend do
          pendP := pendP.push pc
          pendOwners := pendOwners.push gi?
        if let some gi := gi? then
          microsP := microsP.set! gi (microsP[gi]! + us)
      | .error (e, _) =>
        posP := posP + 1
        feRef.set (Ix.Kernel.mkFEnv before)
        csRef.set {}
        match gi? with
        | some gi =>
          microsP := microsP.set! gi (microsP[gi]! + us)
          let (o, why) := Benchmarks.Kernel.CheckIxeStep.checkOutcome e
          failedP := failedP.insert gi gi
          rowsP := rowsP.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, o, why, microsP[gi]!⟩)
        | none =>
          IO.eprintln s!"source-ingress: prelude declaration {d.names.head?.getD (.id .anonymous)} failed: {e}"
    let t4b ← IO.monoMsNow
    let mut feP ← feRef.modifyGet fun x => (x, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty)
    csRef.set {}
    if persist then
      feP ← unsafe Runtime.markPersistent feP
      pendP ← unsafe Runtime.markPersistent pendP
    let nextRef ← IO.mkRef 0
    let pendSize := pendP.size
    let batchSize := 16
    let rec workerLoop (fuel : Nat) (acc : Array (Nat × Option (Ix.Kernel.CheckError .source) × Nat)) :
        IO (Array (Nat × Option (Ix.Kernel.CheckError .source) × Nat)) := do
      match fuel with
      | 0 => pure acc
      | fuel + 1 =>
        let lo ← nextRef.modifyGet fun a => (a, a + batchSize)
        if lo < pendSize then
          let hi := Nat.min pendSize (lo + batchSize)
          let mut acc := acc
          for k in [lo:hi] do
            let t0 ← IO.monoNanosNow
            let r ← IO.lazyPure fun _ => match pendP[k]? with
              | some pc => match Ix.Kernel.Cached.checkPending .verified (md := .source) feP pc {} with
                | .ok _ => none
                | .error e => some e
              | none => some (.internal s!"check phase: no recorded check {k}")
            let us := ((← IO.monoNanosNow) - t0) / 1000
            acc := acc.push (k, r, us)
          workerLoop fuel acc
        else pure acc
    let mut tasks := #[]
    for _ in [0:workers] do
      tasks := tasks.push (← IO.asTask (prio := .dedicated) (workerLoop (pendSize + 1) #[]))
    let mut phaseBFail := false
    for t in tasks do
      for (k, r, us) in ← IO.ofExcept (← IO.wait t) do
        if r.isSome then phaseBFail := true
        if let some (some gi) := pendOwners[k]? then
          microsP := microsP.set! gi (microsP[gi]! + us)
    if progress then
      IO.eprintln s!"source-ingress: phaseA {t4b - t4e} ms, phaseB {(← IO.monoMsNow) - t4b} ms ({pendSize} pending)"
    unless phaseBFail do
      usedParallel := true
      checker := { fe := feP, cs := {}, pos := posP }
      failed := failedP
      started := startedP
      rows := rowsP
      micros := microsP
  unless usedParallel do
    let mut count := 0
    for d in prepared do
      count := count + 1
      if progress && count % 5000 == 0 then
        IO.eprintln s!"source-ingress: checked {count}/{prepared.size} declarations"
      let gi? := d.names.head?.bind (owner[·]?)
      if let some gi := gi? then
        if failed.contains gi then continue
        unless started.contains gi do
          started := started.insert gi
          let resolve (j : Nat) : Nat := aliasOf.getD j j
          if let some blocker := (g.hard[gi]! ++ dropDeps.getD gi #[]).find?
              (fun j => failed.contains (resolve j)) then
            let root := failed.getD (resolve blocker) (resolve blocker)
            failed := failed.insert gi root
            rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "blocked",
              s!"{(names[root]!)[0]?.getD (.id .anonymous)}", 0⟩)
            continue
          -- the fence: a logical group that references a tier group
          if let some t := g.hard[gi]!.find? tierSet.contains then
            failed := failed.insert gi gi
            rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "decline",
              s!"fence: references the tier group {(names[t]!)[0]?.getD (.id .anonymous)}", 0⟩)
            continue
      let s0 ← IO.monoNanosNow
      let (c', err) ← IO.lazyPure fun _ => stepSource ev checker d
      let us := ((← IO.monoNanosNow) - s0) / 1000
      checker := c'
      match gi? with
      | some gi =>
        micros := micros.set! gi (micros[gi]! + us)
        if let some e := err then
          let (o, why) := Benchmarks.Kernel.CheckIxeStep.checkOutcome e
          failed := failed.insert gi gi
          rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, o, why, micros[gi]!⟩)
      | none =>
        if let some e := err then
          IO.eprintln s!"source-ingress: prelude declaration {d.names.head?.getD (.id .anonymous)} failed: {e}"
  -- the typing tier, at the index of the checked environment (also the
  -- logical view of the unsafe opaques), staged as the tier fold stages it,
  -- in schedule order within a stage; a tier group behind a failed group is
  -- blocked
  let t4t ← IO.monoMsNow
  let logical := checker.fe
  let fe ← IO.mkRef logical
  let mut tierKept : Std.HashMap (CName .source) (Nat × TierDecl .source) := {}
  for (gi, d₀) in Benchmarks.Kernel.CheckIxeStep.stageDeferred (·.2) tierQueue do
    let resolve (j : Nat) : Nat := aliasOf.getD j j
    if let some blocker := g.hard[gi]!.find? (fun j => failed.contains (resolve j)) then
      let root := failed.getD (resolve blocker) (resolve blocker)
      failed := failed.insert gi root
      rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "blocked",
        s!"{(names[root]!)[0]?.getD (.id .anonymous)}", 0⟩)
      continue
    -- quotient Source: the tier group renamed to its fibers' representatives; a
    -- group that is an earlier tier group once renamed is that group's alias
    let d := match collapse with
      | some ρ => Ix.LeanIngress.TierDecl.substKeys ρ d₀
      | none => d₀
    if collapse.isSome then
      let ns := Ix.LeanIngress.TierDecl.names d
      if let some (k, dk) := ns.head?.bind (tierKept[·]?) then
        if Ix.LeanIngress.TierDecl.beqF d dk then
          aliasOf := aliasOf.insert gi k
        else
          failed := failed.insert gi gi
          rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "decline",
            s!"collapse: alias fiber mismatch at {ns.head!}", 0⟩)
        continue
      for n in ns do tierKept := tierKept.insert n (gi, d)
    let s0 ← IO.monoNanosNow
    let fe₀ ← fe.modifyGet fun x => (x, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty)
    let (fe₁, err) ← IO.lazyPure fun _ => Benchmarks.Kernel.CheckIxeStep.stepTier logical fe₀ d
    fe.set fe₁
    let us := ((← IO.monoNanosNow) - s0) / 1000
    let s := Benchmarks.Kernel.CheckIxeStep.tierSafety d
    match err with
    | none => rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, "typed", s.word, us⟩)
    | some e =>
      let (o, why) := Benchmarks.Kernel.CheckIxeStep.tierOutcome s e
      failed := failed.insert gi gi
      rows := rows.set! gi (some ⟨gi, names[gi]!, kindOf groups[gi]!, o, why, us⟩)
  let t5 ← IO.monoMsNow
  let rowsQ := rows.zipIdx.map fun (r, gi) =>
    match aliasOf[gi]? with
    | some kgi => (rows[kgi]!).map fun (k : Row) =>
        { k with group := gi, names := names[gi]!, kind := kindOf groups[gi]! }
    | none => r
  let rows' := rowsQ.zipIdx.map fun (r, gi) => r.getD
    ⟨gi, names[gi]!, kindOf groups[gi]!, "accept", "", micros[gi]!⟩
  return { graph := g, order := sched.map (·.1), rows := rows', decls := prepared.size, generated,
           prepared,
           projRewrites := rewrites,
           times := #[("group", t1 - t0), ("convert", t2 - t1), ("order", t3 - t2),
             ("lower", t4 - t3), ("evidence", t4e - t4), ("check", t4t - t4e), ("tier", t5 - t4t)],
           evidence := ev, evidenceErrors := evErrors, aliases := aliasOf.size, partialDrops,
           multiDrops }

/-- Counts by outcome (constants and groups) and by outcome and reason
(constants). -/
structure Counts where
  constants : Std.HashMap String Nat := {}
  groups : Std.HashMap String Nat := {}
  reasons : Std.HashMap (String × String) Nat := {}

def Run.counts (r : Run) : Counts := Id.run do
  let mut c : Counts := {}
  for row in r.rows do
    let k := row.names.size
    c := { c with
      constants := c.constants.insert row.outcome (c.constants.getD row.outcome 0 + k)
      groups := c.groups.insert row.outcome (c.groups.getD row.outcome 0 + 1) }
    unless row.outcome == "accept" || row.outcome == "typed" || row.outcome == "blocked" do
      let key := (row.outcome, row.reason)
      c := { c with reasons := c.reasons.insert key (c.reasons.getD key 0 + k) }
  return c

/-- The row of the group that declares `n`. -/
def Run.rowOf (r : Run) (n : CName .source) : Option Row :=
  r.rows.find? (·.names.contains n)

end Tests.Ix.Kernel.SourceIngressStep
