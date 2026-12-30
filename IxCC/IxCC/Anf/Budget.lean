import IxCC.Anf.Syntax

/-! # Node budgets for the middle end's replay

A middle-end certificate decides which callees the walk inlines, how many
shrink rounds run and which call sites are specialised, and on the byte-level
verifiers the claimant also chooses the program. One certified step can
therefore ask for work, memory and native recursion far beyond its input's
size: a single `inline` step copied a callee into each of thousands of call
sites, and the walk's continuation-passing recursion over the copies
overflowed the checker's stack. The replay bounds every step
by fixed node budgets and refuses it, with an ordinary error, before it
exceeds them:

* `maxGlobalNodes` bounds every global and `maxProgramNodes` the whole
  program, after P1 and after every step (`Pipeline.checkGlobalNodes`), and
  during the inline and shrink steps' passes over the globals (`mapMWithin`);
* `Walk.maxCopy` bounds the nodes one walk re-walks (`Walk.fire`): inlined callees,
  β-reduced local functions, inlined join points and case-of-case
  alternatives; with `maxGlobalNodes` it bounds the walk's native depth;
* `Walk.maxWalkWork` bounds one walk's work and `maxStepWork` an inline or
  shrink step's (`Fires.work`, charged at every step of the walk with what
  it reads: the environment entries it looks up and, under shrink, the census
  of the rest of the body, which is quadratic in the global);
* `maxLamNodes` bounds every Lam global before P1 (`Pipeline.checkLamNodes`),
  whose native recursion grows with the bindings it emits;
* `Specialize.maxWork` and `Specialize.maxNodes` bound the work of a
  specialisation step's call sites and the nodes of what it builds.

Counting is itself bounded: `Exp.nodesUpTo cap e` stops once the count passes
`cap` and walks an explicit worklist, so neither its work nor its native stack
grows with `e` (`Exp.nodes` is fully recursive). `tests-corpus` replays every
committed fixture and corpus program against these budgets and fails if one
reaches them; the measured maxima and their headroom are in
`docs/compiler-design.md`, "Middle-end budgets".

On success each bounded function is the unbounded one (`mapMWithin_mapM`), so
the passes' correctness theorems are unchanged: a budget only adds refusals. -/

namespace IxCC.Anf

/-- Nodes one global may hold after P1 and after every middle-end step. The
walks recurse natively once per binding they walk, through the global and the
copies they make (`Walk.maxCopy`); on an 8 MiB stack one walk survives about
18,800 bindings (37,600 nodes) and overflows at 19,100, so this and
`Walk.maxCopy` together keep a walk to 12,288 bindings. Every later level (Fir
to x86) has been run on 37,000-node globals on an 8 MiB stack. The largest
global a committed program reaches, and so the headroom, is measured by
`tests-corpus`'s budget survey (`docs/compiler-design.md`, "Middle-end
budgets"), as for every budget of this module. -/
def maxGlobalNodes : Nat := 16384

/-- Nodes the whole program may hold after P1 and after every middle-end step
(the largest committed program: `tests-corpus`'s budget survey). -/
def maxProgramNodes : Nat := 1048576

/-- The work one inline or shrink step may do over all its walks (each walk's
work, charged step by step, is also bounded by `Walk.maxWalkWork`; the most a
committed program's step does: `tests-corpus`'s budget survey). -/
def maxStepWork : Nat := 45000000

/-- `acc` plus the nodes of the expressions in `todo`, stopping as soon as the
count passes `cap`. Each step counts at least one node, so `cap + 2` steps of
fuel always suffice; the recursion is a tail call over the worklist. -/
def Exp.countUpTo (cap : Nat) : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    if acc > cap then acc
    else
      match e with
      | .bind _ b body =>
        match b with
        | .fn _ fb => Exp.countUpTo cap fuel (fb :: body :: todo) (acc + 2)
        | .con _ as | .prim _ as | .call _ as | .app _ as =>
          Exp.countUpTo cap fuel (body :: todo) (acc + as.length + 2)
        | .atom _ | .glob _ | .proj .. => Exp.countUpTo cap fuel (body :: todo) (acc + 2)
      | .join _ _ b body => Exp.countUpTo cap fuel (b :: body :: todo) (acc + 1)
      | .jump _ as => Exp.countUpTo cap fuel todo (acc + as.length + 1)
      | .case _ alts d => Exp.countUpTo cap fuel (alts.map Alt.body ++ d.toList ++ todo) (acc + 1)
      | .ret _ | .trap => Exp.countUpTo cap fuel todo (acc + 1)
      | .tick body => Exp.countUpTo cap fuel (body :: todo) (acc + 1)

/-- `min e.nodes (cap + 1)`, without walking more than `cap + 1` nodes of `e`. -/
def Exp.nodesUpTo (cap : Nat) (e : Exp) : Nat :=
  min (Exp.countUpTo cap (cap + 2) [e] 0) (cap + 1)

/-- `e.nodes ≤ cap`, walking at most `cap + 1` of `e`'s nodes. -/
def Exp.nodesLe (e : Exp) (cap : Nat) : Bool := e.nodesUpTo cap ≤ cap

/-- Nodes one Lam global may hold when it reaches ANF conversion (P1).
Conversion recurses natively once per binding it emits, and a Lam term's
nodes, unlike its depth, are not bounded by ingress (a `share` DAG expands), so
this bounds the conversion's native stack: on an 8 MiB stack it converts a
32,767-node Lam global and overflows on a 65,535-node one (the largest
committed Lam global: `tests-corpus`'s budget survey). -/
def maxLamNodes : Nat := 16384

/-- `acc` plus the nodes of the Lam terms in `todo`, stopping as soon as the
count passes `cap` (a tail call over the worklist, as `Exp.countUpTo`). -/
def lamCountUpTo (cap : Nat) : Nat → List Lam.Term → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, t :: todo, acc =>
    if acc > cap then acc
    else
      match t with
      | .var _ | .glob _ | .lit _ | .box | .trap => lamCountUpTo cap fuel todo (acc + 1)
      | .lam _ _ b | .tick b | .proj _ _ b => lamCountUpTo cap fuel (b :: todo) (acc + 1)
      | .app f a _ | .letE _ f a => lamCountUpTo cap fuel (f :: a :: todo) (acc + 1)
      | .con _ fs | .prim _ fs => lamCountUpTo cap fuel (fs ++ todo) (acc + 1)
      | .case s alts d =>
        lamCountUpTo cap fuel (s :: (alts.map fun | .mk _ _ b => b) ++ d.toList ++ todo) (acc + 1)

/-- `min t.nodes (cap + 1)`, without walking more than `cap + 1` of `t`'s nodes. -/
def lamNodesUpTo (cap : Nat) (t : Lam.Term) : Nat :=
  min (lamCountUpTo cap (cap + 2) [t] 0) (cap + 1)


/-! ## Nesting depth

Every recursive traversal after erasure (P1, the walks, Fir to the stacked
x86 program) recurses natively once per level of nesting, whatever the
constructor, so the stack a term needs grows with its depth. The checks below
count depth over an explicit worklist (a tail call, safe on any depth) and run
after erasure (`maxLamDepth`), after P1 and after every middle-end step and
shrink round (`maxDepth`); and a walk counts its own steps on the stack
(`Here.lvl`, `Walk.maxWalkDepth`), since a copy's frames stay below the rest of
the caller, which its continuation walks. -/

/-- The deepest level in `todo` (each expression paired with its level), at
least `acc`, stopping once it passes `cap`; `cap + 1` if the fuel runs out
first. Every nesting former counts one level: a binding (its body, and a local
function's body), a join point (its body and its scope), a `case` (each
alternative and the default) and a `tick`. -/
def Exp.depthGo (cap : Nat) : Nat → List (Exp × Nat) → Nat → Nat
  | 0, _, _ => cap + 1
  | _, [], acc => acc
  | fuel + 1, (e, d) :: todo, acc =>
    if acc > cap then acc
    else
      match e with
      | .bind _ b body =>
        match b with
        | .fn _ fb => Exp.depthGo cap fuel ((fb, d + 1) :: (body, d + 1) :: todo) (max acc d)
        | _ => Exp.depthGo cap fuel ((body, d + 1) :: todo) (max acc d)
      | .join _ _ b body => Exp.depthGo cap fuel ((b, d + 1) :: (body, d + 1) :: todo) (max acc d)
      | .case _ alts dflt =>
        Exp.depthGo cap fuel ((alts.map fun a => (a.body, d + 1)) ++ (dflt.toList.map (·, d + 1)) ++ todo)
          (max acc d)
      | .tick body => Exp.depthGo cap fuel ((body, d + 1) :: todo) (max acc d)
      | .jump .. | .ret _ | .trap => Exp.depthGo cap fuel todo (max acc d)

/-- `min (depth e) (cap + 1)`, visiting at most `nodes + 1` nodes (`cap + 1` if
`e` has more: callers pass a bound its nodes have already been checked
against). -/
def Exp.depthUpTo (cap nodes : Nat) (e : Exp) : Nat :=
  min (Exp.depthGo cap (nodes + 1) [(e, 1)] 0) (cap + 1)

/-- Nesting depth one Anf global may reach after P1, after every middle-end
step and after every shrink round. The traversals after P1 overflow an 8 MiB
stack no shallower than a walk over nested single-alternative `case`s (about
12,290 steps; Fir to x86 survive 16,383 levels), and a walk starts at most this
deep, below its own budget (`Walk.maxWalkDepth`, half of that); see
`docs/compiler-design.md`, "Middle-end budgets". -/
def maxDepth : Nat := 5120

/-- The deepest level of the Lam terms in `todo`, as `Exp.depthGo`. -/
def lamDepthGo (cap : Nat) : Nat → List (Lam.Term × Nat) → Nat → Nat
  | 0, _, _ => cap + 1
  | _, [], acc => acc
  | fuel + 1, (t, d) :: todo, acc =>
    if acc > cap then acc
    else
      match t with
      | .var _ | .glob _ | .lit _ | .box | .trap => lamDepthGo cap fuel todo (max acc d)
      | .lam _ _ b | .tick b | .proj _ _ b => lamDepthGo cap fuel ((b, d + 1) :: todo) (max acc d)
      | .app f a _ | .letE _ f a => lamDepthGo cap fuel ((f, d + 1) :: (a, d + 1) :: todo) (max acc d)
      | .con _ fs | .prim _ fs => lamDepthGo cap fuel ((fs.map (·, d + 1)) ++ todo) (max acc d)
      | .case s alts dflt =>
        lamDepthGo cap fuel ((s, d + 1) :: (alts.map fun | .mk _ _ b => (b, d + 1)) ++
          (dflt.toList.map (·, d + 1)) ++ todo) (max acc d)

/-- `min (depth t) (cap + 1)`, visiting at most `nodes + 1` nodes. -/
def lamDepthUpTo (cap nodes : Nat) (t : Lam.Term) : Nat :=
  min (lamDepthGo cap (nodes + 1) [(t, 1)] 0) (cap + 1)

/-- Nesting depth one Lam global may reach when it leaves erasure: fifteen times
the deepest committed Lam global (134), and four times below the shallowest
depth at which P1 overflows an 8 MiB stack (a chain of applications in
argument position, 9,451; `docs/compiler-design.md`, "Middle-end budgets"). -/
def maxLamDepth : Nat := 2048

/-! ## The back end's work -/

/-- `acc` plus the squares of the alternative counts of the `case`s in `todo`,
visiting at most `fuel` nodes (a tail call over the worklist). -/
def Exp.caseWorkGo : Nat → List Exp → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    match e with
    | .bind _ b body =>
      match b with
      | .fn _ fb => Exp.caseWorkGo fuel (fb :: body :: todo) acc
      | _ => Exp.caseWorkGo fuel (body :: todo) acc
    | .join _ _ b body => Exp.caseWorkGo fuel (b :: body :: todo) acc
    | .case _ alts d =>
      Exp.caseWorkGo fuel (alts.map Alt.body ++ d.toList ++ todo) (acc + alts.length * alts.length)
    | .tick body => Exp.caseWorkGo fuel (body :: todo) acc
    | .jump .. | .ret _ | .trap => Exp.caseWorkGo fuel todo acc

/-- The back end's cost of a program: over its globals, their nodes squared,
plus their nodes and the squares of their `case`s' alternative counts times
the constructor table's length. From Fir to x86 the verifier's levels are
linear in a function's nodes except for a few that are quadratic in its blocks
or its nesting (`Cfg.lower`'s block counts, `Lir.Func.splitCriticalEdges`'
predecessor counts, `X86.Layout.tunnel`'s chains; a function has at most as
many blocks, and is at most as deep, as its global has nodes), and a
constructor's key is looked up by a search of the table
(`Fir.CtorInfo.ofKey`), once per use and, by `Rt.checkSwitches`, once per
pair of a switch's alternatives. -/
def backWork (P : Program) : Nat :=
  P.globalList.foldl (fun acc (_, gd) =>
    let n := gd.body.nodesUpTo maxGlobalNodes
    acc + n * n + (n + Exp.caseWorkGo (n + 1) [gd.body] 0) * (P.ctors.length + 1)) 0

private def splitChunks {α : Type} : Nat → List α → List (List α)
  | _, [] => []
  | 0, x :: xs => [x :: xs]
  | n + 1, x :: xs =>
    (x :: xs).take (n + 1) :: splitChunks (n + 1) ((x :: xs).drop (n + 1))
termination_by _ l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem splitChunks_flatten {α : Type} (n : Nat) (xs : List α) :
    (splitChunks n xs).flatten = xs := by
  induction n, xs using splitChunks.induct with
  | case1 => simp [splitChunks]
  | case2 x xs => simp [splitChunks]
  | case3 m x xs ih =>
    rw [splitChunks]
    simp only [List.flatten_cons, ih, List.take_append_drop]

private def globalBackWorkCost (ctors1 : Nat) (gd : GDef) : Nat :=
  let n := gd.body.nodesUpTo maxGlobalNodes
  n * n + (n + Exp.caseWorkGo (n + 1) [gd.body] 0) * ctors1

private def backWorkChunkSum (ctors1 : Nat) (xs : List (GlobalId × GDef)) : Nat :=
  xs.foldl (fun acc (_, gd) => acc + globalBackWorkCost ctors1 gd) 0

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a b : Nat),
      xs.foldl (fun acc x => acc + f x) (a + b) = a + xs.foldl (fun acc x => acc + f x) b
  | [], _, _ => rfl
  | x :: xs, a, b => by
    simp only [List.foldl_cons, Nat.add_assoc]
    exact foldl_add_shift f xs a (b + f x)

private theorem task_get_spawn {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem foldl_chunks_sum (ctors1 : Nat) :
    ∀ (chunks : List (List (GlobalId × GDef))) (acc : Nat),
      (chunks.map fun ch => Task.spawn fun _ => backWorkChunkSum ctors1 ch).foldl
          (fun s t => s + t.get) acc =
        chunks.flatten.foldl (fun s (_, gd) => s + globalBackWorkCost ctors1 gd) acc
  | [], _ => rfl
  | ch :: rest, acc => by
    simp only [List.map_cons, List.foldl_cons, task_get_spawn, List.flatten_cons, List.foldl_append]
    have hshift := foldl_add_shift (fun p : GlobalId × GDef => globalBackWorkCost ctors1 p.2) ch acc 0
    rw [Nat.add_zero] at hshift
    show (rest.map fun ch => Task.spawn fun _ => backWorkChunkSum ctors1 ch).foldl
        (fun s t => s + t.get) (acc + backWorkChunkSum ctors1 ch) = _
    rw [backWorkChunkSum, ← hshift]
    exact foldl_chunks_sum ctors1 rest _

/-- Parallel `backWork` over 64-global chunks via `Task.spawn` (`backWork_eq_fast`). -/
def backWorkFast (P : Program) : Nat :=
  let gs := P.globalList
  let ctors1 := P.ctors.length + 1
  if gs.length < 128 then
    backWorkChunkSum ctors1 gs
  else
    let tasks := (splitChunks 64 gs).map fun ch =>
      Task.spawn fun _ => backWorkChunkSum ctors1 ch
    tasks.foldl (fun acc t => acc + t.get) 0

@[csimp] theorem backWork_eq_fast : @backWork = @backWorkFast := by
  funext P
  have hbase : backWork P = backWorkChunkSum (P.ctors.length + 1) P.globalList := by
    unfold backWork backWorkChunkSum
    have hf : (fun acc (x : GlobalId × GDef) =>
        let n := x.2.body.nodesUpTo maxGlobalNodes
        acc + n * n + (n + Exp.caseWorkGo (n + 1) [x.2.body] 0) * (P.ctors.length + 1)) =
      (fun acc (x : GlobalId × GDef) => acc + globalBackWorkCost (P.ctors.length + 1) x.2) := by
      funext acc ⟨_, gd⟩
      simp only [globalBackWorkCost, Nat.add_assoc]
    rw [hf]
  rw [hbase]
  unfold backWorkFast
  dsimp only
  split
  · rfl
  · rw [foldl_chunks_sum, splitChunks_flatten]
    rfl

/-- `backWork` a program may reach after P1 and after every middle-end step:
enough for one global at `maxGlobalNodes` (the most a committed program
reaches: `tests-corpus`'s budget survey). See
`docs/compiler-design.md`, "Middle-end budgets", for the back end's time at
it. -/
def maxBackWork : Nat := 1 <<< 28

/-- Back-end work budget for P8 (`Anf.Defun`) closure dispatchers.
`Defun.dispatchWork` computes `M * K² * (|ctors| + K + 1)` over the `K`
freshly tagged closure keys; under `maxBackWork` (`2^28`) this capped `K`
around 255 (`M = 8`) to 510 (`M = 1`) despite the 32k tag space
(`Defun.maxClosureKeys = 0x7F00`). `maxDispatchWork` (`2^34`) admits
`>510`-arity closure sets (up to ~2048 keys at `M = 1`, ~1024 at `M = 8`)
while `Defun.checkDispatchers` still bounds each dispatcher's AST nodes by
`maxGlobalNodes` and total nodes by `maxProgramNodes`. -/
def maxDispatchWork : Nat := 1 <<< 34

/-- Captured tokens one plain-RC ownership certificate may make the ownership checker take
(`Own.Plain.Certificate.capturedWork`: over the body map, the sum over jumps of the target join's
captured list and over join declarations of their own). A join may capture its whole lexical
scope and be jumped to from every branch, so within the node budgets above the checker's work is
quadratic (603 s measured for 4,096 globals of 255 nodes, each a join capturing 2,049 parameters
jumped to 127 times); `Own.Plain.Certificate.admit` refuses past this plus
`capturedWorkPerNode` per source node (`Own.Plain.Certificate.capturedBudget`) before the checker
runs, so a run takes about a second plus time linear in the program. The largest registered program needs 1,925 (canonical
placement, `Machines.fibMain`; 145 with a liveness placement): 545× headroom. Acceptance is
monotone in the limit (`Own.Plain.Certificate.admit_mono`); see `docs/data-and-roots-design.md`,
"The ownership checker". -/
def maxCapturedWork : Nat := 1 <<< 20

/-- Captured tokens each source node adds to the captured-work budget
(`Own.Plain.Certificate.capturedBudget`). A jump or join declaration is one node and takes at most
the variables in its scope; the consumer's expression depth (256) bounds what one function binds
through nested `let`s and parameters for the programs it reads, so a certificate whose joins
capture at most that many per node stays within the budget whatever the program's size. -/
def capturedWorkPerNode : Nat := 256

/-- Parameters a program may have in all, over its functions and the join points their bodies
declare (`Own.Plain.Certificate.paramTotal`). Parameters cost no node in the budgets above (a join
counts one node whatever its arity), so without this the node budget allows about 2³¹ (2²⁰
one-node functions of about 2,048 parameters each), while the source-domain check
(`Own.Plain.programDomain`) and the ownership checker walk every one, about 0.75 to 0.9 µs a
parameter per run on the build box. At this limit one run of the check takes under a second and
the plain-RC verifier's steps from Fir about 4.7 s. `Own.Plain.Certificate.admit` refuses past it
first, before it decodes the certificate, and `Recheck.runWithContracts` before its domain check.
The largest registered program has 240 (`Closures.stateLoop`), the benchmark closures 386
(`const_fold`): 2,716× headroom. Acceptance is monotone in the limit
(`Own.Plain.Certificate.admit_params_mono`); see `docs/data-and-roots-design.md`, "The ownership
checker". -/
def maxParamTotal : Nat := 1 <<< 20
/-- `xs.mapM f`, refusing with `msg` as soon as `used` plus the sizes of the
results so far passes `budget` in either of two measures (nodes made and work
done, say), so a pass stops before it does or allocates much past its budget. -/
def mapMWithin {α β : Type} (f : α → Except String β) (size : β → Nat × Nat)
    (budget : Nat × Nat) (msg : String) : Nat × Nat → List α → Except String (List β)
  | _, [] => .ok []
  | used, x :: xs =>
    match f x with
    | .error e => .error e
    | .ok y =>
      if used.1 + (size y).1 > budget.1 || used.2 + (size y).2 > budget.2 then .error msg
      else
        match mapMWithin f size budget msg (used.1 + (size y).1, used.2 + (size y).2) xs with
        | .error e => .error e
        | .ok ys => .ok (y :: ys)

private def mapMWithinSeq {α β : Type} (f : α → Except String β) (size : β → Nat × Nat)
    (budget : Nat × Nat) (msg : String) : Nat × Nat → List α → Except String (List β)
  | _, [] => .ok []
  | used, x :: xs =>
    match f x with
    | .error e => .error e
    | .ok y =>
      if used.1 + (size y).1 > budget.1 || used.2 + (size y).2 > budget.2 then .error msg
      else
        match mapMWithinSeq f size budget msg (used.1 + (size y).1, used.2 + (size y).2) xs with
        | .error e => .error e
        | .ok ys => .ok (y :: ys)

private theorem mapMWithinSeq_eq {α β : Type} (f : α → Except String β) (size : β → Nat × Nat)
    (budget : Nat × Nat) (msg : String) :
    ∀ used xs, mapMWithinSeq f size budget msg used xs = mapMWithin f size budget msg used xs
  | _, [] => rfl
  | used, x :: xs => by
    simp only [mapMWithinSeq, mapMWithin]
    cases f x with
    | error _ => rfl
    | ok y =>
      dsimp only
      split
      · rfl
      · rw [mapMWithinSeq_eq]

private def mapMWithinFromPre {β : Type} (budget : Nat × Nat) (msg : String) :
    Nat × Nat → List (Except String (β × Nat × Nat)) → Except String (List β)
  | _, [] => .ok []
  | used, r :: rs =>
    match r with
    | .error e => .error e
    | .ok (y, s) =>
      if used.1 + s.1 > budget.1 || used.2 + s.2 > budget.2 then .error msg
      else
        match mapMWithinFromPre budget msg (used.1 + s.1, used.2 + s.2) rs with
        | .error e => .error e
        | .ok ys => .ok (y :: ys)

private theorem mapMWithinFromPre_map {α β : Type} (f : α → Except String β) (size : β → Nat × Nat)
    (budget : Nat × Nat) (msg : String) :
    ∀ used (xs : List α),
      mapMWithinFromPre budget msg used (xs.map fun x => (f x).map fun y => (y, size y)) =
        mapMWithin f size budget msg used xs
  | _, [] => rfl
  | used, x :: xs => by
    simp only [List.map_cons, mapMWithinFromPre, mapMWithin]
    cases hx : f x with
    | error e =>
      have h1 : Except.map (fun y => (y, size y)) (Except.error e : Except String β) = Except.error e := rfl
      rw [h1]
    | ok y =>
      have h1 : Except.map (fun y => (y, size y)) (Except.ok y : Except String β) = Except.ok (y, size y) := rfl
      rw [h1]
      dsimp only
      split
      · rfl
      · rw [mapMWithinFromPre_map]

private theorem chunks_par_map_eq {α γ : Type} (g : α → γ) :
    ∀ chunks : List (List α),
      ((chunks.map fun ch => Task.spawn fun _ => ch.map g).map Task.get).flatten =
        chunks.flatten.map g
  | [] => rfl
  | ch :: rest => by
    simp only [List.map_cons, task_get_spawn, List.flatten_cons, List.map_append,
      chunks_par_map_eq g rest]

/-- Parallel `mapMWithin`: evaluates per-element transforms and sizes in 64-element chunks via
`Task.spawn`, then checks errors and running budgets in exact list order (`mapMWithin_eq_fast`). -/
def mapMWithinFast {α β : Type} (f : α → Except String β) (size : β → Nat × Nat)
    (budget : Nat × Nat) (msg : String) (used : Nat × Nat) (xs : List α) :
    Except String (List β) :=
  if xs.length < 128 then
    mapMWithinSeq f size budget msg used xs
  else
    let g := fun x => (f x).map fun y => (y, size y)
    let tasks := (splitChunks 64 xs).map fun ch => Task.spawn fun _ => ch.map g
    mapMWithinFromPre budget msg used (tasks.map Task.get).flatten

@[csimp] theorem mapMWithin_eq_fast : @mapMWithin = @mapMWithinFast := by
  funext α β f size budget msg used xs
  unfold mapMWithinFast
  dsimp only
  split
  · exact (mapMWithinSeq_eq f size budget msg used xs).symm
  · rw [chunks_par_map_eq, splitChunks_flatten, mapMWithinFromPre_map]

/-- On success, `mapMWithin` is `mapM`. -/
theorem mapMWithin_mapM {α β : Type} {f : α → Except String β} {size : β → Nat × Nat}
    {budget : Nat × Nat} {msg : String} : ∀ (used : Nat × Nat) (xs : List α) (ys : List β),
    mapMWithin f size budget msg used xs = .ok ys → xs.mapM f = .ok ys
  | _, [], ys, h => by
    simp only [mapMWithin, Except.ok.injEq] at h
    subst h
    rfl
  | used, x :: xs, ys, h => by
    simp only [mapMWithin] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      simp only at h
      split at h
      · cases h
      · cases hr : mapMWithin f size budget msg (used.1 + (size y).1, used.2 + (size y).2) xs with
        | error e => rw [hr] at h; cases h
        | ok ys' =>
          rw [hr] at h
          simp only [Except.ok.injEq] at h
          subst h
          simp only [List.mapM_cons, hx, mapMWithin_mapM _ xs ys' hr, bind, Except.bind, pure,
            Except.pure]

end IxCC.Anf
