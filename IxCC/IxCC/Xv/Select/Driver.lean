import IxCC.Xv.Select.Branch
import IxCC.Xv.Select.Vec16

/-!
# The selection driver

`Select.run` maps each Lir function to an Xv function with the same
parameters, labels, block parameters, edges and cold flags, so the two run
in lock-step: they charge the clock at the same calls, tail calls and
edges.

Each block is scanned backwards (after Cranelift's `machinst/lower.rs`):
first the terminator, then the statements from last to first. A rule may
consume an earlier statement of the block whose only use it is (address
arithmetic, or a load with no store or call in between); the scan then
skips it. Scanning backwards means a consumer is always selected before
the statements it could fold. Use counts are over the whole function, so a
consumed register has no other reader.

The driver is in kernel-evaluable style (`Select.Basic`): the analyses are
persistent `Nat`-keyed maps built by folds over lists, and blocks and
statements are visited as lists by structural recursion. -/

namespace IxCC.Xv.Select

open IxCC.Lir (VReg Label FunId)

def countUses (counts : NatMap Nat) (xs : List VReg) : NatMap Nat :=
  xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) counts

/-- Uses of each register in a function: statements, terminators and edge
arguments. -/
def useCounts (f : Lir.Func) : NatMap Nat :=
  f.blocks.toList.foldl (init := {}) fun m b =>
    countUses m (b.body.toList.flatMap Lir.Stmt.uses ++ b.term.uses ++ b.term.edgeUses)

/-- The statement of a block assigning each register, with its right-hand
side. -/
def defSites (body : List Lir.Stmt) : NatMap (Nat × Lir.Rhs) :=
  body.zipIdx.foldl (init := {}) fun m (s, i) =>
    match s with
    | .assign x r => m.insert x (i, r)
    | _ => m

/-- Positions of a block's stores and calls, ascending. -/
def effectSites (body : List Lir.Stmt) : List Nat :=
  body.zipIdx.filterMap fun (s, i) =>
    match s with
    | .store .. | .call .. => some i
    | _ => none

/-- The largest register a function names. -/
def maxVReg (f : Lir.Func) : VReg :=
  let blockMax (b : Lir.Block) : VReg :=
    (b.params ++ b.body.toList.flatMap (fun s => s.uses ++ s.defs) ++ b.term.uses ++ b.term.defs ++
      b.term.edgeUses).foldl max 0
  f.blocks.toList.foldl (fun m b => max m (blockMax b)) (f.params.foldl max 0)

/-- Select statements from last to first, prepending each one's
instructions to `out` and skipping consumed statements. -/
def selectStmts (ctx : Ctx) : List (Lir.Stmt × Nat) → List (Inst VReg) →
    StateT St (Except Error) (List (Inst VReg))
  | [], out => pure out
  | (s, i) :: rest, out => do
      if (← get).consumed.contains i then selectStmts ctx rest out
      else
        let insts ← (selectStmt i s).run { ctx with site := some i }
        selectStmts ctx rest (insts ++ out)

/-- The registers the consumed statements of a block define. -/
def consumedDefs (body : List Lir.Stmt) (consumed : List Nat) : List VReg :=
  consumed.flatMap fun j => ((body[j]?).map Lir.Stmt.defs).getD []

/-- Select a block: the Xv block, and the registers its folded (consumed)
statements define, which no Xv instruction may read (`Block.avoids`). -/
def selectBlock (fn : FunId) (uses : NatMap Nat) (label : Label) (b : Lir.Block) :
    StateT St (Except Error) (Block VReg × List VReg) := do
  modify fun s => { s with consumed := [] }
  let body := b.body.toList
  let ctx : Ctx := { fn, label, size := body.length, uses, defs := defSites body, effects := effectSites body,
                     body }
  let (pre, term) ← (selectTerm b.term).run ctx
  let out ← selectStmts ctx body.zipIdx.reverse pre
  return ({ params := b.params, body := out.toArray, term, cold := b.cold },
    consumedDefs body (← get).consumed)

def selectBlocks (fn : FunId) (uses : NatMap Nat) : List (Lir.Block × Label) →
    StateT St (Except Error) (List (Block VReg × List VReg))
  | [] => pure []
  | (b, l) :: rest => do
      let b ← selectBlock fn uses l b
      return b :: (← selectBlocks fn uses rest)

/-- Whether a selected block reads none of the registers in `dead`: its
instructions, terminator and edge arguments. -/
def _root_.IxCC.Xv.Block.avoids (dead : List VReg) (b : Block VReg) : Bool :=
  b.body.toList.all (fun i => i.uses.all fun x => !dead.contains x) &&
    (b.term.uses ++ b.term.edgeUses).all fun x => !dead.contains x

/-- Select a function. A folded statement's register has one use, which its
consumer's instruction replaces, so no instruction reads it; the function is
declined (`fold`) if one would (never on SSA input, where the fold's use is
that register's only one). -/
def selectFunc (stats : Bool) (fn : FunId) (f : Lir.Func) :
    StateT (Std.TreeMap String Nat compare) (Except Error) (Func VReg) := do
  let (sel, st) ← (selectBlocks fn (useCounts f) f.blocks.toList.zipIdx).run
    { next := maxVReg f + 1, fired := ← get, stats }
  let dead := sel.flatMap (·.2)
  let blocks := sel.map (·.1)
  if let some (_, l) := blocks.zipIdx.find? (fun (b, _) => !b.avoids dead) then
    throw { fn, block := l, stmt := none, form := "fold", reason := "an instruction reads a folded register" }
  set st.fired
  return { name := f.name, params := f.params, results := f.results, blocks := blocks.toArray, conv := f.conv }

def selectFuncs (stats : Bool) : List (Lir.Func × FunId) →
    StateT (Std.TreeMap String Nat compare) (Except Error) (List (Func VReg))
  | [] => pure []
  | (f, fn) :: rest => do
      let f ← selectFunc stats fn f
      return f :: (← selectFuncs stats rest)

/-- Select a Lir program: the Xv program (with 16-byte SSE2 vectorization) and
how often each rule fired. -/
def run (p : Lir.Program) : Except Error (VProgram × Std.TreeMap String Nat compare) := do
  let (funcs, fired) ← (selectFuncs true p.funcs.toList.zipIdx).run {}
  return (Vec16.optProgram { funcs := funcs.toArray, main := p.main }, fired)

/-- Select a Lir program without the firing statistics: the recheck path's
entry (`Recheck.run`), whose kernel evaluation keeps no
`String`-keyed map. The statistics are write-only, so it selects what
`run` selects (`check-xv-select` and the pipeline suites compare). -/
def select (p : Lir.Program) : Except Error VProgram := do
  let (funcs, _) ← (selectFuncs false p.funcs.toList.zipIdx).run {}
  return Vec16.optProgram { funcs := funcs.toArray, main := p.main }

/-! ## Target ISA

`select` is the selection every certified route replays when no target is
named. It is neither `.base` nor `.modern`: its rules emit BMI2 `mulx` for every
widening multiply and portable rows otherwise. A named target rewrites the
selected program instruction by instruction, so the rewritten program
simulates the selected one with the identity clock
(`Select.Proof.retarget_sim`):

- `.base`: `mulx` becomes `mul r/m64` (`demoteMulxInst`), so every row the
  rules emit is portable `x86_64-base`;
- `.modern` / `.avx512`: variable 32/64-bit shifts and constant rotates become
  BMI2 `shlx`/`shrx`/`sarx`/`rorx` (`upgradeBmi2Inst`), then adjacent
  independent carry chains fuse into ADX `adcx`/`adox` chains
  (`CarryChain.optAdxBody`).

The rewrites map over lists, not `Array.map`, so the recheck path stays
kernel-evaluable. -/

/-- The instruction rewrite of a target. -/
def retargetInst : IsaTarget → Inst VReg → Inst VReg
  | .base => demoteMulxInst
  | .modern | .avx512 => upgradeBmi2Inst

def retargetBlock (t : IsaTarget) (b : Block VReg) : Block VReg :=
  { b with body := (b.body.toList.map (retargetInst t)).toArray }

/-- ADX dual-carry fusion of every block of a function (`CarryChain.optAdxFunc`). -/
def adxFunc (f : Func VReg) : Func VReg :=
  if !CarryChain.hasChainCandidate f then f
  else { f with blocks := (f.blocks.toList.map fun b =>
    { b with body := (CarryChain.optAdxBody b.body.toList).toArray }).toArray }

def retargetFunc : IsaTarget → Func VReg → Func VReg
  | .base, f =>
      Schedule.optFunc { f with blocks := (f.blocks.toList.map (retargetBlock .base)).toArray }
  | .modern, f =>
      Schedule.optFunc (adxFunc { f with blocks := (f.blocks.toList.map (retargetBlock .modern)).toArray })
  | .avx512, f =>
      Schedule.optFunc (adxFunc { f with blocks := (f.blocks.toList.map (retargetBlock .avx512)).toArray })

/-- Rewrite a selected program for target `t`. -/
def retarget (t : IsaTarget) (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map (retargetFunc t)).toArray }

/-- Selection for an optional target: `select` itself when none is named.
For a named target `t`, threads `t` into `Vec16.optProgramPreSchedWith` (enabling SSSE3
`pshufb` byte-aligned 4×32-bit lane rotates on `.modern`/`.avx512`), applies `retarget t`
(`mul` demotion on `.base`, BMI2/ADX upgrades on `.modern`/`.avx512`), and runs
`Schedule.optProgram` last so DAG scheduling sees the final BMI2/ADX instructions and chains. -/
def selectFor : Option IsaTarget → Lir.Program → Except Error VProgram
  | none, p => select p
  | some t, p => do
      let (funcs, _) ← (selectFuncs false p.funcs.toList.zipIdx).run {}
      return Schedule.optProgram
        (retarget t (Vec16.optProgramPreSchedWith t { funcs := funcs.toArray, main := p.main }))

/-- `run` for an optional target, with `run`'s firing statistics. -/
def runFor : Option IsaTarget → Lir.Program → Except Error (VProgram × Std.TreeMap String Nat compare)
  | none, p => run p
  | some t, p => do
      let (funcs, fired) ← (selectFuncs true p.funcs.toList.zipIdx).run {}
      return (Schedule.optProgram
        (retarget t (Vec16.optProgramPreSchedWith t { funcs := funcs.toArray, main := p.main })), fired)

/-- The rule names `run` reports, in table order. -/
def ruleNames : List String :=
  ["br", "cmp.rr", "cmp.imm8", "cmp.imm32", "cmp.swap", "cmp.testSelf",
   "cmp.mem.rr", "cmp.mem.imm8", "cmp.mem.imm32", "test.rr", "test.imm", "test.mem",
   "brOvf.add.rr", "brOvf.add.imm8", "brOvf.add.imm32", "brOvf.add.mem",
   "brOvf.sub.rr", "brOvf.sub.imm8", "brOvf.sub.imm32", "brOvf.sub.mem",
   "brOvf.mul.rr", "brOvf.mul.mem",
   "imm.xorZero", "imm.mov32", "imm.movSext32", "imm.movabs", "move",
   "alu.rr", "alu.imm8", "alu.imm32", "alu.swap", "alu.load", "alu.narrow", "tie.swap",
   "lea.add", "lea.addr", "amode.fold", "load.sink",
   "imul.rr", "imul.imm8", "imul.imm32", "imul.load",
   "shift.zero", "shift.imm", "shift.cl", "shl.lea",
   "rotate.zero", "rotate.imm", "rotate.cl", "div.quot", "div.rem", "div.load",
   "bsr64", "limb.mulWide", "limb.mulWide.load", "limb.divWide", "limb.divWide.load",
   "limb.addCarry", "limb.subBorrow",
   "select.cmov", "select.load", "test.setcc",
   "load.mov64", "load.mov32", "load.movzx", "load.sext", "store.reg", "store.imm",
   "call", "jmp", "ret", "tail", "exit"]

end IxCC.Xv.Select
