import IxCC.Xv.Stacking.Wrapper
import IxCC.Xv.Stacking.Par
import IxCC.X86.Layout.Basic
import IxCC.X86.CheckK

/-!
# Stacking a program

`Stacking.run p layouts` checks each function's `FrameLayout` (the
certificate, one per function, from `Stacking.produce` or elsewhere), then
emits one typed x86 program:

```text
[0, 5)                       the exit group: fail₁ … fail₄, failExit (laid out last)
wrappers                     one per sysvExport function, in function order
functions                    per function: the stack check (if any), then one block per label
```

The program starts at `main`'s wrapper, which must exist. Besides the
program, `run` returns its layout shape (a group per function, wrapper and
the exit group, with the blocks to place last) and the exported symbols.
Kernel-evaluable style: lists, folds, reads of the function array at an
index, and a persistent map from function to entry block. Every pass is
linear in the functions and their call sites (`Proof/Linear.lean`: the
first forms, which read a list and appended, are kept as specifications).

**Clobber sets**. The allocation validator trusts `Xl.Env.clobbers`:
after a call it keeps the caller's values in every register outside the
callee's declared set. Stacking checks the declaration against the code it
emits: what each function writes and does not save, `r11` for a stack
check, and what its callees may change must lie within its clobbers and
result registers. The default (every caller-saved register) always passes;
a runtime procedure declaring less is checked here. -/

namespace IxCC.Xv.Stacking

open IxCC.Lir (FunId)

inductive Error where
  /-- A layout per function is required. -/
  | layouts (expected «given» : Nat)
  /-- `FrameLayout.check` rejected the layout of a function. -/
  | layout (fn : FunId)
  | func (fn : FunId) (why : String)
  | «export» (fn : FunId) (why : String)
  /-- `main` is not a SysV export, so nothing can call the program. -/
  | noEntry
  | tooLarge (blocks : Nat)
  /-- A function may change registers outside its declared clobber set
  (`Xl.Env.clobbers`) and results, or declares a callee-saved register
  clobbered. -/
  | clobbers (fn : FunId) (extra : List X86.GPR)
  /-- The emitted program is not a well-formed typed program
  (`X86.Program.wellFormed`). -/
  | malformed
  /-- A call, a return or a tail call disagrees with a function's declared
  result count. -/
  | arity (fn : FunId)
  deriving DecidableEq, Repr, Inhabited

private def renderGprName : X86.GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

private def renderGprList (rs : List X86.GPR) : String :=
  "[" ++ ", ".intercalate (rs.map renderGprName) ++ "]"

def Error.toString : Error → String
  | .layouts e g => s!"stacking: {g} frame layouts for {e} functions"
  | .layout fn => s!"stacking: the frame layout of function {fn} fails its check"
  | .func fn why => s!"stacking: function {fn}: {why}"
  | .export fn why => s!"stacking: the wrapper of function {fn}: {why}"
  | .noEntry => "stacking: main is not a SysV export"
  | .tooLarge n => s!"stacking: {n} blocks"
  | .clobbers fn extra => s!"stacking: function {fn} changes {renderGprList extra} beyond its declared clobbers"
  | .malformed => "stacking: the emitted program is not well formed"
  | .arity fn => s!"stacking: function {fn} calls, returns or tail-calls with a result count its callee or itself does not declare"

instance : ToString Error := ⟨Error.toString⟩

/-- An exported symbol and its wrapper's entry block. -/
structure Export where
  fn : FunId
  symbol : String
  block : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The stacked program, its layout shape and its exports. -/
structure Stacked where
  program : X86.Program
  shape : X86.Layout.Shape
  exports : List Export
  deriving Repr, Inhabited

/-- The oracle's layouts: one per function, from its facts. -/
def produce (p : LProgram) : List FrameLayout :=
  p.funcs.toList.map fun f => FrameLayout.produce f.facts

/-- A function with its layout, facts and first block. -/
structure Placed where
  func : Func Loc
  fn : FunId
  layout : FrameLayout
  facts : Facts
  start : Nat

/-- An export with its argument passing and first block. -/
structure PlacedExport where
  fn : FunId
  symbol : String
  reps : List ArgRep
  start : Nat

/-- An export passes each argument as a `Nat` unless told otherwise. -/
def exportReps (reps : FunId → Option (List ArgRep)) (fn : FunId) (f : Func Loc) : List ArgRep :=
  (reps fn).getD (List.replicate f.params.length .nat)

/-- The labels of a function's cold blocks, as program blocks. -/
def coldBlocks (pl : Placed) : List Nat :=
  let shift := headerBlocks pl.func pl.layout pl.facts
  pl.func.blocks.toList.zipIdx.filterMap fun (b, l) => if b.cold then some (pl.start + shift + l) else none

/-- Whether `f` calls external blob slot `id`. -/
def funcUsesExtern (id : Nat) (f : Func Loc) : Bool :=
  f.blocks.any fun b => b.body.any fun | .externCall id' _ _ => id' == id | _ => false

/-- Distinct valid `(id, blob)` entries from `p.externs` referenced by `p`, in slot order
(empty if `p.externs` is empty or no function invokes `.externCall`). -/
def usedExterns (p : LProgram) : List (Nat × X86.ExternBlob) :=
  (p.externs.toList.zipIdx.map fun (b, id) => (id, b)).filter fun (id, _) =>
    p.funcs.any (funcUsesExtern id)

/-- Map from each used extern slot `id` to `(blockIdx, blob)` starting at `base`. -/
def externBlocksOf (base : Nat) (xs : List (Nat × X86.ExternBlob)) :
    Nat → Option (Nat × X86.ExternBlob) :=
  fun id =>
    match xs.findIdx? (fun p => p.1 == id) with
    | some idx => xs[idx]?.map fun (_, blob) => (base + idx, blob)
    | none => none

/-- Leaf x86 blocks emitted for each used external blob. -/
def externBlockList (xs : List (Nat × X86.ExternBlob)) : List X86.Block :=
  xs.map fun (_, blob) => { instructions := #[], terminator := .externBlob blob }

/-- One aligned layout group per placed external leaf blob block. -/
def externGroups (base : Nat) (xs : List (Nat × X86.ExternBlob)) : List X86.Layout.Group :=
  xs.zipIdx.map fun (_, i) => { start := base + i, count := 1, entry := some (base + i) }

/-- Caller-saved registers clobbered by any `.externCall` inside `f`. -/
def externClobbers (f : Func Loc) : List X86.GPR :=
  f.blocks.toList.flatMap fun b =>
    b.body.toList.flatMap fun
      | .externCall _ _ _ => X86.SysV.callerSaved.toList
      | _ => []

/-- The functions a function calls or tail-calls. -/
def callees (f : Func Loc) : List FunId :=
  f.blocks.toList.flatMap fun b =>
    b.body.toList.filterMap (fun | .call g _ _ => some g | _ => none) ++
      match b.term with
      | .tail g _ => [g]
      | _ => []

/-- The registers a call to a function may change, as its caller sees them
once the emitted code runs: those it writes and does not save, `r11` if its
prologue checks the stack, and whatever its own calls, `externCall`s, and tail calls may
change (their declared clobbers). -/
def mayChange (env : Xl.Env) (f : Func Loc) (a : Facts) (l : FrameLayout) : List X86.GPR :=
  a.writes.filter (!l.saved.contains ·) ++ (if FrameLayout.checked a l then [.r11] else []) ++
    (callees f).flatMap env.clobbers ++ externClobbers f

/-- The registers a call may change in Xl (`Xl.returnRegs`): the callee's
declared clobbers and its result registers. -/
def allowedChanges (env : Xl.Env) (fn : FunId) (f : Func Loc) : List X86.GPR :=
  env.clobbers fn ++ Lir.Conv.resultRegs.take f.results

/-- Each function with its number, its layout and its facts. -/
def withLayouts (p : LProgram) (layouts : List FrameLayout) : List (Func Loc × FunId × FrameLayout × Facts) :=
  (p.funcs.toList.zipIdx.zip layouts).map fun ((f, fn), l) => (f, fn, l, f.facts)

/-- A function's declared result count, read from the list of functions:
the definition as first written, kept as the specification of `resultsOf`
(`Proof.resultsOf_eq_list`). It converted the array to a list at every call
site, which made `run`'s arity check quadratic in the function count. -/
def resultsOfList (p : LProgram) (g : FunId) : Option Nat := (p.funcs.toList[g]?).map (·.results)

/-- A function's declared result count: the array read at `g`. -/
def resultsOf (p : LProgram) (g : FunId) : Option Nat := (p.funcs[g]?).map (·.results)

/-- `tailResults` as first written, reading each tail callee from the list of
functions: the specification of `tailResults` (`Proof.tailResults_eq_list`). -/
def tailResultsList (p : LProgram) (f : Func Loc) : List X86.GPR :=
  f.blocks.toList.flatMap fun b =>
    match b.term with
    | .tail g _ => Lir.Conv.resultRegs.take ((p.funcs.toList[g]?.map (·.results)).getD 0)
    | _ => []

/-- The result registers of the functions a function tail-calls: a tail call
returns to the caller's caller, so its callee's results are changes the
caller must allow. -/
def tailResults (p : LProgram) (f : Func Loc) : List X86.GPR :=
  f.blocks.toList.flatMap fun b =>
    match b.term with
    | .tail g _ => Lir.Conv.resultRegs.take ((resultsOf p g).getD 0)
    | _ => []

/-- The registers a function may change beyond what its callers allow
(`allowedChanges`): what it and its callees may change, and what its tail
callees return in; and the callee-saved registers its declaration claims it
may change (a call must keep them). -/
def extraChanges (p : LProgram) (env : Xl.Env) (f : Func Loc) (fn : FunId) (l : FrameLayout) (a : Facts) :
    List X86.GPR :=
  (mayChange env f a l ++ tailResults p f).filter (!(allowedChanges env fn f).contains ·) ++
    (env.clobbers fn).filter (fun r => !X86.SysV.callerSaved.toList.contains r)

/-- Every call binds, every return returns, and every tail callee declares,
as many results as expected: `allowedChanges` counts a callee's result
registers by its declaration, Xl by the values it returns. -/
def aritiesOk (p : LProgram) (f : Func Loc) : Bool :=
  f.blocks.toList.all fun b =>
    b.body.toList.all (fun
      | .call g _ rets => resultsOf p g == some rets.length
      | .externCall id args rets =>
          match p.externs[id]? with
          | some blob => blob.wellFormed && args.length == blob.arity && rets.length == blob.results
          | none => false
      | _ => true) &&
      match b.term with
      | .ret vs => vs.length == f.results
      | .tail g _ => resultsOf p g == some f.results
      | _ => true

/-- The exports, with their argument passing. -/
def exportsOf (reps : FunId → Option (List ArgRep)) (fns : List (Func Loc × FunId × FrameLayout × Facts)) :
    List (FunId × String × List ArgRep × Func Loc) :=
  fns.filterMap fun (f, fn, _, _) =>
    match f.conv with
    | .sysvExport s => some (fn, s, exportReps reps fn f, f)
    | .internal => none

/-- `placeExports` as first written, appending each wrapper to the list built
so far (quadratic in the export count): the specification of `placeExports`
(`Proof.placeExports_eq_list`). -/
def placeExportsList (exports : List (FunId × String × List ArgRep × Func Loc)) : List PlacedExport × Nat :=
  exports.foldl (init := ([], exitBlocks)) fun (acc, n) (fn, symbol, rs, _) =>
    (acc ++ [({ fn, symbol, reps := rs, start := n } : PlacedExport)], n + wrapperBlocks rs)

/-- The wrappers' first blocks, after the exit group, and the next free block:
one pass that puts each wrapper in front of those placed so far, then one
reversal. -/
def placeExports (exports : List (FunId × String × List ArgRep × Func Loc)) : List PlacedExport × Nat :=
  let r := exports.foldl (init := (([] : List PlacedExport), exitBlocks)) fun p e =>
    (({ fn := e.1, symbol := e.2.1, reps := e.2.2.1, start := p.2 } : PlacedExport) :: p.1,
     p.2 + wrapperBlocks e.2.2.1)
  (r.1.reverse, r.2)

/-- `placeFuncs` as first written, appending each function to the list built
so far (quadratic in the function count): the specification of `placeFuncs`
(`Proof.placeFuncs_eq_list`). -/
def placeFuncsList (fns : List (Func Loc × FunId × FrameLayout × Facts)) (next : Nat) : List Placed × Nat :=
  fns.foldl (init := ([], next)) fun (acc, n) (func, fn, layout, facts) =>
    (acc ++ [({ func, fn, layout, facts, start := n } : Placed)], n + funcBlocks func layout facts)

/-- The functions' first blocks, from block `next`, and the block count: one
pass that puts each function in front of those placed so far, then one
reversal. -/
def placeFuncs (fns : List (Func Loc × FunId × FrameLayout × Facts)) (next : Nat) : List Placed × Nat :=
  let r := fns.foldl (init := (([] : List Placed), next)) fun p e =>
    (({ func := e.1, fn := e.2.1, layout := e.2.2.1, facts := e.2.2.2, start := p.2 } : Placed) :: p.1,
     p.2 + funcBlocks e.1 e.2.2.1 e.2.2.2)
  (r.1.reverse, r.2)

/-- Each function's entry block and parameter count. -/
def entriesOf (placed : List Placed) : NatMap (Nat × Nat) :=
  placed.foldl (init := {}) fun m pl => m.insert pl.fn (pl.start, pl.func.params.length)

/-- The wrapper of an export calling its function's entry. -/
def wrapperOf (entries : NatMap (Nat × Nat)) (w : PlacedExport) (f : Func Loc) : Except Error (List X86.Block) := do
  unless f.results == 1 do throw (.export w.fn "an export returns one value")
  unless w.reps.length == f.params.length do throw (.export w.fn "one representation per parameter")
  let some (entry, _) := entries.get? w.fn | throw (.export w.fn "no entry")
  (wrapper (UInt32.ofNat entry) (UInt32.ofNat (0 + statusOf .natOverflow - 1)) w.reps w.start).mapError
    (.export w.fn)

/-- The layout shape: wrappers, functions, then the exit group, so an
export's symbol starts the text. -/
def groupsOf (wrappers : List PlacedExport) (placed : List Placed) : List X86.Layout.Group :=
  (wrappers.map fun w => { start := w.start, count := wrapperBlocks w.reps, entry := some w.start }) ++
  (placed.map fun pl =>
    { start := pl.start, count := funcBlocks pl.func pl.layout pl.facts, entry := some pl.start,
      cold := coldBlocks pl }) ++
  [{ start := 0, count := exitBlocks, cold := (List.range exitBlocks).map (0 + ·) }]

/-- Whether `f` mentions `rbp` in any parameter, instruction, or terminator. -/
def usesRbp (f : Func Loc) : Bool :=
  f.params.contains (.reg .rbp) ||
  f.blocks.toList.any fun b =>
    b.params.contains (.reg .rbp) ||
    b.body.toList.any (fun i => i.uses.contains (.reg .rbp) || i.defs.contains (.reg .rbp)) ||
    b.term.uses.contains (.reg .rbp) || b.term.defs.contains (.reg .rbp) ||
    b.term.edgeUses.contains (.reg .rbp)

/-- Reject `rbp` operands when `env.allowRbp` is false. -/
def checkRbp (env : Xl.Env) (fns : List (Func Loc × FunId × FrameLayout × Facts)) : Except Error Unit :=
  if env.allowRbp then pure ()
  else match fns.find? (fun (f, _, _, _) => usesRbp f) with
    | some (_, fn, _, _) => throw (.func fn "reserved register IxCC.X86.GPR.rbp")
    | none => pure ()

def run (p : LProgram) (layouts : List FrameLayout) (reps : FunId → Option (List ArgRep) := fun _ => none)
    (env : Xl.Env := {}) : Except Error Stacked := do
  let funcs := p.funcs.toList.zipIdx
  unless layouts.length == funcs.length do throw (.layouts funcs.length layouts.length)
  let checkedFns := withLayouts p layouts
  match checkedFns.find? (fun (_, _, l, a) => !l.check a) with
  | some (_, fn, _, _) => throw (.layout fn)
  | none => pure ()
  -- The validator trusts `env.clobbers`: every function must change
  -- no register its callers assume it keeps.
  match checkedFns.find? (fun (f, fn, l, a) => !(extraChanges p env f fn l a).isEmpty) with
  | some (f, fn, l, a) => throw (.clobbers fn (extraChanges p env f fn l a))
  | none => pure ()
  match checkedFns.find? (fun (f, _, _, _) => !aritiesOk p f) with
  | some (_, fn, _, _) => throw (.arity fn)
  | none => pure ()
  checkRbp env checkedFns
  let exports := exportsOf reps checkedFns
  let (wrappers, next) := placeExports exports
  let (placed, funcEnd) := placeFuncs checkedFns next
  let usedExts := usedExterns p
  let total := funcEnd + usedExts.length
  unless total < 2 ^ 32 do throw (.tooLarge total)
  let entries := entriesOf placed
  let externMap := externBlocksOf funcEnd usedExts
  let wrapperCode ← (wrappers.zip exports).mapM fun (w, (_, _, _, f)) => wrapperOf entries w f
  let funcCode ← placed.mapM fun pl =>
    (emitFunc entries 0 pl.func pl.layout pl.facts pl.start externMap).mapError (.func pl.fn)
  let externCode := externBlockList usedExts
  let some main := wrappers.find? (·.fn == p.main) | throw .noEntry
  let program : X86.Program :=
    { blocks := (exitGroup 0 ++ wrapperCode.flatten ++ funcCode.flatten ++ externCode).toArray, entry := UInt32.ofNat main.start }
  unless program.wellFormedK do throw .malformed
  pure {
    program
    shape := { groups := groupsOf wrappers placed ++ externGroups funcEnd usedExts, roots := wrappers.map (·.start) }
    exports := wrappers.map fun w => { fn := w.fn, symbol := w.symbol, block := w.start } }

/-! ## Parallel & bitmask-accelerated compiled twin (`run_csimp`) -/

private def parMapArr {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  if xs.size < 4 then xs.map f
  else
    let tasks := xs.map fun x => Task.spawn fun _ => f x
    tasks.map Task.get

private theorem parMapArr_eq {α β : Type} (xs : Array α) (f : α → β) :
    parMapArr xs f = xs.map f := by
  unfold parMapArr
  split
  · rfl
  · rw [Array.map_map]
    rfl

private def gprIdx : X86.GPR → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

private def gprBit (r : X86.GPR) : UInt32 :=
  (1 : UInt32) <<< UInt32.ofNat (gprIdx r)

private def gprMask (rs : List X86.GPR) : UInt32 :=
  rs.foldl (fun acc r => acc ||| gprBit r) 0

private theorem gprIdx_lt (r : X86.GPR) : gprIdx r < 32 := by
  cases r <;> decide

private theorem gprIdx_inj {r s : X86.GPR} (h : gprIdx r = gprIdx s) : r = s := by
  cases r <;> cases s <;> first | rfl | cases h

private theorem bitvec_one_getLsbD (j : Nat) :
    (1#32).getLsbD j = decide (j = 0) := by
  cases j with
  | zero => decide
  | succ k =>
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod,
        Nat.testBit_succ, Nat.reduceDiv, Nat.zero_testBit, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, decide_false]

private theorem gprBit_getLsbD (r : X86.GPR) (i : Nat) :
    (gprBit r).toBitVec.getLsbD i = decide (i = gprIdx r) := by
  have h1 : (gprBit r).toBitVec = (1#32) <<< (gprIdx r) := by
    cases r <;> decide
  rw [h1, BitVec.getLsbD_shiftLeft, bitvec_one_getLsbD]
  have hlt := gprIdx_lt r
  by_cases hi : i < 32
  · by_cases hge : gprIdx r ≤ i
    · by_cases heq : i = gprIdx r
      · subst heq; simp [hi]
      · have hne : i - gprIdx r ≠ 0 := by omega
        simp [hi, heq, hne]
    · have hne : i ≠ gprIdx r := by omega
      simp [hi, hge, hne]
  · have hne : i ≠ gprIdx r := by omega
    simp [hi, hne]

private theorem uint32_or_eq_zero (x y : UInt32) :
    ((x ||| y) == 0) = ((x == 0) && (y == 0)) := by
  cases hx : (x == 0) <;> cases hy : (y == 0) <;> simp_all

private theorem uint32_or_and_eq_zero (a b c : UInt32) :
    (((a ||| b) &&& c) == 0) = (((a &&& c) == 0) && ((b &&& c) == 0)) := by
  have hd : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
    apply UInt32.toBitVec_inj.1
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl
  rw [hd, uint32_or_eq_zero]

private theorem gprBit_and_not_eq_zero (r : X86.GPR) (m : UInt32) :
    ((gprBit r &&& ~~~m) == 0) = m.toBitVec.getLsbD (gprIdx r) := by
  cases hm : m.toBitVec.getLsbD (gprIdx r) with
  | true =>
      have h0 : gprBit r &&& ~~~m = 0 := by
        apply UInt32.toBitVec_inj.1
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_not, gprBit_getLsbD, BitVec.getLsbD_zero]
        by_cases heq : i = gprIdx r
        · subst heq; simp [hm, hi]
        · simp [heq]
      simp [h0]
  | false =>
      have hne : gprBit r &&& ~~~m ≠ 0 := by
        intro h0
        have := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (gprIdx r)) h0
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_not, gprBit_getLsbD, gprIdx_lt r, decide_true,
          hm, Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at this
        cases this
      exact beq_false_of_ne hne

private theorem gprBit_and_ne_zero (m : UInt32) (r : X86.GPR) :
    ((m &&& gprBit r) != 0) = m.toBitVec.getLsbD (gprIdx r) := by
  cases hm : m.toBitVec.getLsbD (gprIdx r) with
  | false =>
      have h0 : m &&& gprBit r = 0 := by
        apply UInt32.toBitVec_inj.1
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and,
          gprBit_getLsbD, BitVec.getLsbD_zero]
        by_cases heq : i = gprIdx r
        · subst heq; simp [hm]
        · simp [heq]
      simp [h0]
  | true =>
      have hne : m &&& gprBit r ≠ 0 := by
        intro h0
        have := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (gprIdx r)) h0
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and,
          gprBit_getLsbD, decide_true, hm, Bool.and_true, BitVec.getLsbD_zero] at this
        cases this
      simp [bne, beq_false_of_ne hne]

private theorem gprMask_foldl_getLsbD (rs : List X86.GPR) (acc : UInt32) (r : X86.GPR) :
    (rs.foldl (fun m x => m ||| gprBit x) acc).toBitVec.getLsbD (gprIdx r) =
      (acc.toBitVec.getLsbD (gprIdx r) || rs.contains r) := by
  induction rs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.contains_cons]
      rw [ih]
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, gprBit_getLsbD]
      have heq : decide (gprIdx r = gprIdx x) = (r == x) := by
        cases hx : (r == x) with
        | true =>
            have := beq_iff_eq.1 hx
            subst this; simp
        | false =>
            have hne : r ≠ x := by intro h; subst h; simp at hx
            have : gprIdx r ≠ gprIdx x := fun h => hne (gprIdx_inj h)
            simp [this]
      rw [heq]
      cases acc.toBitVec.getLsbD (gprIdx r) <;> cases (r == x) <;> rfl

private theorem gprMask_getLsbD (rs : List X86.GPR) (r : X86.GPR) :
    (gprMask rs).toBitVec.getLsbD (gprIdx r) = rs.contains r := by
  unfold gprMask
  rw [gprMask_foldl_getLsbD]
  simp

private theorem gprMask_foldl_subset (xs : List X86.GPR) (acc m : UInt32) :
    ((xs.foldl (fun a r => a ||| gprBit r) acc &&& ~~~m) == 0) =
      (((acc &&& ~~~m) == 0) && xs.all (fun r => m.toBitVec.getLsbD (gprIdx r))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.all_cons]
      rw [ih, uint32_or_and_eq_zero, gprBit_and_not_eq_zero]
      cases ((acc &&& ~~~m) == 0) <;> cases m.toBitVec.getLsbD (gprIdx x) <;> rfl

private theorem list_all_congr_left {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_find?_congr_left {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.find?_cons, h x List.mem_cons_self]
      cases q x <;> simp [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem gprMask_subset (xs ys : List X86.GPR) :
    ((gprMask xs &&& ~~~gprMask ys) == 0) = xs.all ys.contains := by
  unfold gprMask
  rw [gprMask_foldl_subset]
  have h0 : ((0 : UInt32) &&& ~~~(ys.foldl (fun acc r => acc ||| gprBit r) 0) == 0) = true := by
    have : (0 : UInt32) &&& ~~~(ys.foldl (fun acc r => acc ||| gprBit r) 0) = 0 := by
      apply UInt32.toBitVec_inj.1
      apply BitVec.eq_of_getLsbD_eq
      intro i _; simp
    simp [this]
  rw [h0, Bool.true_and]
  exact list_all_congr_left fun r _ => gprMask_getLsbD ys r

private def extraChangesEmpty (env : Xl.Env)
    (clobMasks tailMasks : Array UInt32) (callerSavedMask : UInt32)
    (f : Func Loc) (fn : FunId) (l : FrameLayout) (a : Facts) : Bool :=
  let allowed := allowedChanges env fn f
  let allowedM := gprMask allowed
  let notAllowed := ~~~allowedM
  let writesOk := a.writes.all fun r => l.saved.contains r || ((allowedM &&& gprBit r) != 0)
  let chkOk := !FrameLayout.checked a l || ((allowedM &&& gprBit .r11) != 0)
  let blocksOk := f.blocks.all fun b =>
    b.body.all (fun
      | .call g _ _ =>
          let cm := if h : g < clobMasks.size then clobMasks[g] else gprMask (env.clobbers g)
          (cm &&& notAllowed) == 0
      | .externCall _ _ _ =>
          (callerSavedMask &&& notAllowed) == 0
      | _ => true) &&
    match b.term with
    | .tail g _ =>
        let cm := if h : g < clobMasks.size then clobMasks[g] else gprMask (env.clobbers g)
        let tm := if h : g < tailMasks.size then tailMasks[g] else 0
        ((cm ||| tm) &&& notAllowed) == 0
    | _ => true
  let selfOk := ((gprMask (env.clobbers fn) &&& ~~~callerSavedMask) == 0)
  writesOk && chkOk && blocksOk && selfOk

private theorem filter_isEmpty_eq_all {α : Type} (xs : List α) (q : α → Bool) :
    (xs.filter (fun x => !q x)).isEmpty = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.all_cons]
      cases q x <;> simp [ih]

private theorem isEmpty_append {α : Type} (xs ys : List α) :
    (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
  cases xs <;> rfl

private theorem all_and_all {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.all p && xs.all q) = xs.all (fun x => p x && q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, ← ih]
      cases p x <;> cases q x <;> cases xs.all p <;> cases xs.all q <;> rfl

private theorem extraChangesEmpty_eq (p : LProgram) (env : Xl.Env)
    (f : Func Loc) (fn : FunId) (l : FrameLayout) (a : Facts) :
    extraChangesEmpty env
      ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g))
      (p.funcs.map fun g => gprMask (Lir.Conv.resultRegs.take g.results))
      (gprMask X86.SysV.callerSaved.toList)
      f fn l a = (extraChanges p env f fn l a).isEmpty := by
  let allowed := allowedChanges env fn f
  have hcm : ∀ g, (if h : g < ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g)).size then
      ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g))[g]
      else gprMask (env.clobbers g)) = gprMask (env.clobbers g) := by
    intro g
    split
    · simp [Array.getElem_map, Array.getElem_range]
    · rfl
  have htm : ∀ g, (if h : g < (p.funcs.map fun g => gprMask (Lir.Conv.resultRegs.take g.results)).size then
      (p.funcs.map fun g => gprMask (Lir.Conv.resultRegs.take g.results))[g]
      else 0) = gprMask (Lir.Conv.resultRegs.take ((resultsOf p g).getD 0)) := by
    intro g
    split
    · rename_i h
      have hlt : g < p.funcs.size := by simpa using h
      simp [Array.getElem_map, resultsOf, Array.getElem?_eq_getElem hlt]
    · rename_i h
      have hge : ¬ g < p.funcs.size := by simpa using h
      rw [resultsOf, Array.getElem?_eq_none (Nat.le_of_not_lt hge)]; rfl
  have hwrites : (a.writes.all fun r => l.saved.contains r || ((gprMask allowed &&& gprBit r) != 0)) =
      (a.writes.filter (!l.saved.contains ·)).all allowed.contains := by
    induction a.writes with
    | nil => rfl
    | cons r rs ih =>
        simp only [List.all_cons, List.filter_cons, gprBit_and_ne_zero, gprMask_getLsbD]
        cases l.saved.contains r <;> simp
  have hchk : (!FrameLayout.checked a l || ((gprMask allowed &&& gprBit .r11) != 0)) =
      (if FrameLayout.checked a l then [X86.GPR.r11] else []).all allowed.contains := by
    rw [gprBit_and_ne_zero, gprMask_getLsbD]
    cases FrameLayout.checked a l <;> simp
  have hcallBody : ∀ (is : List (Inst Loc)),
      (is.all fun i => match i with
        | .call g _ _ => (gprMask (env.clobbers g) &&& ~~~gprMask allowed) == 0
        | .externCall _ _ _ => (gprMask X86.SysV.callerSaved.toList &&& ~~~gprMask allowed) == 0
        | _ => true) =
      (((is.filterMap (fun | .call fn _ _ => some fn | _ => none)).flatMap env.clobbers).all allowed.contains &&
        ((is.flatMap (fun | .externCall _ _ _ => X86.SysV.callerSaved.toList | _ => [])).all allowed.contains)) := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
        rw [List.all_cons, List.filterMap_cons, List.flatMap_cons, ih]
        cases i with
        | call g _ _ =>
            simp only [List.flatMap_cons, List.all_append, gprMask_subset, List.nil_append, Bool.and_assoc]
        | externCall _ _ _ =>
            simp only [List.all_append, gprMask_subset, Bool.and_left_comm]
        | _ =>
            simp only [List.nil_append, Bool.true_and]
  have hblocks :
      (f.blocks.all fun b =>
        b.body.all (fun
          | .call g _ _ =>
              let cm := if h : g < ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g)).size then
                ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g))[g]
                else gprMask (env.clobbers g)
              (cm &&& ~~~gprMask allowed) == 0
          | .externCall _ _ _ =>
              (gprMask X86.SysV.callerSaved.toList &&& ~~~gprMask allowed) == 0
          | _ => true) &&
        match b.term with
        | .tail g _ =>
            let cm := if h : g < ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g)).size then
              ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g))[g]
              else gprMask (env.clobbers g)
            let tm := if h : g < (p.funcs.map fun g => gprMask (Lir.Conv.resultRegs.take g.results)).size then
              (p.funcs.map fun g => gprMask (Lir.Conv.resultRegs.take g.results))[g]
              else 0
            ((cm ||| tm) &&& ~~~gprMask allowed) == 0
        | _ => true) =
      (((callees f).flatMap env.clobbers).all allowed.contains &&
        ((externClobbers f).all allowed.contains &&
          (tailResults p f).all allowed.contains)) := by
    unfold callees externClobbers tailResults
    rw [List.flatMap_assoc, List.all_flatMap, List.all_flatMap, List.all_flatMap, all_and_all, all_and_all, ← Array.all_toList]
    apply list_all_congr_left
    intro b _
    have hb1 : (b.body.all fun i => match i with
        | .call g _ _ =>
            let cm := if h : g < ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g)).size then
              ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g))[g]
              else gprMask (env.clobbers g)
            (cm &&& ~~~gprMask allowed) == 0
        | .externCall _ _ _ =>
            (gprMask X86.SysV.callerSaved.toList &&& ~~~gprMask allowed) == 0
        | _ => true) =
        (((b.body.toList.filterMap (fun | .call g _ _ => some g | _ => none)).flatMap env.clobbers).all allowed.contains &&
          ((b.body.toList.flatMap (fun | .externCall _ _ _ => X86.SysV.callerSaved.toList | _ => [])).all allowed.contains)) := by
      rw [← Array.all_toList, ← hcallBody b.body.toList]
      apply list_all_congr_left
      intro i _
      cases i with
      | call g _ _ => simp only [hcm]
      | _ => rfl
    rw [List.flatMap_append, List.all_append, hb1]
    cases b.term with
    | tail g _ =>
        simp only [hcm, htm, uint32_or_and_eq_zero, gprMask_subset, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Bool.and_assoc, Bool.and_left_comm]
    | _ => simp
  unfold extraChangesEmpty extraChanges mayChange
  dsimp only
  rw [isEmpty_append, filter_isEmpty_eq_all, filter_isEmpty_eq_all,
      List.all_append, List.all_append, List.all_append, List.all_append,
      hwrites, hchk, hblocks, gprMask_subset]
  simp only [Bool.and_assoc]
  rfl

private def aritiesOkFast (p : LProgram) (f : Func Loc) : Bool :=
  f.blocks.all fun b =>
    b.body.all (fun
      | .call g _ rets => resultsOf p g == some rets.length
      | .externCall id args rets =>
          match p.externs[id]? with
          | some blob => blob.wellFormed && args.length == blob.arity && rets.length == blob.results
          | none => false
      | _ => true) &&
      match b.term with
      | .ret vs => vs.length == f.results
      | .tail g _ => resultsOf p g == some f.results
      | _ => true

private theorem aritiesOkFast_eq (p : LProgram) (f : Func Loc) :
    aritiesOkFast p f = aritiesOk p f := by
  unfold aritiesOkFast aritiesOk
  simp only [Array.all_toList]

private def usesRbpFast (f : Func Loc) : Bool :=
  f.params.contains (.reg .rbp) ||
  f.blocks.any fun b =>
    b.params.contains (.reg .rbp) ||
    b.body.any (fun i => i.uses.contains (.reg .rbp) || i.defs.contains (.reg .rbp)) ||
    b.term.uses.contains (.reg .rbp) || b.term.defs.contains (.reg .rbp) ||
    b.term.edgeUses.contains (.reg .rbp)

private theorem usesRbpFast_eq (f : Func Loc) :
    usesRbpFast f = usesRbp f := by
  unfold usesRbpFast usesRbp
  simp only [Array.any_toList]

private structure FnCheck where
  func : Func Loc
  fn : FunId
  layout : FrameLayout
  facts : Facts
  layoutOk : Bool
  extraOk : Bool
  arityOk : Bool
  rbpBad : Bool
  nBlocks : Nat

private def FnCheck.toTuple (c : FnCheck) : Func Loc × FunId × FrameLayout × Facts :=
  (c.func, c.fn, c.layout, c.facts)

private def placeFuncsWithCount (fns : List FnCheck) (next : Nat) : List (Placed × Nat) × Nat :=
  let r := fns.foldl (init := (([] : List (Placed × Nat)), next)) fun p e =>
    ((({ func := e.func, fn := e.fn, layout := e.layout, facts := e.facts, start := p.2 } : Placed), e.nBlocks) :: p.1,
     p.2 + e.nBlocks)
  (r.1.reverse, r.2)

private theorem placeFuncsWithCount_foldl (fns : List FnCheck)
    (hnb : ∀ c ∈ fns, c.nBlocks = funcBlocks c.func c.layout c.facts)
    (acc : List (Placed × Nat)) (next : Nat) :
    let r := fns.foldl (init := (acc, next)) fun p e =>
      ((({ func := e.func, fn := e.fn, layout := e.layout, facts := e.facts, start := p.2 } : Placed), e.nBlocks) :: p.1,
       p.2 + e.nBlocks)
    let s := (fns.map FnCheck.toTuple).foldl (init := (acc.map Prod.fst, next)) fun p e =>
      (({ func := e.1, fn := e.2.1, layout := e.2.2.1, facts := e.2.2.2, start := p.2 } : Placed) :: p.1,
       p.2 + funcBlocks e.1 e.2.2.1 e.2.2.2)
    r.1.map Prod.fst = s.1 ∧ r.2 = s.2 ∧
      ((∀ x ∈ acc, x.2 = funcBlocks x.1.func x.1.layout x.1.facts) →
        ∀ x ∈ r.1, x.2 = funcBlocks x.1.func x.1.layout x.1.facts) := by
  induction fns generalizing acc next with
  | nil =>
      exact ⟨rfl, rfl, fun h x hx => h x hx⟩
  | cons c cs ih =>
      simp only [List.map_cons, List.foldl_cons, FnCheck.toTuple]
      have hc : c.nBlocks = funcBlocks c.func c.layout c.facts := hnb c List.mem_cons_self
      have hcs : ∀ x ∈ cs, x.nBlocks = funcBlocks x.func x.layout x.facts :=
        fun x hx => hnb x (List.mem_cons_of_mem _ hx)
      rw [hc]
      have hih := ih hcs
        ((({ func := c.func, fn := c.fn, layout := c.layout, facts := c.facts, start := next } : Placed),
          funcBlocks c.func c.layout c.facts) :: acc)
        (next + funcBlocks c.func c.layout c.facts)
      refine ⟨hih.1, hih.2.1, fun hacc => hih.2.2 fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact hacc x hx

private theorem placeFuncsWithCount_eq (fns : List FnCheck)
    (hnb : ∀ c ∈ fns, c.nBlocks = funcBlocks c.func c.layout c.facts) (next : Nat) :
    (placeFuncsWithCount fns next).1.map Prod.fst = (placeFuncs (fns.map FnCheck.toTuple) next).1 ∧
    (placeFuncsWithCount fns next).2 = (placeFuncs (fns.map FnCheck.toTuple) next).2 ∧
    ∀ x ∈ (placeFuncsWithCount fns next).1, x.2 = funcBlocks x.1.func x.1.layout x.1.facts := by
  have h := placeFuncsWithCount_foldl fns hnb [] next
  unfold placeFuncsWithCount placeFuncs
  simp only [List.map_nil] at h
  dsimp only at h ⊢
  refine ⟨by rw [List.map_reverse, h.1], h.2.1, fun x hx => ?_⟩
  exact h.2.2 (fun _ hmem => by cases hmem) x (List.mem_reverse.1 hx)

private def coldBlocksAux (blocks : Array (Block Loc)) (base : Nat) (i : Nat) (acc : List Nat) : List Nat :=
  if h : i < blocks.size then
    let acc' := if blocks[i].cold then (base + i) :: acc else acc
    coldBlocksAux blocks base (i + 1) acc'
  else acc.reverse
termination_by blocks.size - i

private theorem coldBlocksAux_eq (blocks : Array (Block Loc)) (base : Nat) (i : Nat) (acc : List Nat) :
    coldBlocksAux blocks base i acc =
      acc.reverse ++ ((blocks.toList.drop i).zipIdx i).filterMap fun (b, l) =>
        if b.cold then some (base + l) else none := by
  unfold coldBlocksAux
  by_cases hlt : i < blocks.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : blocks.toList.drop i = blocks[i] :: blocks.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      rfl
    rw [hdrop, List.zipIdx_cons, List.filterMap_cons]
    cases hc : blocks[i].cold with
    | true =>
        simp only [↓reduceIte, coldBlocksAux_eq blocks base (i + 1), List.reverse_cons,
          List.append_assoc, List.singleton_append]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, coldBlocksAux_eq blocks base (i + 1)]
  · simp only [hlt, ↓reduceDIte]
    have hge : blocks.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
    simp [List.drop_eq_nil_of_le hge]
termination_by blocks.size - i

private def emitPlacedOne (entries : NatMap (Nat × Nat))
    (externMap : Nat → Option (Nat × X86.ExternBlob)) (total : Nat) (pl : Placed) (nBlocks : Nat) :
    Except Error (List X86.Block × Bool × X86.Layout.Group) :=
  match (emitFunc entries 0 pl.func pl.layout pl.facts pl.start externMap).mapError (Error.func pl.fn) with
  | .error e => .error e
  | .ok blks =>
      let shift := nBlocks - pl.func.blocks.size
      let cold := coldBlocksAux pl.func.blocks (pl.start + shift) 0 []
      .ok (blks, blks.all (X86.Block.wellFormedK total),
        { start := pl.start, count := nBlocks, entry := some pl.start, cold })

private def sequenceExceptAux {ε α : Type} : List (Except ε α) → List α → Except ε (List α)
  | [], acc => .ok acc.reverse
  | .error e :: _, _ => .error e
  | .ok a :: rest, acc => sequenceExceptAux rest (a :: acc)

private theorem sequenceExceptAux_eq {ε α β : Type} (xs : List α) (f : α → Except ε β) (acc : List β) :
    sequenceExceptAux (xs.map f) acc =
      match xs.mapM f with
      | .error e => .error e
      | .ok ys => .ok (acc.reverse ++ ys) := by
  induction xs generalizing acc with
  | nil => simp [sequenceExceptAux, pure, Except.pure]
  | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons]
      cases hx : f x with
      | error e => simp [sequenceExceptAux, bind, Except.bind]
      | ok a =>
          simp only [sequenceExceptAux, bind, Except.bind, pure, Except.pure]
          rw [ih (a :: acc)]
          cases xs.mapM f with
          | error e => rfl
          | ok ys => simp [List.reverse_cons, List.append_assoc]

private theorem mapM_emitPlacedOne (entries : NatMap (Nat × Nat))
    (externMap : Nat → Option (Nat × X86.ExternBlob)) (total : Nat)
    (xs : List (Placed × Nat)) (hnb : ∀ x ∈ xs, x.2 = funcBlocks x.1.func x.1.layout x.1.facts) :
    xs.mapM (fun (pl, nb) => emitPlacedOne entries externMap total pl nb) =
      match (xs.map Prod.fst).mapM (fun pl => (emitFunc entries 0 pl.func pl.layout pl.facts pl.start externMap).mapError (Error.func pl.fn)) with
      | .error e => .error e
      | .ok funcCode =>
          .ok ((funcCode.zip (xs.map Prod.fst)).map fun (blks, pl) =>
            (blks, blks.all (X86.Block.wellFormedK total),
              { start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                entry := some pl.start, cold := coldBlocks pl })) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨pl, nb⟩ := x
      have hpl : nb = funcBlocks pl.func pl.layout pl.facts := hnb (pl, nb) List.mem_cons_self
      have hrest : ∀ y ∈ xs, y.2 = funcBlocks y.1.func y.1.layout y.1.facts :=
        fun y hy => hnb y (List.mem_cons_of_mem _ hy)
      simp only [List.mapM_cons, List.map_cons]
      rw [ih hrest]
      change (emitPlacedOne entries externMap total pl nb) >>= _ = _
      unfold emitPlacedOne
      cases he : (emitFunc entries 0 pl.func pl.layout pl.facts pl.start externMap).mapError (Error.func pl.fn) with
      | error e => simp [bind, Except.bind]
      | ok blks =>
          simp only [bind, Except.bind]
          cases (xs.map Prod.fst).mapM (fun pl => (emitFunc entries 0 pl.func pl.layout pl.facts pl.start externMap).mapError (Error.func pl.fn)) with
          | error e => rfl
          | ok restBlks =>
              have hshift : nb - pl.func.blocks.size = headerBlocks pl.func pl.layout pl.facts := by
                rw [hpl, funcBlocks, Nat.add_sub_cancel]
              have hcold : coldBlocksAux pl.func.blocks (pl.start + (nb - pl.func.blocks.size)) 0 [] =
                  coldBlocks pl := by
                rw [hshift, coldBlocksAux_eq]
                simp [coldBlocks, Nat.add_assoc]
              rw [hcold, hpl]; rfl

private def appendListToArray {α : Type} (arr : Array α) (xs : List α) : Array α :=
  xs.foldl Array.push arr

private theorem appendListToArray_toList {α : Type} (arr : Array α) (xs : List α) :
    (appendListToArray arr xs).toList = arr.toList ++ xs := by
  induction xs generalizing arr with
  | nil => simp [appendListToArray]
  | cons x xs ih =>
      simp only [appendListToArray, List.foldl_cons] at ih ⊢
      rw [ih, Array.toList_push, List.append_assoc, List.singleton_append]

private def appendListsToArray {α : Type} (arr : Array α) (xss : List (List α)) : Array α :=
  xss.foldl appendListToArray arr

private theorem appendListsToArray_toList {α : Type} (arr : Array α) (xss : List (List α)) :
    (appendListsToArray arr xss).toList = arr.toList ++ xss.flatten := by
  induction xss generalizing arr with
  | nil => simp [appendListsToArray]
  | cons xs xss ih =>
      simp only [appendListsToArray, List.foldl_cons, List.flatten_cons] at ih ⊢
      rw [ih, appendListToArray_toList, List.append_assoc]

private theorem list_find?_map {α β : Type} (f : α → β) (q : β → Bool) (xs : List α) :
    (xs.map f).find? q = (xs.find? (fun x => q (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases q (f x) <;> simp [ih]

private theorem mapM_except_length {ε α β : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; rfl
  | cons x xs ih =>
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
      cases h1 : f x with
      | error e => simp [h1] at h
      | ok b =>
          simp only [h1] at h
          cases h2 : xs.mapM f with
          | error e => simp [h2] at h
          | ok bs =>
              simp only [h2, Except.ok.injEq] at h
              subst h
              simp [ih h2]

/-- Parallel and bitmask-accelerated compiled twin of `Stacking.run` (`run_csimp`).
Runs per-function facts/layout/clobber/arity/`rbp` validation and `emitFunc` /
`wellFormedK` / `coldBlocks` emission across cores via `Task.spawn`, preserves
exact deterministic error priority and first-failing function order, and assembles
the program block array directly without intermediate flattened lists. -/
private def checkRbpFast (env : Xl.Env) (fnChecks : List FnCheck) : Except Error Unit :=
  if env.allowRbp then pure ()
  else match fnChecks.find? (fun c => c.rbpBad) with
    | some c => throw (.func c.fn "reserved register IxCC.X86.GPR.rbp")
    | none => pure ()

def runFast (p : LProgram) (layouts : List FrameLayout)
    (reps : FunId → Option (List ArgRep) := fun _ => none) (env : Xl.Env := {}) :
    Except Error Stacked := do
  let funcs := p.funcs.toList.zipIdx
  unless layouts.length == funcs.length do throw (.layouts funcs.length layouts.length)
  let clobMasks : Array UInt32 := (Array.range p.funcs.size).map fun g => gprMask (env.clobbers g)
  let tailMasks : Array UInt32 := p.funcs.map fun f => gprMask (Lir.Conv.resultRegs.take f.results)
  let callerSavedMask : UInt32 := gprMask X86.SysV.callerSaved.toList
  let rawFns : Array ((Func Loc × FunId) × FrameLayout) := (funcs.zip layouts).toArray
  let fnChecksArr : Array FnCheck := parMapArr rawFns fun ((f, fn), l) =>
    let a := f.facts
    { func := f, fn, layout := l, facts := a
      layoutOk := l.check a
      extraOk := extraChangesEmpty env clobMasks tailMasks callerSavedMask f fn l a
      arityOk := aritiesOkFast p f
      rbpBad := if env.allowRbp then false else usesRbpFast f
      nBlocks := funcBlocks f l a }
  let fnChecks := fnChecksArr.toList
  match fnChecks.find? (fun c => !c.layoutOk) with
  | some c => throw (Error.layout c.fn)
  | none => pure ()
  match fnChecks.find? (fun c => !c.extraOk) with
  | some c => throw (.clobbers c.fn (extraChanges p env c.func c.fn c.layout c.facts))
  | none => pure ()
  match fnChecks.find? (fun c => !c.arityOk) with
  | some c => throw (.arity c.fn)
  | none => pure ()
  checkRbpFast env fnChecks
  let checkedFns := fnChecks.map FnCheck.toTuple
  let exports := exportsOf reps checkedFns
  let (wrappers, next) := placeExports exports
  let (placedWithCount, funcEnd) := placeFuncsWithCount fnChecks next
  let usedExts := usedExterns p
  let total := funcEnd + usedExts.length
  unless total < 2 ^ 32 do throw (.tooLarge total)
  let placed := placedWithCount.map Prod.fst
  let entries := entriesOf placed
  let externMap := externBlocksOf funcEnd usedExts
  let wrapperCode ← (wrappers.zip exports).mapM fun (w, (_, _, _, f)) => wrapperOf entries w f
  let emittedArr := parMapArr placedWithCount.toArray fun (pl, nb) => emitPlacedOne entries externMap total pl nb
  let emitted ← sequenceExceptAux emittedArr.toList []
  let externBlks := externBlockList usedExts
  let some main := wrappers.find? (·.fn == p.main) | throw .noEntry
  let exitBlks := exitGroup 0
  let funcBlks := emitted.map (·.1)
  let blocks := appendListToArray (appendListsToArray (appendListsToArray (appendListToArray (Array.mkEmpty total) exitBlks) wrapperCode) funcBlks) externBlks
  let program : X86.Program := { blocks, entry := UInt32.ofNat main.start }
  let wfOk :=
    match blocks.size == total with
    | true =>
        !blocks.isEmpty && decide (total < 2 ^ 32) && decide (program.entry.toNat < total) &&
        exitBlks.all (X86.Block.wellFormedK total) &&
        wrapperCode.all (·.all (X86.Block.wellFormedK total)) &&
        emitted.all (·.2.1) &&
        externBlks.all (X86.Block.wellFormedK total)
    | false =>
        program.wellFormedK
  unless wfOk do throw .malformed
  let groups :=
    (wrappers.map fun w => { start := w.start, count := wrapperBlocks w.reps, entry := some w.start }) ++
    (emitted.map (·.2.2)) ++
    [{ start := 0, count := exitBlocks, cold := (List.range exitBlocks).map (0 + ·) }] ++
    externGroups funcEnd usedExts
  pure {
    program
    shape := { groups, roots := wrappers.map (·.start) }
    exports := wrappers.map fun w => { fn := w.fn, symbol := w.symbol, block := w.start } }

theorem run_eq_fast (p : LProgram) (layouts : List FrameLayout)
    (reps : FunId → Option (List ArgRep)) (env : Xl.Env) :
    run p layouts reps env = runFast p layouts reps env := by
  unfold run runFast
  dsimp only
  by_cases hlen : (layouts.length == (p.funcs.toList.zipIdx).length) = true
  · simp only [hlen, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    have hfnChecks :
        (parMapArr ((p.funcs.toList.zipIdx.zip layouts).toArray) fun ((f, fn), l) =>
          let a := f.facts
          ({ func := f, fn := fn, layout := l, facts := a
             layoutOk := l.check a
             extraOk := extraChangesEmpty env
               ((Array.range p.funcs.size).map fun g => gprMask (env.clobbers g))
               (p.funcs.map fun g => gprMask (Lir.Conv.resultRegs.take g.results))
               (gprMask X86.SysV.callerSaved.toList) f fn l a
             arityOk := aritiesOkFast p f
             rbpBad := if env.allowRbp then false else usesRbpFast f
             nBlocks := funcBlocks f l a } : FnCheck)).toList =
        (p.funcs.toList.zipIdx.zip layouts).map fun ((f, fn), l) =>
          let a := f.facts
          ({ func := f, fn := fn, layout := l, facts := a
             layoutOk := l.check a
             extraOk := (extraChanges p env f fn l a).isEmpty
             arityOk := aritiesOk p f
             rbpBad := if env.allowRbp then false else usesRbp f
             nBlocks := funcBlocks f l a } : FnCheck) := by
      rw [parMapArr_eq, Array.toList_map, List.toList_toArray]
      apply List.map_congr_left
      intro x _
      rcases x with ⟨⟨f, fn⟩, l⟩
      simp only [extraChangesEmpty_eq, aritiesOkFast_eq, usesRbpFast_eq]
    rw [hfnChecks]
    generalize hfnDef :
      ((p.funcs.toList.zipIdx.zip layouts).map fun ((f, fn), l) =>
        let a := f.facts
        ({ func := f, fn := fn, layout := l, facts := a
           layoutOk := l.check a
           extraOk := (extraChanges p env f fn l a).isEmpty
           arityOk := aritiesOk p f
           rbpBad := if env.allowRbp then false else usesRbp f
           nBlocks := funcBlocks f l a } : FnCheck)) = fnChecks
    have hchecked : fnChecks.map FnCheck.toTuple = withLayouts p layouts := by
      rw [← hfnDef]
      simp only [withLayouts, List.map_map]
      apply List.map_congr_left
      intro x _
      rcases x with ⟨⟨f, fn⟩, l⟩
      rfl
    have hnb : ∀ c ∈ fnChecks, c.nBlocks = funcBlocks c.func c.layout c.facts := by
      intro c hc
      rw [← hfnDef] at hc
      obtain ⟨⟨⟨f, fn⟩, l⟩, _, rfl⟩ := List.mem_map.1 hc
      rfl
    have hfindLayout :
        (withLayouts p layouts).find? (fun (_, _, l, a) => !l.check a) =
          (fnChecks.find? (fun c => !c.layoutOk)).map FnCheck.toTuple := by
      rw [← hchecked, list_find?_map]
      congr 1
      apply list_find?_congr_left
      intro c hc
      rw [← hfnDef] at hc
      obtain ⟨⟨⟨f, fn⟩, l⟩, _, rfl⟩ := List.mem_map.1 hc
      rfl
    rw [hfindLayout]
    cases hf1 : fnChecks.find? (fun c => !c.layoutOk) with
    | some c => simp only [Option.map_some, FnCheck.toTuple]; rfl
    | none =>
        simp only [Option.map_none]
        have hfindExtra :
            (withLayouts p layouts).find? (fun (f, fn, l, a) => !(extraChanges p env f fn l a).isEmpty) =
              (fnChecks.find? (fun c => !c.extraOk)).map FnCheck.toTuple := by
          rw [← hchecked, list_find?_map]
          congr 1
          apply list_find?_congr_left
          intro c hc
          rw [← hfnDef] at hc
          obtain ⟨⟨⟨f, fn⟩, l⟩, _, rfl⟩ := List.mem_map.1 hc
          rfl
        rw [hfindExtra]
        cases hf2 : fnChecks.find? (fun c => !c.extraOk) with
        | some c => simp only [Option.map_some, FnCheck.toTuple]; rfl
        | none =>
            simp only [Option.map_none]
            have hfindArity :
                (withLayouts p layouts).find? (fun (f, _, _, _) => !aritiesOk p f) =
                  (fnChecks.find? (fun c => !c.arityOk)).map FnCheck.toTuple := by
              rw [← hchecked, list_find?_map]
              congr 1
              apply list_find?_congr_left
              intro c hc
              rw [← hfnDef] at hc
              obtain ⟨⟨⟨f, fn⟩, l⟩, _, rfl⟩ := List.mem_map.1 hc
              rfl
            rw [hfindArity]
            cases hf3 : fnChecks.find? (fun c => !c.arityOk) with
            | some c => simp only [Option.map_some, FnCheck.toTuple]; rfl
            | none =>
                simp only [Option.map_none]
                have hrbp : checkRbp env (withLayouts p layouts) = checkRbpFast env fnChecks := by
                  unfold checkRbp checkRbpFast
                  cases hallow : env.allowRbp with
                  | true => rfl
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hfRbp :
                          (withLayouts p layouts).find? (fun (f, _, _, _) => usesRbp f) =
                            (fnChecks.find? (fun c => c.rbpBad)).map FnCheck.toTuple := by
                        rw [← hchecked, list_find?_map]
                        apply congrArg (Option.map FnCheck.toTuple)
                        apply list_find?_congr_left
                        intro c hc
                        rw [← hfnDef] at hc
                        obtain ⟨⟨⟨f, fn⟩, l⟩, _, rfl⟩ := List.mem_map.1 hc
                        simp [FnCheck.toTuple, hallow]
                      rw [hfRbp]
                      cases fnChecks.find? (fun c => c.rbpBad) <;> rfl
                rw [hrbp]
                cases hrbpRes : checkRbpFast env fnChecks with
                | error e => rfl
                | ok u =>
                    simp only [hchecked]
                    obtain ⟨hplacedEq, htotalEq, hplacedNb⟩ :=
                      placeFuncsWithCount_eq fnChecks hnb (placeExports (exportsOf reps (withLayouts p layouts))).2
                    rw [hchecked] at hplacedEq htotalEq
                    have hpwc : placeFuncsWithCount fnChecks (placeExports (exportsOf reps (withLayouts p layouts))).2 =
                        ((placeFuncsWithCount fnChecks (placeExports (exportsOf reps (withLayouts p layouts))).2).1,
                         (placeFuncs (withLayouts p layouts) (placeExports (exportsOf reps (withLayouts p layouts))).2).2) := by
                      rw [← htotalEq]
                    rw [hpwc]
                    dsimp only
                    rw [hplacedEq]
                    by_cases htot : (placeFuncs (withLayouts p layouts) (placeExports (exportsOf reps (withLayouts p layouts))).2).2 + (usedExterns p).length < 2 ^ 32
                    · simp only [htot, ↓reduceIte]
                      cases hwc : ((placeExports (exportsOf reps (withLayouts p layouts))).1.zip
                          (exportsOf reps (withLayouts p layouts))).mapM
                          (fun (w, (_, _, _, f)) => wrapperOf (entriesOf (placeFuncs (withLayouts p layouts)
                            (placeExports (exportsOf reps (withLayouts p layouts))).2).1) w f) with
                      | error e => rfl
                      | ok wrapperCode =>
                          dsimp only
                          rw [parMapArr_eq, Array.toList_map, List.toList_toArray,
                              sequenceExceptAux_eq, mapM_emitPlacedOne _ _ _ _ hplacedNb, hplacedEq]
                          cases hfc : (placeFuncs (withLayouts p layouts)
                              (placeExports (exportsOf reps (withLayouts p layouts))).2).1.mapM
                              (fun pl => (emitFunc (entriesOf (placeFuncs (withLayouts p layouts)
                                (placeExports (exportsOf reps (withLayouts p layouts))).2).1) 0
                                pl.func pl.layout pl.facts pl.start
                                (externBlocksOf (placeFuncs (withLayouts p layouts)
                                  (placeExports (exportsOf reps (withLayouts p layouts))).2).2 (usedExterns p))).mapError (Error.func pl.fn)) with
                          | error e => rfl
                          | ok funcCode =>
                              simp only [List.reverse_nil, List.nil_append]
                              cases hmain : (placeExports (exportsOf reps (withLayouts p layouts))).1.find? (·.fn == p.main) with
                              | none => rfl
                              | some main =>
                                  dsimp only
                                  let funcEnd := (placeFuncs (withLayouts p layouts)
                                    (placeExports (exportsOf reps (withLayouts p layouts))).2).2
                                  let total := funcEnd + (usedExterns p).length
                                  have hlenEq : funcCode.length =
                                      (placeFuncs (withLayouts p layouts)
                                        (placeExports (exportsOf reps (withLayouts p layouts))).2).1.length :=
                                    mapM_except_length hfc
                                  have hmap1 :
                                      ((funcCode.zip (placeFuncs (withLayouts p layouts)
                                        (placeExports (exportsOf reps (withLayouts p layouts))).2).1).map
                                        (fun (blks, pl) =>
                                          (blks, blks.all (X86.Block.wellFormedK total),
                                            ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                               entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group)))).map (·.1) =
                                      funcCode := by
                                    rw [List.map_map]
                                    have hfn : ((fun x : List X86.Block × Bool × X86.Layout.Group => x.1) ∘
                                        fun (blks, pl) =>
                                          (blks, blks.all (X86.Block.wellFormedK total),
                                            ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                               entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group))) =
                                        Prod.fst := by
                                      funext ⟨_, _⟩; rfl
                                    rw [hfn]
                                    exact List.map_fst_zip (by omega)
                                  have hmap3 :
                                      ((funcCode.zip (placeFuncs (withLayouts p layouts)
                                        (placeExports (exportsOf reps (withLayouts p layouts))).2).1).map
                                        (fun (blks, pl) =>
                                          (blks, blks.all (X86.Block.wellFormedK total),
                                            ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                               entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group)))).map (·.2.2) =
                                      (placeFuncs (withLayouts p layouts)
                                        (placeExports (exportsOf reps (withLayouts p layouts))).2).1.map fun pl =>
                                          ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                             entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group) := by
                                    rw [List.map_map]
                                    have hsnd : (funcCode.zip (placeFuncs (withLayouts p layouts)
                                        (placeExports (exportsOf reps (withLayouts p layouts))).2).1).map Prod.snd =
                                        (placeFuncs (withLayouts p layouts)
                                          (placeExports (exportsOf reps (withLayouts p layouts))).2).1 :=
                                      List.map_snd_zip (by omega)
                                    have hfn : ((fun x : List X86.Block × Bool × X86.Layout.Group => x.2.2) ∘
                                        fun (blks, pl) =>
                                          (blks, blks.all (X86.Block.wellFormedK total),
                                            ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                               entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group))) =
                                        (fun pl : Placed =>
                                          ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                             entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group)) ∘ Prod.snd := by
                                      funext ⟨_, _⟩; rfl
                                    rw [hfn, ← List.map_map, hsnd]
                                  have hblks :
                                      appendListToArray (appendListsToArray (appendListsToArray (appendListToArray
                                        (Array.mkEmpty total)
                                        (exitGroup 0)) wrapperCode) funcCode) (externBlockList (usedExterns p)) =
                                      (exitGroup 0 ++ wrapperCode.flatten ++ funcCode.flatten ++ externBlockList (usedExterns p)).toArray := by
                                    apply Array.ext'
                                    rw [appendListToArray_toList, appendListsToArray_toList,
                                        appendListsToArray_toList, appendListToArray_toList]
                                    simp
                                  dsimp only [total, funcEnd] at hmap1 hmap3 hblks
                                  simp only [hmap1, hblks]
                                  let prog : X86.Program :=
                                    { blocks := (exitGroup 0 ++ wrapperCode.flatten ++ funcCode.flatten ++ externBlockList (usedExterns p)).toArray
                                      entry := UInt32.ofNat main.start }
                                  have hwf :
                                      (match prog.blocks.size == total with
                                       | true =>
                                           !prog.blocks.isEmpty && decide (total < 2 ^ 32) &&
                                             decide (prog.entry.toNat < total) &&
                                           (exitGroup 0).all (X86.Block.wellFormedK total) &&
                                           wrapperCode.all (·.all (X86.Block.wellFormedK total)) &&
                                           ((funcCode.zip (placeFuncs (withLayouts p layouts)
                                             (placeExports (exportsOf reps (withLayouts p layouts))).2).1).map
                                             (fun (blks, pl) =>
                                               (blks, blks.all (X86.Block.wellFormedK total),
                                                 ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                                    entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group)))).all (·.2.1) &&
                                           (externBlockList (usedExterns p)).all (X86.Block.wellFormedK total)
                                       | false => prog.wellFormedK) = prog.wellFormedK := by
                                    cases hsz : (prog.blocks.size == total) with
                                    | false => rfl
                                    | true =>
                                      have hszEq : prog.blocks.size = total := beq_iff_eq.1 hsz
                                      have hwfFunc :
                                          ((funcCode.zip (placeFuncs (withLayouts p layouts)
                                            (placeExports (exportsOf reps (withLayouts p layouts))).2).1).map
                                            (fun (blks, pl) =>
                                              (blks, blks.all (X86.Block.wellFormedK total),
                                                ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                                   entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group)))).all (·.2.1) =
                                          funcCode.all (·.all (X86.Block.wellFormedK total)) := by
                                        rw [List.all_map]
                                        have hfst : (funcCode.zip (placeFuncs (withLayouts p layouts)
                                            (placeExports (exportsOf reps (withLayouts p layouts))).2).1).map Prod.fst =
                                            funcCode := List.map_fst_zip (by omega)
                                        have hfn : ((fun x : List X86.Block × Bool × X86.Layout.Group => x.2.1) ∘
                                            fun (blks, pl) =>
                                              (blks, blks.all (X86.Block.wellFormedK total),
                                                ({ start := pl.start, count := funcBlocks pl.func pl.layout pl.facts,
                                                   entry := some pl.start, cold := coldBlocks pl } : X86.Layout.Group))) =
                                            (fun blks : List X86.Block => blks.all (X86.Block.wellFormedK total)) ∘ Prod.fst := by
                                          funext ⟨_, _⟩; rfl
                                        rw [hfn, ← List.all_map, hfst]
                                      rw [hwfFunc]
                                      unfold X86.Program.wellFormedK
                                      dsimp only
                                      have hblksLen : prog.blocks.toList.length = total := by
                                        simpa using hszEq
                                      have hisEmpty : prog.blocks.isEmpty = prog.blocks.toList.isEmpty := by
                                        simp [Array.isEmpty_toList]
                                      rw [hblksLen, hisEmpty]
                                      have hprogList : prog.blocks.toList =
                                          exitGroup 0 ++ wrapperCode.flatten ++ funcCode.flatten ++ externBlockList (usedExterns p) := by
                                        simp [prog]
                                      rw [hprogList, List.all_append, List.all_append, List.all_append,
                                          List.all_flatten, List.all_flatten]
                                      simp only [Bool.and_assoc]
                                  dsimp only [prog, total, funcEnd] at hwf
                                  simp only [htot] at hwf
                                  simp only [hwf, hmap3]
                                  rfl
                    · simp only [htot, ↓reduceIte]; rfl
  · simp only [hlen]; rfl

@[csimp] theorem run_csimp : @run = @runFast := by
  funext p layouts reps env
  exact run_eq_fast p layouts reps env

/-! ## Deterministic LPT-Weighted Parallel Stacking (`producePar`, `runPar`) -/

/-- **Deterministic LPT-weighted parallel frame layout production (`producePar`)**:
computes `FrameLayout.produce f.facts` for every function in `p` across `workers`
threads weighted by `lfuncWeight` (largest functions scheduled first). -/
def producePar (workers : Nat) (p : LProgram) : List FrameLayout :=
  (parMapArrWeighted workers lfuncWeight p.funcs fun f => FrameLayout.produce f.facts).toList

/-- **Kernel-proved propositional equality (`producePar_eq_produce`)**: for every
worker count `workers` and `LProgram` `p`, `producePar workers p = produce p`. -/
theorem producePar_eq_produce (workers : Nat) (p : LProgram) :
    producePar workers p = produce p := by
  unfold producePar produce
  rw [parMapArrWeighted_eq, Array.toList_map]

/-- **Deterministic LPT-weighted parallel stacking (`runPar`)**: runs per-function
layout/clobber/arity/`rbp` checks AND `emitFunc` / `wellFormedK` / `coldBlocks`
emission across a bounded `workers`-thread LPT pool weighted by `lfuncWeight`,
then deterministically assembles the exact same `X86.Program`, `Layout.Shape`,
and `Export` list as `Stacking.run`. -/
def runPar (workers : Nat) (p : LProgram) (layouts : List FrameLayout)
    (reps : FunId → Option (List ArgRep) := fun _ => none) (env : Xl.Env := {}) :
    Except Error Stacked := do
  let funcs := p.funcs.toList.zipIdx
  unless layouts.length == funcs.length do throw (.layouts funcs.length layouts.length)
  let clobMasks : Array UInt32 := (Array.range p.funcs.size).map fun g => gprMask (env.clobbers g)
  let tailMasks : Array UInt32 := p.funcs.map fun f => gprMask (Lir.Conv.resultRegs.take f.results)
  let callerSavedMask : UInt32 := gprMask X86.SysV.callerSaved.toList
  let rawFns : Array ((Func Loc × FunId) × FrameLayout) := (funcs.zip layouts).toArray
  let fnChecksArr : Array FnCheck :=
    parMapArrWeighted workers (fun ((f, _), _) => lfuncWeight f) rawFns fun ((f, fn), l) =>
      let a := f.facts
      { func := f, fn, layout := l, facts := a
        layoutOk := l.check a
        extraOk := extraChangesEmpty env clobMasks tailMasks callerSavedMask f fn l a
        arityOk := aritiesOkFast p f
        rbpBad := if env.allowRbp then false else usesRbpFast f
        nBlocks := funcBlocks f l a }
  let fnChecks := fnChecksArr.toList
  match fnChecks.find? (fun c => !c.layoutOk) with
  | some c => throw (Error.layout c.fn)
  | none => pure ()
  match fnChecks.find? (fun c => !c.extraOk) with
  | some c => throw (.clobbers c.fn (extraChanges p env c.func c.fn c.layout c.facts))
  | none => pure ()
  match fnChecks.find? (fun c => !c.arityOk) with
  | some c => throw (.arity c.fn)
  | none => pure ()
  checkRbpFast env fnChecks
  let checkedFns := fnChecks.map FnCheck.toTuple
  let exports := exportsOf reps checkedFns
  let (wrappers, next) := placeExports exports
  let (placedWithCount, funcEnd) := placeFuncsWithCount fnChecks next
  let usedExts := usedExterns p
  let total := funcEnd + usedExts.length
  unless total < 2 ^ 32 do throw (.tooLarge total)
  let placed := placedWithCount.map Prod.fst
  let entries := entriesOf placed
  let externMap := externBlocksOf funcEnd usedExts
  let wrapperCode ← (wrappers.zip exports).mapM fun (w, (_, _, _, f)) => wrapperOf entries w f
  let emittedArr :=
    parMapArrWeighted workers (fun (pl, _) => lfuncWeight pl.func) placedWithCount.toArray fun (pl, nb) =>
      emitPlacedOne entries externMap total pl nb
  let emitted ← sequenceExceptAux emittedArr.toList []
  let externBlks := externBlockList usedExts
  let some main := wrappers.find? (·.fn == p.main) | throw .noEntry
  let exitBlks := exitGroup 0
  let funcBlks := emitted.map (·.1)
  let blocks := appendListToArray (appendListsToArray (appendListsToArray (appendListToArray (Array.mkEmpty total) exitBlks) wrapperCode) funcBlks) externBlks
  let program : X86.Program := { blocks, entry := UInt32.ofNat main.start }
  let wfOk :=
    match blocks.size == total with
    | true =>
        !blocks.isEmpty && decide (total < 2 ^ 32) && decide (program.entry.toNat < total) &&
        exitBlks.all (X86.Block.wellFormedK total) &&
        wrapperCode.all (·.all (X86.Block.wellFormedK total)) &&
        emitted.all (·.2.1) &&
        externBlks.all (X86.Block.wellFormedK total)
    | false =>
        program.wellFormedK
  unless wfOk do throw .malformed
  let groups :=
    (wrappers.map fun w => { start := w.start, count := wrapperBlocks w.reps, entry := some w.start }) ++
    (emitted.map (·.2.2)) ++
    [{ start := 0, count := exitBlocks, cold := (List.range exitBlocks).map (0 + ·) }] ++
    externGroups funcEnd usedExts
  pure {
    program
    shape := { groups, roots := wrappers.map (·.start) }
    exports := wrappers.map fun w => { fn := w.fn, symbol := w.symbol, block := w.start } }

/-- **Kernel-proved propositional equality (`runPar_eq_run`)**: for every worker
count `workers`, `LProgram` `p`, `layouts`, `reps`, and `env`, LPT-weighted
parallel `runPar` returns the exact same `Except Error Stacked` as `Stacking.run`. -/
theorem runPar_eq_run (workers : Nat) (p : LProgram) (layouts : List FrameLayout)
    (reps : FunId → Option (List ArgRep) := fun _ => none) (env : Xl.Env := {}) :
    runPar workers p layouts reps env = run p layouts reps env := by
  rw [run_eq_fast]
  unfold runPar runFast
  simp only [parMapArrWeighted_eq, parMapArr_eq]

end IxCC.Xv.Stacking
