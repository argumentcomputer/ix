import IxCC.Cfg.Rc.Native
import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.DropDeep
import IxCC.Rt.Rc.Gen.FreeDeep
import IxCC.Rt.Rc.Gen.FreeDeepArr
import IxCC.Rt.Rc.FreeLeaf

/-! # Count-Free Static `free` Lowering, Inlining & Pruning (`IxCC.Cfg.Rc.StaticFree`)

Extends the plain-RC native pipeline with count-free static `free` lowering for programs verified
under deep uniqueness (`Own.Plain.checkDeepOwned`):

* **Layout extension** (appended strictly after `reuseProcs`, keeping every existing runtime index
  `0 .. l.init + 4 + 4 * l.ctors.length - 1` identical):
  - `l.freeDeepProc`: `Rt.Rc.Gen.freeDeep` (count-free iterative deep free);
  - `l.freeDeepWrapper`: `freeDeepWrapperFunc l.freeDeepProc` (marker wrapper returning `1`);
  - `l.freeLeafProc`: `Rt.Rc.Gen.freeLeaf` (count-free direct leaf/slot free returning `1`);
  - `l.resetDWrapper i`: `mkResetUWrapper l.freeDeepProc lay cls` (`dun`-proved static unique
    reset calling `freeDeepProc` on dead fields instead of `decProc`).
* **Deep consumption (`consumeDeep`)**: rewrites `.dec x` classified `.freeDeep` to
  `l.freeDeepWrapper`, `.dropSlot s` classified `.freeLeaf` to `l.freeLeafProc`, and `dun`-proved
  `.reset` with ≥1 dead field to `l.resetDWrapper ci` (all-live `dun` `.reset` stays on
  `l.resetUWrapper ci` so `Inline`'s `fusedResetUReuseU` fuses it to zero calls/branches).
* **Static-free inlining (`inlineProgram`)**: runs on `f < l.sourceCount` right before
  `Inline.inlineProgram`:
  - inlines `l.freeLeafProc` directly into a 2-block count-free free-list push (zero calls, zero
    refcount reads);
  - inlines `l.freeDeepWrapper` directly into a 2-block `tnz` check + direct `call l.freeDeepProc`
    (zero wrapper call, zero refcount reads, zero shared-decrement branch);
  - inlines `l.resetDWrapper` directly into dead-field loads + shell stores + `call l.freeDeepProc`.
* **Dead static-free pruning (`pruneDeadStaticFree`)**: replaces every uncalled procedure in
  `[l.staticFreeBase, l.staticFreeBase + 3 + l.ctors.length)` with a 1-block `.trap` stub.

Strictly kernel-evaluable style (pure structural recursion, no `Array` loops, no `HashMap`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Native

/-- Base index of the static-free runtime procedures (strictly after `reuseProcs`). -/
def Layout.staticFreeBase (l : Layout) : Nat := l.init + 4 + 4 * l.ctors.length

/-- Index of `Rt.Rc.Gen.freeDeep`. -/
def Layout.freeDeepProc (l : Layout) : Nat := l.staticFreeBase

/-- Index of the `freeDeep` marker wrapper (returns `1`). -/
def Layout.freeDeepWrapper (l : Layout) : Nat := l.staticFreeBase + 1

/-- Index of `Rt.Rc.Gen.freeLeaf` (returns `1`). -/
def Layout.freeLeafProc (l : Layout) : Nat := l.staticFreeBase + 2

/-- Index of the `dun`-proved static-unique `reset` wrapper for constructor `i` (calling `freeDeepProc`). -/
def Layout.resetDWrapper (l : Layout) (i : Nat) : Nat := l.staticFreeBase + 3 + i

/-- Marker wrapper calling `freeDeepProc` and returning the marker's dummy `1`. -/
def freeDeepWrapperFunc (callee : Nat) : Lir.Func :=
  { decrementWrapper callee with name := "rc_marker_free_deep" }

/-- `dun`-proved static-unique `reset` wrappers calling `l.freeDeepProc` on dead fields. -/
def resetDWrappers (l : Layout) : List Lir.Func :=
  l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkResetUWrapper l.freeDeepProc lay (lay.cls?.getD 0)

/-- Full static-free runtime procedure block appended after `reuseProcs`. -/
def staticFreeProcs (l : Layout) : List Lir.Func :=
  [Rt.Rc.Gen.freeDeep, freeDeepWrapperFunc l.freeDeepProc, Rt.Rc.Gen.freeLeaf] ++
    resetDWrappers l

/-- Base index of the boxed-array static-free runtime procedures (appended strictly after
`ArrayNative.arrayProcs`, whose length is `128`, keeping every `ArrayNative` index identical). -/
def Layout.arrStaticFreeBase (l : Layout) : Nat := ArrayNative.arrBase l + 128

/-- Index of `Rt.Rc.Gen.freeDeepArr`. -/
def Layout.freeDeepArrProc (l : Layout) : Nat := l.arrStaticFreeBase

/-- Index of the `freeDeepArr` marker wrapper (returns `1`). -/
def Layout.freeDeepArrWrapper (l : Layout) : Nat := l.arrStaticFreeBase + 1

/-- Marker wrapper calling `freeDeepArrProc` and returning the marker's dummy `1`. -/
def freeDeepArrWrapperFunc (callee : Nat) : Lir.Func :=
  { decrementWrapper callee with name := "rc_marker_free_deep_arr" }

/-- Boxed-array static-free runtime procedure block appended after `ArrayNative.arrayProcs`. -/
def arrStaticFreeProcs (l : Layout) : List Lir.Func :=
  [Rt.Rc.Gen.freeDeepArr, freeDeepArrWrapperFunc l.freeDeepArrProc]

end IxCC.Cfg.Rc.Native

namespace IxCC.Cfg.Rc.StaticFree

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Inline (freshBase cellAddr deadFields mkShellStores mkDeadLoads mkDeadDecs
  relabelTerm)

/-! ## LIR-level static-free site rewriting (`rewriteProgram`) -/

/-- Rewrite `dun`-proved `.dec` (`l.decWrapper`), `.dropSlot` (`l.decWrapper` on slot registers),
and `dun` static-unique `.reset` (`l.resetUWrapper ci` with dead fields) calls to count-free
static-free targets. Leaves every other statement, every terminator, and all runtime procedures
strictly untouched. -/
def rewriteStmt (l : Layout) (fs : DropDeep.FunSites) (s : Lir.Stmt) : Lir.Stmt :=
  match s with
  | .call [dst] f [.v x] =>
    if f == l.decWrapper then
      match (fs.decs.get? x).getD .dynamic with
      | .freeDeep => .call [dst] l.freeDeepWrapper [.v x]
      | .freeLeaf => .call [dst] l.freeLeafProc [.v x]
      | .dynamic => s
    else s
  | .call [slotReg] f [.v x, .imm mask] =>
    if l.resetUWrapper 0 ≤ f && f < l.resetUWrapper l.ctors.length then
      let ci := f - l.resetUWrapper 0
      match l.ctors[ci]? with
      | some c =>
        if fs.resets.get? slotReg == some true && !(deadFields c.arity mask).isEmpty then
          .call [slotReg] (l.resetDWrapper ci) [.v x, .imm mask]
        else s
      | none => s
    else s
  | _ => s

def rewriteBlock (l : Layout) (fs : DropDeep.FunSites) (b : Lir.Block) : Lir.Block :=
  { b with body := (b.body.toList.map (rewriteStmt l fs)).toArray }

def rewriteFunc (l : Layout) (fs : DropDeep.FunSites) (F : Lir.Func) : Lir.Func :=
  { F with blocks := (F.blocks.toList.map (rewriteBlock l fs)).toArray }

/-- Apply count-free static-free site rewriting across source functions (`i < l.sourceCount`). -/
def rewriteProgram (l : Layout) (sites : DropDeep.ProgramSites) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then rewriteFunc l (sites.getD i {}) F else F }

/-! ## Classifying inlinable static-free sites -/

inductive SfSite where
  | freeLeaf (dst x : Lir.VReg)
  | freeDeep (dst x : Lir.VReg)
  | resetD (dst x : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (mask : UInt64)
  deriving DecidableEq, Repr

def classify (l : Layout) (s : Lir.Stmt) : Option SfSite :=
  match s with
  | .call [dst] f as =>
    if f == l.freeLeafProc then
      match as with
      | [.v x] => some (.freeLeaf dst x)
      | _ => none
    else if f == l.freeDeepWrapper then
      match as with
      | [.v x] => some (.freeDeep dst x)
      | _ => none
    else if l.resetDWrapper 0 ≤ f && f < l.resetDWrapper l.ctors.length then
      let idx := f - l.resetDWrapper 0
      match l.ctors[idx]?, as with
      | some c, [.v x, .imm mask] =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if lay.ok && dst != x then some (.resetD dst x idx lay cls mask) else none
        | none => none
      | _, _ => none
    else none
  | _ => none

def siteExtra : SfSite → Nat
  | .freeLeaf .. => 2
  | .freeDeep .. => 2
  | .resetD .. => 0

def siteTemps : SfSite → Nat
  | .freeLeaf .. => 2
  | .freeDeep .. => 0
  | .resetD _ _ _ lay _ mask => (deadFields lay.nobj mask).length

def stmtExtra (l : Layout) (s : Lir.Stmt) : Nat :=
  match classify l s with
  | none => 0
  | some site => siteExtra site

def stmtsExtra (l : Layout) : List Lir.Stmt → Nat
  | [] => 0
  | s :: rest => stmtExtra l s + stmtsExtra l rest

def blockExtra (l : Layout) (b : Lir.Block) : Nat :=
  stmtsExtra l b.body.toList

def newLabel (l : Layout) (F : Lir.Func) (i : Nat) : Nat :=
  i + ((F.blocks.toList.map (blockExtra l)).take i).sum

/-! ## Block expansion (pure structural recursion) -/

def stepSingle (l : Layout) (cold : Bool) (s : Lir.Stmt) (cur : Lir.Label) (nextTmp : Lir.VReg)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  match classify l s with
  | none => ([], cur, nextTmp, params, s :: acc)
  | some (.freeLeaf dst x) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let joinLbl := cur + 2
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[
          Lir.Stmt.assign t0 (.load .w8 .zero (cellAddr x 1)),
          Lir.Stmt.assign t1 (.load .w64 .zero { base := some .ctx, index := some (t0, .eight) }),
          Lir.Stmt.store .w64 (cellAddr x 0) (.v t1),
          Lir.Stmt.store .w64 { base := some .ctx, index := some (t0, .eight) } (.v x)]
        term := .jump ⟨joinLbl, []⟩
        cold }
    ([b0, b1], joinLbl, nextTmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.freeDeep dst x) =>
    let joinLbl := cur + 2
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.freeDeepProc [.v x]]
        term := .jump ⟨joinLbl, []⟩
        cold }
    ([b0, b1], joinLbl, nextTmp, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.resetD dst x _ lay cls mask) =>
    let dead := deadFields lay.nobj mask
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let stmts : List Lir.Stmt :=
      mkDeadLoads x nextTmp dead ++
      mkShellStores x hdr lay.nobj ++
      mkDeadDecs l.freeDeepProc nextTmp dead ++
      [Lir.Stmt.assign dst (.arg (.v x))]
    ([], cur, nextTmp + dead.length, params, stmts.reverse ++ acc)

def expandStmts (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool) :
    List Lir.Stmt → Lir.Label → Lir.VReg → List Lir.VReg → List Lir.Stmt →
    List Lir.Block × Lir.VReg
  | [], _, nextTmp, params, acc =>
    ([{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }], nextTmp)
  | s :: rest, cur, nextTmp, params, acc =>
    let (pre, cur', nextTmp', params', acc') := stepSingle l cold s cur nextTmp params acc
    let (tail, finalTmp) := expandStmts l rel term cold rest cur' nextTmp' params' acc'
    (pre ++ tail, finalTmp)

def expandBlock (l : Layout) (rel : Lir.Label → Lir.Label) (cur : Lir.Label) (nextTmp : Lir.VReg)
    (b : Lir.Block) : List Lir.Block × Lir.VReg :=
  expandStmts l rel b.term b.cold b.body.toList cur nextTmp b.params []

def expandBlocks (l : Layout) (rel : Lir.Label → Lir.Label) :
    List Lir.Block → Lir.Label → Lir.VReg → List Lir.Block
  | [], _, _ => []
  | b :: bs, cur, nextTmp =>
    let (emitted, nextTmp') := expandBlock l rel cur nextTmp b
    emitted ++ expandBlocks l rel bs (cur + 1 + blockExtra l b) nextTmp'

/-- Inline count-free static-free sites in one source function. -/
def inlineFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  let rel := newLabel l F
  { F with blocks := (expandBlocks l rel F.blocks.toList 0 (freshBase F)).toArray }

/-- Inline count-free static-free sites across all source functions (`f < l.sourceCount`), leaving
every runtime wrapper and procedure (`f ≥ l.sourceCount`) unchanged. -/
def inlineProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then inlineFunc l F else F }

/-! ## Dead static-free runtime pruning -/

def isPrunableStaticFree (l : Layout) (i : Nat) : Bool :=
  decide (l.staticFreeBase ≤ i ∧ i < l.staticFreeBase + 3 + l.ctors.length)

def calledStaticFree (l : Layout) (p : Lir.Program) : Src.NatSet :=
  let s1 := Prune.calledByIndices (List.range l.sourceCount) p .leaf
  let liveResets :=
    ((List.range l.ctors.length).map (fun j => l.resetDWrapper j)).filter (fun fi => s1.contains fi)
  let s2 := Prune.calledByIndices liveResets p s1
  if s2.contains l.freeDeepWrapper then Prune.calledByIndices [l.freeDeepWrapper] p s2 else s2

/-- Prune every uncalled static-free runtime procedure in
`[l.staticFreeBase, l.staticFreeBase + 3 + l.ctors.length)` to a 1-block `.trap` stub. -/
def pruneDeadStaticFree (l : Layout) (p : Lir.Program) : Lir.Program :=
  let used := calledStaticFree l p
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if isPrunableStaticFree l i && !used.contains i then Prune.pruneStub F else F }

/-! ## Boxed-array count-free static-free rewriting, inlining & pruning (`freeDeepArr`) -/

/-- Rewrite `dun`-proved `.dec x` (`l.decWrapper`) calls to `l.freeDeepArrWrapper` on the boxed-array
deep-uniqueness route. Leaves every other statement, every terminator, and all runtime procedures
strictly untouched. -/
def rewriteArrStmt (l : Layout) (fs : DropDeep.FunSites) (s : Lir.Stmt) : Lir.Stmt :=
  match s with
  | .call [dst] f [.v x] =>
    if f == l.decWrapper then
      match (fs.decs.get? x).getD .dynamic with
      | .freeDeep => .call [dst] l.freeDeepArrWrapper [.v x]
      | _ => s
    else s
  | _ => s

def rewriteArrBlock (l : Layout) (fs : DropDeep.FunSites) (b : Lir.Block) : Lir.Block :=
  { b with body := (b.body.toList.map (rewriteArrStmt l fs)).toArray }

def rewriteArrFunc (l : Layout) (fs : DropDeep.FunSites) (F : Lir.Func) : Lir.Func :=
  { F with blocks := (F.blocks.toList.map (rewriteArrBlock l fs)).toArray }

/-- Apply count-free `freeDeepArr` site rewriting across source functions (`i < l.sourceCount`). -/
def rewriteArrProgram (l : Layout) (sites : DropDeep.ProgramSites) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then rewriteArrFunc l (sites.getD i {}) F else F }

inductive ArrSfSite where
  | freeDeepArr (dst x : Lir.VReg)
  deriving DecidableEq, Repr

def classifyArr (l : Layout) (s : Lir.Stmt) : Option ArrSfSite :=
  match s with
  | .call [dst] f [.v x] =>
    if f == l.freeDeepArrWrapper then some (.freeDeepArr dst x) else none
  | _ => none

def arrSiteExtra : ArrSfSite → Nat
  | .freeDeepArr .. => 2

def arrStmtExtra (l : Layout) (s : Lir.Stmt) : Nat :=
  match classifyArr l s with
  | none => 0
  | some site => arrSiteExtra site

def arrStmtsExtra (l : Layout) : List Lir.Stmt → Nat
  | [] => 0
  | s :: rest => arrStmtExtra l s + arrStmtsExtra l rest

def arrBlockExtra (l : Layout) (b : Lir.Block) : Nat :=
  arrStmtsExtra l b.body.toList

def arrNewLabel (l : Layout) (F : Lir.Func) (i : Nat) : Nat :=
  i + ((F.blocks.toList.map (arrBlockExtra l)).take i).sum

def stepArrSingle (l : Layout) (cold : Bool) (s : Lir.Stmt) (cur : Lir.Label)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × List Lir.VReg × List Lir.Stmt :=
  match classifyArr l s with
  | none => ([], cur, params, s :: acc)
  | some (.freeDeepArr dst x) =>
    let joinLbl := cur + 2
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.freeDeepArrProc [.v x]]
        term := .jump ⟨joinLbl, []⟩
        cold }
    ([b0, b1], joinLbl, [], [Lir.Stmt.assign dst (.arg (.imm 1))])

def expandArrStmts (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool) :
    List Lir.Stmt → Lir.Label → List Lir.VReg → List Lir.Stmt → List Lir.Block
  | [], _, params, acc =>
    [{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }]
  | s :: rest, cur, params, acc =>
    let (pre, cur', params', acc') := stepArrSingle l cold s cur params acc
    pre ++ expandArrStmts l rel term cold rest cur' params' acc'

def expandArrBlock (l : Layout) (rel : Lir.Label → Lir.Label) (cur : Lir.Label)
    (b : Lir.Block) : List Lir.Block :=
  expandArrStmts l rel b.term b.cold b.body.toList cur b.params []

def expandArrBlocks (l : Layout) (rel : Lir.Label → Lir.Label) :
    List Lir.Block → Lir.Label → List Lir.Block
  | [], _ => []
  | b :: bs, cur =>
    expandArrBlock l rel cur b ++ expandArrBlocks l rel bs (cur + 1 + arrBlockExtra l b)

/-- Inline `l.freeDeepArrWrapper` sites in one source function into a 2-block `tnz` fast path +
direct `call [] l.freeDeepArrProc [.v x]`. -/
def inlineArrFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  let rel := arrNewLabel l F
  { F with blocks := (expandArrBlocks l rel F.blocks.toList 0).toArray }

/-- Inline `l.freeDeepArrWrapper` sites across all source functions (`f < l.sourceCount`), leaving
every runtime wrapper and procedure (`f ≥ l.sourceCount`) unchanged. -/
def inlineArrProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then inlineArrFunc l F else F }

def isPrunableArrStaticFree (l : Layout) (i : Nat) : Bool :=
  decide (l.arrStaticFreeBase ≤ i ∧ i < l.arrStaticFreeBase + 2)

def calledArrStaticFree (l : Layout) (p : Lir.Program) : Src.NatSet :=
  let s1 := Prune.calledByIndices (List.range l.sourceCount) p .leaf
  if s1.contains l.freeDeepArrWrapper then
    Prune.calledByIndices [l.freeDeepArrWrapper] p s1
  else s1

/-- Prune uncalled procedures in `[l.arrStaticFreeBase, l.arrStaticFreeBase + 2)` to 1-block
`.trap` stubs. -/
def pruneDeadArrStaticFree (l : Layout) (p : Lir.Program) : Lir.Program :=
  let used := calledArrStaticFree l p
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if isPrunableArrStaticFree l i && !used.contains i then Prune.pruneStub F else F }

end IxCC.Cfg.Rc.StaticFree
