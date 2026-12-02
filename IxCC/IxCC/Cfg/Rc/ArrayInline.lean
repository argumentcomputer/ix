import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.Inline
import IxCC.Cfg.Rc.Public

/-! # Certified Inline Fast Paths for RC Arrays (`IxCC.Cfg.Rc.ArrayInline`)

A pure LIR-to-LIR pass over the source functions (`f < l.sourceCount`) of the
certified RC array program (`ArrayNative.rawProgram`), applied right before
`splitCriticalEdges`:

* **Inline `inc` (`l.incWrapper`):** tag-bit skip for immediates + inline `rc += 1`
  on `< maxCount - 1`, cold overflow/static check (0 calls).
* **Inline `dec` (`l.decWrapper`):** tag-bit skip for immediates + inline `rc -= 1`
  on shared cells + static skip; calls `l.decProc` (`Gen.decArr`) only when `rc == 0`.
* **Inline `Array.empty` (`arrOpWrapperId l 0`):** evaluates `cap` into a dead temp
  and binds `dst := 1` (0 calls, 0 extra blocks).
* **Inline `Array.size` (`arrOpWrapperId l 2`):** 1-instruction odd-immediate check
  returning `1`, else `load64 [arr + 8]` retagged `(sz <<< 1) ||| 1` (0 calls, 2 extra blocks).
* **Inline bounds-checked `Array.get` (`arrOpWrapperId l 3`):** untags `idx`, checks
  non-empty and `idx' <u [arr + 8]`, loads `[arr + idx' * 8 + 24]`, cold `.trap` (0 calls,
  4 extra blocks).
* **Inline unique `Array.set` (`arrOpWrapperId l 4`):** bounds check + `rc == 0` unique
  check + in-place overwrite + immediate-skip on overwritten element (0 calls for unique
  arrays holding immediates; calls `Gen.decArr` when overwriting a heap pointer; cold COW
  fallback to `arrOpWrapperId l 4` when shared/static).

Every expanded block keeps its original chunk order (`newLabel` strictly monotone), every
internal edge is strictly forward (zero clock charge), every fresh temporary register lies
strictly above `Inline.freshBase F`, and all runtime procedures (`f ≥ l.sourceCount`) are
untouched. Semantic preservation is proved in `IxCC.Cfg.Rc.Proof.Array.Inline`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (cellAddr relabelEdge relabelTerm freshBase)

/-! ## Classifying inlinable array-route call statements -/

inductive ArrSite where
  | inc (dst x : Lir.VReg)
  | dec (dst x : Lir.VReg)
  | arrEmpty (dst : Lir.VReg) (cap : Lir.Arg)
  | arrSize (dst arr : Lir.VReg)
  | arrGet (dst arr : Lir.VReg) (idx : Lir.Arg)
  | arrSet (dst arr : Lir.VReg) (idx val : Lir.Arg)
  | arrPush (dst arr : Lir.VReg) (val : Lir.Arg)
  deriving DecidableEq, Repr

/-- Classify a LIR statement in an array-route source function as an inlinable RC or array
fast-path site. -/
def classify (l : Layout) (s : Lir.Stmt) : Option ArrSite :=
  match s with
  | .call [dst] f as =>
    if f == l.incWrapper then
      match as with
      | [.v x, .imm _] => some (.inc dst x)
      | _ => none
    else if f == l.decWrapper then
      match as with
      | [.v x] => some (.dec dst x)
      | _ => none
    else if f == arrOpWrapperId l 0 then
      match as with
      | [cap] => some (.arrEmpty dst cap)
      | _ => none
    else if f == arrOpWrapperId l 2 then
      match as with
      | [.v arr] => some (.arrSize dst arr)
      | _ => none
    else if f == arrOpWrapperId l 3 then
      match as with
      | [.v arr, idx] => some (.arrGet dst arr idx)
      | _ => none
    else if f == arrOpWrapperId l 4 then
      match as with
      | [.v arr, idx, val] => some (.arrSet dst arr idx val)
      | _ => none
    else if f == arrOpWrapperId l 5 then
      match as with
      | [.v arr, val] => some (.arrPush dst arr val)
      | _ => none
    else none
  | _ => none

def siteExtra : ArrSite → Nat
  | .inc .. => 5
  | .dec .. => 5
  | .arrEmpty .. => 0
  | .arrSize .. => 2
  | .arrGet .. => 4
  | .arrSet .. => 7
  | .arrPush .. => 5

def siteTemps : ArrSite → Nat
  | .inc .. => 2
  | .dec .. => 2
  | .arrEmpty .. => 1
  | .arrSize .. => 3
  | .arrGet .. => 3
  | .arrSet .. => 6
  | .arrPush .. => 6

def stmtExtra (l : Layout) (s : Lir.Stmt) : Nat :=
  match classify l s with
  | none => 0
  | some site => siteExtra site

def stmtsExtra (l : Layout) : List Lir.Stmt → Nat
  | [] => 0
  | s :: rest => stmtExtra l s + stmtsExtra l rest

def blockExtra (l : Layout) (b : Lir.Block) : Nat :=
  stmtsExtra l b.body.toList

def stmtTemps (l : Layout) (s : Lir.Stmt) : Nat :=
  match classify l s with
  | none => 0
  | some site => siteTemps site

def stmtsTemps (l : Layout) : List Lir.Stmt → Nat
  | [] => 0
  | s :: rest => stmtTemps l s + stmtsTemps l rest

def blockTemps (l : Layout) (b : Lir.Block) : Nat :=
  stmtsTemps l b.body.toList

/-- New entry label of original block `i` in `F`. -/
def newLabel (l : Layout) (F : Lir.Func) (i : Nat) : Nat :=
  i + ((F.blocks.toList.map (blockExtra l)).take i).sum

/-! ## Expanding a single statement and block -/

def elemAddr (arr idx : Lir.VReg) : Lir.Addr :=
  { base := some (.v arr), index := some (idx, .eight), disp := 24 }

/-- Expand one statement into emitted closed blocks plus updated open-block state
`(prefixBlocks, cur', nextTmp', params', acc')`. -/
def stepSingle (l : Layout) (cold : Bool) (s : Lir.Stmt) (cur : Lir.Label) (nextTmp : Lir.VReg)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  match classify l s with
  | none => ([], cur, nextTmp, params, s :: acc)
  | some (.inc dst x) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let joinLbl := cur + 5
    let maxMinus1 := UInt64.ofNat (Rt.Rc.maxCount - 1)
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
        term := .br .ult .w32 (.v t0) (.imm maxMinus1) ⟨cur + 2, []⟩ ⟨cur + 3, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.bin .add .w32 (.v t0) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
        term := .jump ⟨joinLbl, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[]
        term := .br .eq .w32 (.v t0) (.imm maxMinus1) ⟨cur + 4, []⟩ ⟨joinLbl, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    ([b0, b1, b2, b3, b4], joinLbl, nextTmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.dec dst x) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let joinLbl := cur + 5
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
        term := .br .eq .w32 (.v t0) (.imm 0) ⟨cur + 2, []⟩ ⟨cur + 3, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.decProc [.v x]]
        term := .jump ⟨joinLbl, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[]
        term := .br .slt .w32 (.v t0) (.imm 0) ⟨joinLbl, []⟩ ⟨cur + 4, []⟩
        cold }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.bin .sub .w32 (.v t0) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
        term := .jump ⟨joinLbl, []⟩
        cold }
    ([b0, b1, b2, b3, b4], joinLbl, nextTmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.arrEmpty dst cap) =>
    let t0 := nextTmp
    ([], cur, nextTmp + 1, params,
      Lir.Stmt.assign dst (.arg (.imm 1)) :: Lir.Stmt.assign t0 (.arg cap) :: acc)
  | some (.arrSize dst arr) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let joinLbl := cur + 2
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨joinLbl, [.imm 1]⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[
          Lir.Stmt.assign t0 (.load .w64 .zero (cellAddr arr 8)),
          Lir.Stmt.assign t1 (.bin .shl .w64 (.v t0) (.imm 1)),
          Lir.Stmt.assign t2 (.bin .or .w64 (.v t1) (.imm 1))]
        term := .jump ⟨joinLbl, [.v t2]⟩
        cold }
    ([b0, b1], joinLbl, nextTmp + 3, [dst], [])
  | some (.arrGet dst arr idx) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let trapLbl := cur + 3
    let joinLbl := cur + 4
    let b0 : Lir.Block :=
      { params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
        term := .br .ult .w64 (.v t0) (.v t1) ⟨cur + 2, []⟩ ⟨trapLbl, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t2 (.load .w64 .zero (elemAddr arr t0))]
        term := .jump ⟨joinLbl, [.v t2]⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1, b2, b3], joinLbl, nextTmp + 3, [dst], [])
  | some (.arrSet dst arr idx val) =>
    let t0 := nextTmp
    let tVal := nextTmp + 1
    let t1 := nextTmp + 2
    let t2 := nextTmp + 3
    let tOld := nextTmp + 4
    let tRes := nextTmp + 5
    let decLbl := cur + 4
    let slowLbl := cur + 5
    let trapLbl := cur + 6
    let joinLbl := cur + 7
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign tVal (.arg val) ::
          Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
        term := .br .ult .w64 (.v t0) (.v t1) ⟨cur + 2, []⟩ ⟨trapLbl, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t2 (.load .w32 .zero (cellAddr arr 4))]
        term := .br .eq .w32 (.v t2) (.imm 0) ⟨cur + 3, []⟩ ⟨slowLbl, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tOld (.load .w64 .zero (elemAddr arr t0)),
          Lir.Stmt.store .w64 (elemAddr arr t0) (.v tVal)]
        term := .br .tnz .w64 (.v tOld) (.imm 1) ⟨joinLbl, [.v arr]⟩ ⟨decLbl, []⟩
        cold }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.decProc [.v tOld]]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold := true }
    let b5 : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 4) [.v arr, idx, .v tVal]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    let b6 : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1, b2, b3, b4, b5, b6], joinLbl, nextTmp + 6, [dst], [])
  | some (.arrPush dst arr val) =>
    let tVal := nextTmp
    let tSz := nextTmp + 1
    let tCap := nextTmp + 2
    let tRc := nextTmp + 3
    let tNewSz := nextTmp + 4
    let tRes := nextTmp + 5
    let slowLbl := cur + 4
    let joinLbl := cur + 5
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8)),
          Lir.Stmt.assign tCap (.load .w64 .zero (cellAddr arr 16)),
          Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
        term := .br .eq .w32 (.v tRc) (.imm 0) ⟨cur + 2, []⟩ ⟨slowLbl, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[]
        term := .br .ult .w64 (.v tSz) (.v tCap) ⟨cur + 3, []⟩ ⟨slowLbl, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[
          Lir.Stmt.store .w64 (elemAddr arr tSz) (.v tVal),
          Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
          Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 5) [.v arr, .v tVal]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    ([b0, b1, b2, b3, b4], joinLbl, nextTmp + 6, [dst], [])

def expandStmts (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (stmts : List Lir.Stmt) (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg)
    (acc : List Lir.Stmt) : List Lir.Block × Lir.VReg :=
  match stmts with
  | [] =>
    ([{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }], nextTmp)
  | s :: rest =>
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

/-- Inline all RC and array fast paths in one LIR function. -/
def inlineFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  let rel := newLabel l F
  { F with blocks := (expandBlocks l rel F.blocks.toList 0 (freshBase F)).toArray }

/-- Inline RC and array fast paths in all source functions (`f < l.sourceCount`), leaving
all runtime wrappers and procedures (`f ≥ l.sourceCount`) untouched. -/
def inlineProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then inlineFunc l F else F }

/-- Certified RC array native lowering with inline RC and array fast paths (`inc`, `dec`,
`Array.empty`, `Array.size`, bounds-checked `Array.get`, unique in-place `Array.set`) applied
right before `splitCriticalEdges`. -/
def lowerNative (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Rt.Lowered := do
  unless checkScopedProgram F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
  unless P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty do
    throw "certified RC array lowering requires tagged registers (empty raw layout)"
  unless !P.base.ctors.any (·.key == .arr) do
    throw "constructor table must not contain the reserved array key"
  unless P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr do
    throw "known Nat constructors must not use the reserved array key"
  unless ll.ok do
    throw "list layout tags exceed physical header"
  unless (!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
      listLayoutMatches P.base.ctors P.base.known ll do
    throw "list constructor pins must match list layout when toList or pinned List is used"
  (Rt.checkSwitches P.base).mapError (·.render)
  let some main := P.base.exports.head? | throw "no exports"
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  unless l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
    throw "constructor table has a layout the counted heap does not allocate"
  let pairs ← consumeAll P
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let tables : Rt.Lower.Tables :=
    { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
  let funcs ← (Rt.Lower.functions tables consumed roots (List.range P.base.size)).mapError
    Rt.Error.render
  let program : Lir.Program := (inlineProgram l (rawProgram l funcs main ll)).splitCriticalEdges
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

/-- Public wrapper around `ArrayInline.lowerNative` installing `cx_drop` (`Gen.decArr`). -/
def lowerPublic (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Public.Lowered := do
  let original ← lowerNative config F bodies P borrows uniqs ll
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.ArrayInline
