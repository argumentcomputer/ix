import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.Inline
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.FastDecArr
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.PtrEq

/-! # Certified Static-Kind Inline Fast Paths for RC Arrays (`IxCC.Cfg.Rc.ArrayInline`)

A pure LIR-to-LIR pass over the source functions (`f < l.sourceCount`) of the
certified RC array program (`ArrayNative.rawProgram`), applied right before
`splitCriticalEdges`:

* **Inline `inc` (`l.incWrapper`):** tag-bit skip for immediates + inline `rc += 1`
  on `< maxCount - 1`, cold overflow/static check (0 calls).
* **Inline `dec` (`l.decWrapper`):** tag-bit skip for immediates + single signed
  `rc ≤ 0` branch so shared `rc -= 1` falls straight through, with `rc == 0`
  (`l.decProc` = `Gen.decArr`) and static skip on cold blocks.
* **Inline `alloc` (`l.allocWrapper i`):** free-list pop fast path, cold bump-pointer
  refill fallback, cold `fail .heap`, header store, and field stores (0 calls).
* **Inline `Array.empty` (`arrOpWrapperId l 0`):** evaluates `cap` into a dead temp
  and binds `dst := 1` (0 calls, 0 extra blocks).
* **Inline `Array.size` (`arrOpWrapperId l 2`):** 1-instruction odd-immediate check
  returning `1`, else `load64 [arr + 8]` retagged `(sz <<< 1) ||| 1` (0 calls, 2 extra blocks).
* **Static-kind `Array.get` (`.boxed` + `.packed .w8`/`.w16`/`.w32`/`.w64`):**
  decoded directly from the static wrapper `FunId` — empty check, bounds check, direct
  `load k.width` (**ZERO tag load, ZERO 3-way dispatch, ZERO cold call, ZERO join block**!).
* **Static-kind `Array.set` (`.boxed` + `.packed .w8`/`.w16`/`.w32`/`.w64`):**
  empty check, bounds check, `rc == 0` check, direct in-place `store k.width` (plus `dec` on
  overwritten `.boxed` element), cold `Ops.set k` fallback (**ZERO tag load, ZERO `fitMask`**,
  and ZERO `shr 1` on packed kinds!).
* **Static-kind `Array.push` (`.boxed` + `.packed .w8`/`.w16`/`.w32`/`.w64`):**
  empty check, `rc == 0` + `sz < cap` check, direct in-place `store k.width` + `sz + 1`,
  cold static `wrapPush` fallback (**ZERO tag load, ZERO `fitMask`**, ONE uniform expansion
  for all 5 `ElemKind`s!).

Every expanded block keeps its original chunk order (`newLabel` strictly monotone), every
internal edge is strictly forward (zero clock charge), every fresh temporary register lies
strictly above `Inline.freshBase F`, and all runtime procedures (`f ≥ l.sourceCount`) are
untouched. Semantic preservation is proved in `IxCC.Cfg.Rc.Proof.Array.Inline`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Rt.Rc.Array (ElemKind)
open IxCC.Cfg.Rc.Inline (cellAddr ctxAddr mkFieldStores mkShellStores mkDeadLoads mkDeadDecs
  deadFields argsContainVReg relabelEdge relabelTerm freshBase buildLabelTable lookupLabelTable lookupLabelTable_build)

/-! ## Static callee decoding & site classification -/

/-- Decode a static `arrGet` wrapper `FunId` into its `ElemKind`. -/
def decodeGetKind (l : Layout) (f : Lir.FunId) : Option ElemKind :=
  if f == arrOpWrapperId l 3 then some .boxed
  else if f == arrPackedWrapperId l .w8 1 then some (.packed .w8)
  else if f == arrPackedWrapperId l .w32 1 then some (.packed .w32)
  else if f == arrPackedWrapperId l .w64 1 then some (.packed .w64)
  else if f == arrPackedWrapperId l .w16 1 then some (.packed .w16)
  else none

/-- Decode a static `arrSet` wrapper `FunId` into its `ElemKind`. -/
def decodeSetKind (l : Layout) (f : Lir.FunId) : Option ElemKind :=
  if f == arrOpWrapperId l 4 then some .boxed
  else if f == arrPackedWrapperId l .w8 2 then some (.packed .w8)
  else if f == arrPackedWrapperId l .w32 2 then some (.packed .w32)
  else if f == arrPackedWrapperId l .w64 2 then some (.packed .w64)
  else if f == arrPackedWrapperId l .w16 2 then some (.packed .w16)
  else none

/-- Decode a static `arrPush` wrapper `FunId` into its `ElemKind`. -/
def decodePushKind (l : Layout) (f : Lir.FunId) : Option ElemKind :=
  if f == arrOpWrapperId l 5 then some .boxed
  else if f == arrPackedWrapperId l .w8 3 then some (.packed .w8)
  else if f == arrPackedWrapperId l .w32 3 then some (.packed .w32)
  else if f == arrPackedWrapperId l .w64 3 then some (.packed .w64)
  else if f == arrPackedWrapperId l .w16 3 then some (.packed .w16)
  else none

/-- Decode a count-free push wrapper `FunId` (`ArrayNative.pushUniqWrapId`; lane D, D3) into its
packed width. -/
def decodePushUniqWidth (l : Layout) (f : Lir.FunId) : Option X86.Width :=
  if f == pushUniqWrapId l .w8 then some .w8
  else if f == pushUniqWrapId l .w32 then some .w32
  else if f == pushUniqWrapId l .w64 then some .w64
  else if f == pushUniqWrapId l .w16 then some .w16
  else none

/-- `Ops.set k` `FunId` in `ArrayNative.rawProgram`. -/
def opsSetId (l : Layout) : ElemKind → Lir.FunId
  | .boxed => (wrapperFns l).set
  | .packed pw => (packedKindFns l pw).set

/-- Static `wrapPush` `FunId` in `ArrayNative.rawProgram`. -/
def wrapPushId (l : Layout) : ElemKind → Lir.FunId
  | .boxed => arrOpWrapperId l 5
  | .packed pw => arrPackedWrapperId l pw 3

/-- Inlinable RC or static-kind array fast-path call sites. -/
inductive ArrSite where
  | inc (dst x : Lir.VReg)
  | dec (dst x : Lir.VReg)
  | alloc (dst : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  | arrEmpty (dst : Lir.VReg) (cap : Lir.Arg)
  | arrSize (dst arr : Lir.VReg)
  | arrGet (dst arr : Lir.VReg) (idx : Lir.Arg) (k : ElemKind)
  | arrSet (dst arr : Lir.VReg) (idx val : Lir.Arg) (k : ElemKind)
  | arrPush (dst arr : Lir.VReg) (val : Lir.Arg) (k : ElemKind)
  | arrSetUniq (dst arr : Lir.VReg) (idx val : Lir.Arg) (k : ElemKind)
  | arrEnsureUniq (dst src : Lir.VReg) (k : ElemKind)
  | arrPushUniq (dst arr : Lir.VReg) (val : Lir.Arg) (pw : X86.Width)
  deriving DecidableEq, Repr

/-- Classify a LIR statement in an array-route source function as an inlinable RC or static-kind
array fast-path site. -/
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
    else if l.allocWrapper 0 ≤ f && f < l.allocWrapper l.ctors.length then
      let idx := f - l.allocWrapper 0
      match l.ctors[idx]? with
      | some c =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if as.length == c.arity && lay.ok && !argsContainVReg dst as then
            some (.alloc dst idx lay cls as)
          else none
        | none => none
      | none => none
    else if f == arrOpWrapperId l 0 then
      match as with
      | [cap] => some (.arrEmpty dst cap)
      | _ => none
    else if f == arrOpWrapperId l 2 then
      match as with
      | [.v arr] => some (.arrSize dst arr)
      | _ => none
    else match decodeGetKind l f with
      | some k =>
        match as with
        | [.v arr, idx] => some (.arrGet dst arr idx k)
        | _ => none
      | none => match decodeSetKind l f with
        | some k =>
          match as with
          | [.v arr, idx, val] => some (.arrSet dst arr idx val k)
          | _ => none
        | none => match decodePushKind l f with
          | some k =>
            match as with
            | [.v arr, val] => some (.arrPush dst arr val k)
            | _ => none
          | none => match ArrayUniq.decodeSetUniqKind l f with
            | some k =>
              match as with
              | [.v arr, idx, val] => some (.arrSetUniq dst arr idx val k)
              | _ => none
            | none => match ArrayUniq.decodeEnsureUniqKind l f with
              | some k =>
                match as with
                | [.v src] => some (.arrEnsureUniq dst src k)
                | _ => none
              | none => match decodePushUniqWidth l f with
                | some pw =>
                  match as with
                  | [.v arr, val] => some (.arrPushUniq dst arr val pw)
                  | _ => none
                | none => none
  | _ => none

def siteExtra : ArrSite → Nat
  | .inc .. => 5
  | .dec .. => 5
  | .alloc .. => 6
  | .arrEmpty .. => 0
  | .arrSize .. => 2
  | .arrGet .. => 3
  | .arrSet _ _ _ _ k => if k.isBoxed then 7 else 6
  | .arrPush .. => 5
  | .arrSetUniq _ _ _ _ k => ArrayUniq.setUniqExtra k
  | .arrEnsureUniq .. => ArrayUniq.ensureUniqExtra
  | .arrPushUniq .. => 4

def siteTemps : ArrSite → Nat
  | .inc .. => 2
  | .dec .. => 2
  | .alloc .. => 5
  | .arrEmpty .. => 1
  | .arrSize .. => 3
  | .arrGet .. => 3
  | .arrSet _ _ _ _ k => if k.isBoxed then 8 else 5
  | .arrPush .. => 6
  | .arrSetUniq _ _ _ _ k => ArrayUniq.setUniqTemps k
  | .arrEnsureUniq .. => ArrayUniq.ensureUniqTemps
  | .arrPushUniq .. => 5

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

theorem lookupLabelTable_eq_newLabel (l : Layout) (F : Lir.Func) :
    lookupLabelTable (buildLabelTable (blockExtra l) F.blocks) F.blocks.size = newLabel l F := by
  funext i
  exact lookupLabelTable_build (blockExtra l) F.blocks i

/-! ## Expanding static-kind fast paths -/

def elemAddrK (k : ElemKind) (arr idx : Lir.VReg) : Lir.Addr :=
  { base := some (.v arr), index := some (idx, k.scale), disp := 24 }

def elemAddr (arr idx : Lir.VReg) : Lir.Addr :=
  elemAddrK .boxed arr idx

/-- The statements that decode array index `idx` into `t0`, in reverse order (as prepended to an
open block's accumulator). A boxed index is a tagged natural, decoded by `ror (w - 1), 1` through
`tX`: `2n + 1` gives `n`, and a natural held in a leaf cell (an even address) gives a word
`≥ 2^63`, which the bounds test sends to the trap. A packed index is a raw word. -/
def idxDecodeRev (k : ElemKind) (t0 tX : Lir.VReg) (idx : Lir.Arg) : List Lir.Stmt :=
  if k.isBoxed then
    [.assign t0 (.bin .ror .w64 (.v tX) (.imm 1)), .assign tX (.bin .sub .w64 idx (.imm 1))]
  else [.assign t0 (.arg idx)]

/-- Expand one statement into emitted closed blocks plus updated open-block state
`(prefixBlocks, cur', nextTmp', params', acc')`. -/
def stepSingle (l : Layout) (cold : Bool) (s : Lir.Stmt)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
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
        term := .br .slt .w32 (.v t0) (.imm 0) ⟨joinLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[]
        term := .br .eq .w32 (.v t0) (.imm maxMinus1) ⟨cur + 4, []⟩ ⟨cur + 3, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.bin .add .w32 (.v t0) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
        term := .jump ⟨joinLbl, []⟩
        cold }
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
        term := .br .slt .w32 (.v t0) (.imm 0) ⟨joinLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[]
        term := .br .eq .w32 (.v t0) (.imm 0) ⟨cur + 4, []⟩ ⟨cur + 3, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.bin .sub .w32 (.v t0) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
        term := .jump ⟨joinLbl, []⟩
        cold }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.decProc [.v x]]
        term := .jump ⟨joinLbl, []⟩
        cold := true }
    ([b0, b1, b2, b3, b4], joinLbl, nextTmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.alloc dst _ lay cls args) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let t3 := nextTmp + 3
    let t4 := nextTmp + 4
    let pubLbl := cur + 6
    let headOff := Int.ofNat (8 * cls)
    let bytes := UInt64.ofNat (Rt.Rc.classBytes cls)
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign t0 (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray
        term := .br .eq .w64 (.v t0) (.imm 0) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr t0)),
          Lir.Stmt.store .w64 (ctxAddr headOff) (.v t1)]
        term := .jump ⟨pubLbl, [.v t0]⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr Rt.bumpOff)),
          Lir.Stmt.assign t3 (.load .w64 .zero (ctxAddr Rt.limitOff))]
        term := .brOvf .addC t4 (.v t2) (.imm bytes) ⟨cur + 3, []⟩ ⟨cur + 5, []⟩
        cold := true }
    let b3 : Lir.Block :=
      { body := #[]
        term := .br .ule .w64 (.v t4) (.v t3) ⟨cur + 4, []⟩ ⟨cur + 5, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.store .w64 (ctxAddr Rt.bumpOff) (.v t4)]
        term := .jump ⟨pubLbl, [.v t2]⟩
        cold := true }
    let b5 : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    let pubInit := Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
    ([b0, b1, b2, b3, b4, b5], pubLbl, nextTmp + 5, [dst], pubInit.reverse)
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
  | some (.arrGet dst arr idx k) =>
    -- Static-kind 3-block fast path: ZERO tag check, ZERO cold call, ZERO join block!
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let trapLbl := cur + 2
    let contLbl := cur + 3
    let b0 : Lir.Block :=
      { params, body := (idxDecodeRev k t0 (nextTmp + 2) idx ++ acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
        term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨contLbl, []⟩
        cold }
    let bTrap : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1, bTrap], contLbl, nextTmp + 3, [],
      [Lir.Stmt.assign dst (.load k.width .zero (elemAddrK k arr t0))])
  | some (.arrSet dst arr idx val k) =>
    let t0 := nextTmp
    let tVal := nextTmp + 1
    let tSz := nextTmp + 2
    let tRc := nextTmp + 3
    let idxStmts := idxDecodeRev k t0 (nextTmp + 7) idx
    if k.isBoxed then
      let tOld := nextTmp + 4
      let tRes := nextTmp + 5
      let tDrop := nextTmp + 6
      let slowLbl := cur + 5
      let trapLbl := cur + 6
      let joinLbl := cur + 7
      let b0 : Lir.Block :=
        { params, body := (Lir.Stmt.assign tVal (.arg val) :: (idxStmts ++ acc)).reverse.toArray
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : Lir.Block :=
        { body := #[Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8))]
          term := .br .uge .w64 (.v t0) (.v tSz) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
          cold }
      let b2 : Lir.Block :=
        { body := #[Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
          term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
          cold }
      let bStore : Lir.Block :=
        { body := #[
            Lir.Stmt.assign tOld (.load .w64 .zero (elemAddr arr t0)),
            Lir.Stmt.store .w64 (elemAddr arr t0) (.v tVal)]
          term := .br .tnz .w64 (.v tOld) (.imm 1) ⟨joinLbl, [.v arr]⟩ ⟨cur + 4, []⟩
          cold }
      let bDec : Lir.Block :=
        { body := #[Lir.Stmt.call [] l.decProc [.v tOld]]
          term := .jump ⟨joinLbl, [.v arr]⟩
          cold := true }
      let bSlow : Lir.Block :=
        { body := #[
            Lir.Stmt.call [tRes, tDrop] (opsSetId l .boxed) [.v arr, .v t0, .v tVal],
            Lir.Stmt.call [] l.decProc [.v tDrop]]
          term := .jump ⟨joinLbl, [.v tRes]⟩
          cold := true }
      let bTrap : Lir.Block :=
        { body := #[]
          term := .trap
          cold := true }
      ([b0, b1, b2, bStore, bDec, bSlow, bTrap], joinLbl, nextTmp + 8, [dst], [])
    else
      let tRes := nextTmp + 4
      let slowLbl := cur + 4
      let trapLbl := cur + 5
      let joinLbl := cur + 6
      let b0 : Lir.Block :=
        { params, body := (Lir.Stmt.assign tVal (.arg val) :: (idxStmts ++ acc)).reverse.toArray
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
          cold }
      let b1 : Lir.Block :=
        { body := #[Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8))]
          term := .br .uge .w64 (.v t0) (.v tSz) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
          cold }
      let b2 : Lir.Block :=
        { body := #[Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
          term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
          cold }
      let bStore : Lir.Block :=
        { body := #[Lir.Stmt.store k.width (elemAddrK k arr t0) (.v tVal)]
          term := .jump ⟨joinLbl, [.v arr]⟩
          cold }
      let bSlow : Lir.Block :=
        { body := #[Lir.Stmt.call [tRes] (opsSetId l k) [.v arr, .v t0, .v tVal]]
          term := .jump ⟨joinLbl, [.v tRes]⟩
          cold := true }
      let bTrap : Lir.Block :=
        { body := #[]
          term := .trap
          cold := true }
      ([b0, b1, b2, bStore, bSlow, bTrap], joinLbl, nextTmp + 5, [dst], [])
  | some (.arrPush dst arr val k) =>
    -- Uniform 5-block fast path for ALL 5 ElemKinds!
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
        term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[]
        term := .br .uge .w64 (.v tSz) (.v tCap) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.store k.width (elemAddrK k arr tSz) (.v tVal),
          Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
          Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold }
    let bSlow : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (wrapPushId l k) [.v arr, .v tVal]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    ([b0, b1, b2, bStore, bSlow], joinLbl, nextTmp + 6, [dst], [])
  | some (.arrSetUniq dst arr idx val k) =>
    ArrayUniq.expandArrSetUniq l.decProc cold dst arr idx val k cur nextTmp params acc
  | some (.arrEnsureUniq dst src k) =>
    ArrayUniq.expandEnsureUniq cold dst src (ArrayUniq.ensureUniqId l k) cur nextTmp params acc
  | some (.arrPushUniq dst arr val pw) =>
    -- Count-free push (lane D, D3): `arrPush`'s fast path without the count load and its test.
    let k : ElemKind := .packed pw
    let tVal := nextTmp
    let tSz := nextTmp + 1
    let tCap := nextTmp + 2
    let tNewSz := nextTmp + 3
    let tRes := nextTmp + 4
    let slowLbl := cur + 3
    let joinLbl := cur + 4
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8)),
          Lir.Stmt.assign tCap (.load .w64 .zero (cellAddr arr 16))]
        term := .br .uge .w64 (.v tSz) (.v tCap) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.store k.width (elemAddrK k arr tSz) (.v tVal),
          Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
          Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold }
    let bSlow : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (pushUniqWrapId l pw) [.v arr, .v tVal]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    ([b0, b1, bStore, bSlow], joinLbl, nextTmp + 5, [dst], [])

def expandStmts (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (stmts : List Lir.Stmt) (cur : Lir.Label) (nextTmp : Lir.VReg)
    (params : List Lir.VReg) (acc : List Lir.Stmt) : List Lir.Block × Lir.VReg :=
  match stmts with
  | [] =>
    ([{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }], nextTmp)
  | s :: rest =>
    let (pre, cur', nextTmp', params', acc') := stepSingle l cold s cur nextTmp params acc
    let (tail, finalTmp) := expandStmts l rel term cold rest cur' nextTmp' params' acc'
    (pre ++ tail, finalTmp)

def expandBlock (l : Layout) (rel : Lir.Label → Lir.Label)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (b : Lir.Block) : List Lir.Block × Lir.VReg :=
  expandStmts l rel b.term b.cold b.body.toList cur nextTmp b.params []

def expandBlocks (l : Layout) (rel : Lir.Label → Lir.Label) :
    List Lir.Block → Lir.Label → Lir.VReg → List Lir.Block
  | [], _, _ => []
  | b :: bs, cur, nextTmp =>
    let (emitted, nextTmp') := expandBlock l rel cur nextTmp b
    emitted ++ expandBlocks l rel bs (cur + 1 + blockExtra l b) nextTmp'

/-- Inline all core RC and static-kind array fast paths in one LIR function. -/
def inlineCoreFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  let tbl := buildLabelTable (blockExtra l) F.blocks
  { F with blocks := (expandBlocks l (lookupLabelTable tbl F.blocks.size) F.blocks.toList 0 (freshBase F)).toArray }

theorem inlineCoreFunc_eq_spec (l : Layout) (F : Lir.Func) :
    inlineCoreFunc l F =
      { F with blocks := (expandBlocks l (newLabel l F) F.blocks.toList 0 (freshBase F)).toArray } := by
  simp only [inlineCoreFunc, lookupLabelTable_eq_newLabel]

/-- Inline core RC and static-kind array fast paths in all source functions (`f < l.sourceCount`),
leaving all runtime wrappers and procedures (`f ≥ l.sourceCount`) untouched. -/
def inlineCoreProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then inlineCoreFunc l F else F }

@[simp] theorem inlineCoreProgram_funcs_size (l : Layout) (p : Lir.Program) :
    (inlineCoreProgram l p).funcs.size = p.funcs.size := by
  simp [inlineCoreProgram]

/-! ## Inline & Fused Constructor `reset`/`reuse` Fast Paths on the Array Route -/

inductive ArrReuseSite where
  | reset (dst x : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (mask : UInt64)
  | resetU (dst x : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (mask : UInt64)
  | reuse (dst slot : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  | reuseU (dst slot : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  deriving DecidableEq, Repr

inductive ArrReusePair where
  | fusedResetReuse (slot x dst : Lir.VReg) (idx1 : Nat) (lay1 : Rt.Rc.CellLayout) (mask : UInt64)
      (idx2 : Nat) (lay2 : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  | fusedResetUReuseU (slot x dst : Lir.VReg) (lay2 : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  | fusedResetUReuseU1 (slot x dst : Lir.VReg) (lay1 : Rt.Rc.CellLayout) (mask : UInt64) (deadIdx : Nat)
      (lay2 : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  deriving DecidableEq, Repr

/-- Classify a LIR statement in an array-route source function as a constructor `reset`/`reuse`
wrapper call (`arrResetWrapper`, `arrResetUWrapper`, `arrReuseWrapper`, `arrReuseUWrapper`). -/
def classifyReuse (l : Layout) (s : Lir.Stmt) : Option ArrReuseSite :=
  match s with
  | .call [dst] f as =>
    if arrResetWrapper l 0 ≤ f && f < arrResetWrapper l l.ctors.length then
      let idx := f - arrResetWrapper l 0
      match l.ctors[idx]?, as with
      | some c, [.v x, .imm mask] =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if lay.ok && dst != x then some (.reset dst x idx lay cls mask) else none
        | none => none
      | _, _ => none
    else if arrResetUWrapper l 0 ≤ f && f < arrResetUWrapper l l.ctors.length then
      let idx := f - arrResetUWrapper l 0
      match l.ctors[idx]?, as with
      | some c, [.v x, .imm mask] =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if lay.ok && dst != x then some (.resetU dst x idx lay cls mask) else none
        | none => none
      | _, _ => none
    else if arrReuseWrapper l 0 ≤ f && f < arrReuseWrapper l l.ctors.length then
      let idx := f - arrReuseWrapper l 0
      match l.ctors[idx]?, as with
      | some c, .v slot :: args =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if args.length == c.arity && lay.ok && dst != slot && !argsContainVReg dst args then
            some (.reuse dst slot idx lay cls args)
          else none
        | none => none
      | _, _ => none
    else if arrReuseUWrapper l 0 ≤ f && f < arrReuseUWrapper l l.ctors.length then
      let idx := f - arrReuseUWrapper l 0
      match l.ctors[idx]?, as with
      | some c, .v slot :: args =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if args.length == c.arity && lay.ok && dst != slot && !argsContainVReg dst args then
            some (.reuseU dst slot idx lay cls args)
          else none
        | none => none
      | _, _ => none
    else none
  | _ => none

/-- Peephole classifier for adjacent `reset`+`reuse` or `resetU`+`reuseU` on the same slot with
matching size class and `lay1.nobj ≤ lay2.nobj`. -/
def classifyReusePair (l : Layout) (s1 s2 : Lir.Stmt) : Option ArrReusePair :=
  match classifyReuse l s1, classifyReuse l s2 with
  | some (.reset slot x idx1 lay1 cls1 mask), some (.reuse dst slot2 idx2 lay2 cls2 args) =>
    if slot == slot2 && cls1 == cls2 && lay1.nobj ≤ lay2.nobj &&
        (deadFields lay1.nobj mask).isEmpty &&
        dst != x && slot != x && dst != slot &&
        !argsContainVReg dst args && !argsContainVReg slot args then
      some (.fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls2 args)
    else none
  | some (.resetU slot x _ lay1 cls1 mask), some (.reuseU dst slot2 _ lay2 cls2 args) =>
    if slot == slot2 && cls1 == cls2 && lay1.nobj ≤ lay2.nobj &&
        dst != x && slot != x && dst != slot &&
        !argsContainVReg dst args && !argsContainVReg slot args then
      match deadFields lay1.nobj mask with
      | [] => some (.fusedResetUReuseU slot x dst lay2 cls2 args)
      | [deadIdx] => some (.fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls2 args)
      | _ => none
    else none
  | _, _ => none

def reuseSiteExtra : ArrReuseSite → Nat
  | .reset .. => 4
  | .resetU .. => 0
  | .reuse .. => 7
  | .reuseU .. => 0

def reusePairExtra : ArrReusePair → Nat
  | .fusedResetReuse .. => 9
  | .fusedResetUReuseU .. => 0
  | .fusedResetUReuseU1 .. => 2

def reuseStmtExtra (l : Layout) (s : Lir.Stmt) : Nat :=
  match classifyReuse l s with
  | none => 0
  | some site => reuseSiteExtra site

def reuseStmtsExtra (l : Layout) : List Lir.Stmt → Nat
  | [] => 0
  | s1 :: s2 :: rest =>
    match classifyReusePair l s1 s2 with
    | some fp => reusePairExtra fp + reuseStmtsExtra l rest
    | none => reuseStmtExtra l s1 + reuseStmtsExtra l (s2 :: rest)
  | [s] => reuseStmtExtra l s

def reuseBlockExtra (l : Layout) (b : Lir.Block) : Nat :=
  reuseStmtsExtra l b.body.toList

def reuseSiteTemps : ArrReuseSite → Nat
  | .reset _ _ _ lay _ mask => 2 + (deadFields lay.nobj mask).length
  | .resetU _ _ _ lay _ mask => (deadFields lay.nobj mask).length
  | .reuse .. => 5
  | .reuseU .. => 0

def reusePairTemps : ArrReusePair → Nat
  | .fusedResetReuse .. => 7
  | .fusedResetUReuseU .. => 0
  | .fusedResetUReuseU1 .. => 1

def reuseStmtTemps (l : Layout) (s : Lir.Stmt) : Nat :=
  match classifyReuse l s with
  | none => 0
  | some site => reuseSiteTemps site

def reuseStmtsTemps (l : Layout) : List Lir.Stmt → Nat
  | [] => 0
  | s1 :: s2 :: rest =>
    match classifyReusePair l s1 s2 with
    | some fp => reusePairTemps fp + reuseStmtsTemps l rest
    | none => reuseStmtTemps l s1 + reuseStmtsTemps l (s2 :: rest)
  | [s] => reuseStmtTemps l s

def reuseBlockTemps (l : Layout) (b : Lir.Block) : Nat :=
  reuseStmtsTemps l b.body.toList

def newReuseLabel (l : Layout) (F : Lir.Func) (i : Nat) : Nat :=
  i + ((F.blocks.toList.map (reuseBlockExtra l)).take i).sum

theorem lookupLabelTable_eq_newReuseLabel (l : Layout) (F : Lir.Func) :
    lookupLabelTable (buildLabelTable (reuseBlockExtra l) F.blocks) F.blocks.size = newReuseLabel l F := by
  funext i
  exact lookupLabelTable_build (reuseBlockExtra l) F.blocks i

def stepReuseSingle (l : Layout) (cold : Bool) (s : Lir.Stmt) (cur : Lir.Label)
    (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  match classifyReuse l s with
  | none => ([], cur, nextTmp, params, s :: acc)
  | some (.reset dst x idx lay cls mask) =>
    let t0 := nextTmp
    let tRes := nextTmp + 1
    let dead := deadFields lay.nobj mask
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let joinLbl := cur + 4
    let hotBody : List Lir.Stmt :=
      mkDeadLoads x (nextTmp + 2) dead ++
        mkShellStores x hdr lay.nobj ++
        mkDeadDecs l.decProc (nextTmp + 2) dead
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨cur + 3, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
        term := .br .eq .w32 (.v t0) (.imm 0) ⟨cur + 2, []⟩ ⟨cur + 3, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := hotBody.toArray
        term := .jump ⟨joinLbl, [.v x]⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[.call [tRes] (arrResetWrapper l idx) [.v x, .imm mask]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    ([b0, b1, b2, b3], joinLbl, nextTmp + 2 + dead.length, [dst], [])
  | some (.resetU dst x _ lay cls mask) =>
    let dead := deadFields lay.nobj mask
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let bodyStmts : List Lir.Stmt :=
      mkDeadLoads x nextTmp dead ++
        mkShellStores x hdr lay.nobj ++
        mkDeadDecs l.decProc nextTmp dead ++
        [.assign dst (.arg (.v x))]
    ([], cur, nextTmp + dead.length, params, bodyStmts.reverse ++ acc)
  | some (.reuse dst slot _ lay cls args) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let t3 := nextTmp + 3
    let t4 := nextTmp + 4
    let pubLbl := cur + 7
    let headOff := Int.ofNat (8 * cls)
    let bytes := UInt64.ofNat (Rt.Rc.classBytes cls)
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v slot) (.imm 1) ⟨cur + 1, []⟩ ⟨pubLbl, [.v slot]⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w64 .zero (ctxAddr headOff))]
        term := .br .eq .w64 (.v t0) (.imm 0) ⟨cur + 3, []⟩ ⟨cur + 2, []⟩
        cold := true }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr t0)),
          Lir.Stmt.store .w64 (ctxAddr headOff) (.v t1)]
        term := .jump ⟨pubLbl, [.v t0]⟩
        cold := true }
    let b3 : Lir.Block :=
      { body := #[Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr Rt.bumpOff)),
          Lir.Stmt.assign t3 (.load .w64 .zero (ctxAddr Rt.limitOff))]
        term := .brOvf .addC t4 (.v t2) (.imm bytes) ⟨cur + 4, []⟩ ⟨cur + 6, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[]
        term := .br .ule .w64 (.v t4) (.v t3) ⟨cur + 5, []⟩ ⟨cur + 6, []⟩
        cold := true }
    let b5 : Lir.Block :=
      { body := #[Lir.Stmt.store .w64 (ctxAddr Rt.bumpOff) (.v t4)]
        term := .jump ⟨pubLbl, [.v t2]⟩
        cold := true }
    let b6 : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    let pubInit : List Lir.Stmt :=
      Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
    ([b0, b1, b2, b3, b4, b5, b6], pubLbl, nextTmp + 5, [dst], pubInit.reverse)
  | some (.reuseU dst slot _ lay cls args) =>
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let bodyStmts : List Lir.Stmt :=
      .store .w64 (cellAddr slot 0) (.imm hdr) ::
        mkFieldStores slot 0 args ++
        [.assign dst (.arg (.v slot))]
    ([], cur, nextTmp, params, bodyStmts.reverse ++ acc)

def stepReusePair (l : Layout) (cold : Bool) (fp : ArrReusePair) (cur : Lir.Label)
    (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  match fp with
  | .fusedResetUReuseU slot x dst lay2 cls args =>
    let hdr2 := Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
    let fused : List Lir.Stmt :=
      .store .w64 (cellAddr x 0) (.imm hdr2) ::
        mkFieldStores x 0 args ++
        [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
    ([], cur, nextTmp, params, fused.reverse ++ acc)
  | .fusedResetUReuseU1 slot x dst lay1 _ deadIdx lay2 cls args =>
    let t0 := nextTmp
    let joinLbl := cur + 2
    let hdr1 := Rt.Rc.dynamicHeader lay1.nobj cls lay1.tag 1
    let hdr2 := Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign t0 (.load .w64 .zero (cellAddr x (Int.ofNat (8 * (deadIdx + 1))))) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v t0) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := (mkShellStores x hdr1 lay1.nobj ++ [Lir.Stmt.call [] l.decProc [.v t0]]).toArray
        term := .jump ⟨joinLbl, []⟩
        cold := true }
    let fused : List Lir.Stmt :=
      .store .w64 (cellAddr x 0) (.imm hdr2) ::
        mkFieldStores x 0 args ++
        [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
    ([b0, b1], joinLbl, nextTmp + 1, [], fused.reverse)
  | .fusedResetReuse slot x dst idx1 _ mask _ lay2 cls args =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let t3 := nextTmp + 3
    let t4 := nextTmp + 4
    let t5 := nextTmp + 5
    let t6 := nextTmp + 6
    let headOff := Int.ofNat (8 * cls)
    let bytes := UInt64.ofNat (Rt.Rc.classBytes cls)
    let hdr2 := Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
    let pubInit : List Lir.Stmt :=
      Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr2) :: mkFieldStores dst 0 args
    let pubLbl := cur + 9
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
        term := .br .eq .w32 (.v t0) (.imm 0) ⟨pubLbl, [.v x, .v x]⟩ ⟨cur + 2, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[.call [t1] (arrResetWrapper l idx1) [.v x, .imm mask]]
        term := .br .tnz .w64 (.v t1) (.imm 1) ⟨cur + 3, []⟩ ⟨pubLbl, [.v t1, .v t1]⟩
        cold := true }
    let b3 : Lir.Block :=
      { body := #[Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr headOff))]
        term := .br .eq .w64 (.v t2) (.imm 0) ⟨cur + 5, []⟩ ⟨cur + 4, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.assign t3 (.load .w64 .zero (cellAddr t2)),
          Lir.Stmt.store .w64 (ctxAddr headOff) (.v t3)]
        term := .jump ⟨pubLbl, [.v t1, .v t2]⟩
        cold := true }
    let b5 : Lir.Block :=
      { body := #[Lir.Stmt.assign t4 (.load .w64 .zero (ctxAddr Rt.bumpOff)),
          Lir.Stmt.assign t5 (.load .w64 .zero (ctxAddr Rt.limitOff))]
        term := .brOvf .addC t6 (.v t4) (.imm bytes) ⟨cur + 6, []⟩ ⟨cur + 8, []⟩
        cold := true }
    let b6 : Lir.Block :=
      { body := #[]
        term := .br .ule .w64 (.v t6) (.v t5) ⟨cur + 7, []⟩ ⟨cur + 8, []⟩
        cold := true }
    let b7 : Lir.Block :=
      { body := #[Lir.Stmt.store .w64 (ctxAddr Rt.bumpOff) (.v t6)]
        term := .jump ⟨pubLbl, [.v t1, .v t4]⟩
        cold := true }
    let b8 : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    ([b0, b1, b2, b3, b4, b5, b6, b7, b8], pubLbl, nextTmp + 7, [slot, dst], pubInit.reverse)

def expandReuseStmts (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (stmts : List Lir.Stmt) (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg)
    (acc : List Lir.Stmt) : List Lir.Block × Lir.VReg :=
  match stmts with
  | [] =>
    ([{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }], nextTmp)
  | s1 :: rest =>
    match rest with
    | s2 :: rest2 =>
      match classifyReusePair l s1 s2 with
      | some fp =>
        let (pre, cur', nextTmp', params', acc') := stepReusePair l cold fp cur nextTmp params acc
        let (tail, finalTmp) := expandReuseStmts l rel term cold rest2 cur' nextTmp' params' acc'
        (pre ++ tail, finalTmp)
      | none =>
        let (pre, cur', nextTmp', params', acc') := stepReuseSingle l cold s1 cur nextTmp params acc
        let (tail, finalTmp) := expandReuseStmts l rel term cold (s2 :: rest2) cur' nextTmp' params' acc'
        (pre ++ tail, finalTmp)
    | [] =>
      let (pre, cur', nextTmp', params', acc') := stepReuseSingle l cold s1 cur nextTmp params acc
      let (tail, finalTmp) := expandReuseStmts l rel term cold [] cur' nextTmp' params' acc'
      (pre ++ tail, finalTmp)
termination_by stmts.length

def expandReuseBlock (l : Layout) (rel : Lir.Label → Lir.Label)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (b : Lir.Block) : List Lir.Block × Lir.VReg :=
  expandReuseStmts l rel b.term b.cold b.body.toList cur nextTmp b.params []

def expandReuseBlocks (l : Layout) (rel : Lir.Label → Lir.Label) :
    List Lir.Block → Lir.Label → Lir.VReg → List Lir.Block
  | [], _, _ => []
  | b :: bs, cur, nextTmp =>
    let (emitted, nextTmp') := expandReuseBlock l rel cur nextTmp b
    emitted ++ expandReuseBlocks l rel bs (cur + 1 + reuseBlockExtra l b) nextTmp'

/-- Inline and fuse constructor `reset`/`reuse` fast paths in one array-route LIR function. -/
def inlineReuseFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  let tbl := buildLabelTable (reuseBlockExtra l) F.blocks
  { F with blocks := (expandReuseBlocks l (lookupLabelTable tbl F.blocks.size) F.blocks.toList 0 (freshBase F)).toArray }

theorem inlineReuseFunc_eq_spec (l : Layout) (F : Lir.Func) :
    inlineReuseFunc l F =
      { F with blocks := (expandReuseBlocks l (newReuseLabel l F) F.blocks.toList 0 (freshBase F)).toArray } := by
  simp only [inlineReuseFunc, lookupLabelTable_eq_newReuseLabel]

/-- Inline and fuse constructor `reset`/`reuse` fast paths in all source functions
(`f < l.sourceCount`), leaving all runtime wrappers and procedures untouched. -/
def inlineReuseProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then inlineReuseFunc l F else F }

@[simp] theorem inlineReuseProgram_funcs_size (l : Layout) (p : Lir.Program) :
    (inlineReuseProgram l p).funcs.size = p.funcs.size := by
  simp [inlineReuseProgram]

/-- Inline all RC, static-kind array, and fused constructor `reset`/`reuse` fast paths in one
LIR function. -/
def inlineFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  inlineReuseFunc l (inlineCoreFunc l F)

/-- Inline all RC, static-kind array, and fused constructor `reset`/`reuse` fast paths in all
source functions (`f < l.sourceCount`), leaving all runtime wrappers and procedures untouched. -/
def inlineProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  inlineReuseProgram l (inlineCoreProgram l p)

theorem inlineProgram_eq_mapIdx (l : Layout) (p : Lir.Program) :
    inlineProgram l p =
      { p with
        funcs := p.funcs.mapIdx fun i F =>
          if i < l.sourceCount then inlineFunc l F else F } := by
  unfold inlineProgram inlineReuseProgram inlineCoreProgram inlineFunc
  cases p with
  | mk funcs main =>
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_mapIdx]
      split <;> rfl

@[simp] theorem inlineProgram_funcs_size (l : Layout) (p : Lir.Program) :
    (inlineProgram l p).funcs.size = p.funcs.size := by
  simp [inlineProgram]

/-- The program `lowerNative` splits: the source-function fast paths (`inlineProgram`), then the
specialised release (`FastDecArr.install`, which replaces `Gen.decArr` at `l.decProc`). -/
def finishProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  FastDecArr.install l (inlineProgram l p)

@[simp] theorem finishProgram_funcs_size (l : Layout) (p : Lir.Program) :
    (finishProgram l p).funcs.size = p.funcs.size := by
  simp [finishProgram, FastDecArr.install]

@[simp] theorem finishProgram_main (l : Layout) (p : Lir.Program) :
    (finishProgram l p).main = p.main := rfl

/-- Away from `l.decProc`, `finishProgram` is `inlineProgram`. -/
theorem finishProgram_get_ne (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : f ≠ l.decProc) :
    (finishProgram l p).funcs[f]? = (inlineProgram l p).funcs[f]? := by
  simp only [finishProgram, FastDecArr.install, Array.getElem?_mapIdx]
  cases (inlineProgram l p).funcs[f]? with
  | none => rfl
  | some F => simp [hf]

theorem finishProgram_main_upd (l : Layout) (p : Lir.Program) (m : Lir.FunId) :
    finishProgram l { p with main := m } = { finishProgram l p with main := m } := rfl

/-- The roots the cells lowering wraps and exports: every root but the slow entries of `slow`,
which stay internal functions a slow edge calls. -/
def cellsUserRoots (slow : Rt.NatCells.NatSlow) (roots : List (Fir.FunId × String)) :
    List (Fir.FunId × String) :=
  roots.filter fun (f, _) => !Rt.NatCells.natPrims.any fun op => slow.entry op == some f

/-- Certified RC array native lowering with static `ElemKind` specialization, unboxed fixed-width
scalars (`Rt.LowerRaw`), inline RC & array fast paths, and the specialised release
(`FastDecArr.install`, `Gen.decArr` at `l.decProc` replaced by `fastDecArr`) applied right before
`splitCriticalEdges`.

`natCells` is the big-`Nat` switch. Under `true` the ownership gate and the uniqueness analysis run
with the checker in that mode, the array consumption resolves the limb operations
(`ArrayNative.arrStaticOpId`), the `Nat` library reached from the slow entries `slow` must pass
`NatCells.libraryRefusal`, and the functions lower through `NatCells.lowerFunctions` (leaf cells,
tag tests, slow edges) instead of `Rt.LowerRaw.functions`. The consumption and that lowering
share one layout, `NatCells.cellsLayout` over `verifiedArrLayoutCells` (whose arrays built from
lists of naturals that may be cells, and whose arrays listed by `toList` with 64-bit elements that
may be `2^63` or more, are boxed) and the word-defined registers
`WordDefs.checkedWordDefs`, and every root other than a slow entry is exported through the
wrapper `NatCells.wrapRoots` appends (`cellsUserRoots`). Every theorem about this function is
stated at the default, `false`, under which `slow` is unused. -/
def lowerNative (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (natCells : Bool := false) (slow : Rt.NatCells.NatSlow := {}) :
    Except String Rt.Lowered := do
  unless checkScopedProgramN natCells F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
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
  let arrL := if natCells then verifiedArrLayoutCells F else verifiedArrLayout F
  unless Raw.arrLayoutOk F arrL do
    throw (Raw.arrLayoutRefusal F arrL)
  let W := if natCells then WordDefs.checkedWordDefs P.base l arrL else {}
  if natCells then
    if let some why := NatCells.libraryRefusal F arrL W slow then throw why
  let effL := if natCells then NatCells.cellsLayout W arrL else arrL
  let uniqSets :=
    DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs natCells)
  let pairs ←
    consumeAll P effL uniqSets true natCells
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let rawFuncs ←
    if natCells then NatCells.lowerFunctions F l arrL W consumed slow P.base.size
    else
      let rtables := rawTables l arrL consumed
      (Rt.LowerRaw.functions rtables consumed roots (List.range P.base.size)).mapError
        Rt.Error.render
  let isLib : Fir.FunId → Bool :=
    if natCells then (NatCells.reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
    else fun _ => false
  let retWord : Fir.FunId → Bool := if natCells then W.ret else fun _ => false
  let ptrPlan := PtrEq.buildPlan F effL borrows isLib retWord
  let funcs := PtrEq.instrumentFuncs l ptrPlan rawFuncs
  let base : Lir.Program :=
    (finishProgram l (rawProgram l funcs main ll)).splitCriticalEdges
  let program :=
    if natCells then NatCells.wrapRoots l consumed (cellsUserRoots slow roots) base else base
  let roots :=
    if natCells then NatCells.wrappedRoots base.funcs.size (cellsUserRoots slow roots) else roots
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
    (ll : Rt.Rc.Array.ListLayout := {})
    (natCells : Bool := false) (slow : Rt.NatCells.NatSlow := {}) :
    Except String Public.Lowered := do
  let original ← lowerNative config F bodies P borrows uniqs ll natCells slow
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

/-- Certified RC array native lowering for `natCells := true` with explicit per-export parameter
shapes `expParams` and inference seeds `(rootParams, seedDynDatas)` (supporting packed
`StreamShell` `.packed .w8` `ByteArray` intake and multi-root packed struct/array exports). -/
def lowerNativeWith (expParams : Raw.ExportParamShapes)
    (rootParams : Src.NatMap (List Shape.Shape))
    (seedDynDatas : List Fir.ShapeInfer.DynData := [])
    (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (slow : Rt.NatCells.NatSlow := {}) :
    Except String Rt.Lowered := do
  unless checkScopedProgramN true F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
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
  let arrL := verifiedArrLayoutCellsWith expParams rootParams seedDynDatas F
  unless Raw.arrLayoutOkWith expParams F arrL do
    throw (Raw.arrLayoutRefusal F arrL)
  let W := WordDefs.checkedWordDefs P.base l arrL
  if let some why := NatCells.libraryRefusal F arrL W slow then throw why
  let effL := NatCells.cellsLayout W arrL
  let uniqSets :=
    DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs true)
  let pairs ←
    consumeAll P effL uniqSets true true
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let rawFuncs ← NatCells.lowerFunctions F l arrL W consumed slow P.base.size
  let isLib : Fir.FunId → Bool :=
    (NatCells.reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
  let retWord : Fir.FunId → Bool := W.ret
  let ptrPlan := PtrEq.buildPlan F effL borrows isLib retWord
  let funcs := PtrEq.instrumentFuncs l ptrPlan rawFuncs
  let base : Lir.Program :=
    (finishProgram l (rawProgram l funcs main ll)).splitCriticalEdges
  let program := NatCells.wrapRoots l consumed (cellsUserRoots slow roots) base
  let roots := NatCells.wrappedRoots base.funcs.size (cellsUserRoots slow roots)
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

/-- Public wrapper around `ArrayInline.lowerNativeWith` installing `cx_drop` (`Gen.decArr`). -/
def lowerPublicWith (expParams : Raw.ExportParamShapes)
    (rootParams : Src.NatMap (List Shape.Shape))
    (seedDynDatas : List Fir.ShapeInfer.DynData := [])
    (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (slow : Rt.NatCells.NatSlow := {}) :
    Except String Public.Lowered := do
  let original ← lowerNativeWith expParams rootParams seedDynDatas config F bodies P borrows uniqs ll
    slow
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.ArrayInline
