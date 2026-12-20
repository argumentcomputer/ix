import IxCC.Fir.Shape
import IxCC.Fir.ShapeInfer
import IxCC.Src.Syntax
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Zero-TCB Polyvariant `ShapeInfer` (`IxCCAiur.PolyShapeInfer`)

Splits monovariant polymorphic containers (`Option`, `Prod`, `List`, `Except`,
`Sigma`, `Sum`, etc.) whose fields collapsed to `.any` in `IxCC.Fir.ShapeInfer`
into distinct `DataDecl` entries per concrete instantiation via Union-Find flow
partitioning, then deduplicates structurally identical `DataDecl`s.

* **Zero TCB expansion**: every proposed `ShapeCert` is independently decided by
  the existing certified `IxCC.Fir.Shape.check`. If `Fir.Shape.check` ever
  declines the polyvariant proposal, `inferChecked` falls back cleanly to
  monovariant `IxCC.Fir.ShapeInfer.run`.
* **Zero proof changes**: `Fir.Shape.check` (`ShapeCert.WF`) already allows
  multiple `DataDecl` entries in `cert.datas` to share constructor keys from the
  same inductive, and `TypedRep`/`TypedLower`/`TypedBackward` key every data
  representation by `d : Nat` (`Prog::D<d>`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.PolyShapeInfer

open IxCC.Shape (Shape DataDecl)
open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Program CtorInfo)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.Fir.ShapeInfer (Config Group Tables FunInfo
  join joinOpt joinList tables keyIndex funInfos
  setVarT argShape? argShapes? boolEnum? paramVars)

/-! ## 1. Imperative Steensgaard Union-Find with Congruence Closure (Pure Total `Id.run`) -/

private structure UF where
  parent : Array Nat := #[]
  children : Array (List ((Nat × Nat × Nat) × Nat)) := #[]

private def UF.add (uf : UF) : Nat × UF :=
  let id := uf.parent.size
  (id, { parent := uf.parent.push id, children := uf.children.push [] })

private def UF.find (uf : UF) (x : Nat) : Nat × UF := Id.run do
  let mut cur := x
  let mut trail : Array Nat := #[]
  for _ in [0:uf.parent.size + 1] do
    let p := uf.parent.getD cur cur
    if p == cur then break
    trail := trail.push cur
    cur := p
  let mut par := uf.parent
  for t in trail do
    if t < par.size then
      par := par.set! t cur
  return (cur, { uf with parent := par })

private def UF.fieldChild (uf : UF) (x origD ci fi : Nat) : Nat × UF :=
  let (r, uf1) := uf.find x
  let key := (origD, ci, fi)
  let cs := uf1.children.getD r []
  match cs.find? (·.1 == key) with
  | some (_, cid) => (cid, uf1)
  | none =>
    let (cid, uf2) := uf1.add
    let cs' := (key, cid) :: uf2.children.getD r []
    let children' := if r < uf2.children.size then uf2.children.set! r cs' else uf2.children
    (cid, { uf2 with children := children' })

private def UF.union (uf0 : UF) (a b : Nat) : Bool × UF := Id.run do
  let mut uf := uf0
  let mut work : List (Nat × Nat) := [(a, b)]
  let mut anyChanged := false
  for _ in [0:uf0.parent.size * 4 + 1] do
    match work with
    | [] => break
    | (x, y) :: rest =>
      work := rest
      let (rx, uf1) := uf.find x
      let (ry, uf2) := uf1.find y
      uf := uf2
      if rx != ry then
        let (lo, hi) := if rx < ry then (rx, ry) else (ry, rx)
        if hi < uf.parent.size then
          anyChanged := true
          let loCs := uf.children.getD lo []
          let hiCs := uf.children.getD hi []
          let mut nextLoCs := loCs
          for (key, hiChild) in hiCs do
            match nextLoCs.find? (·.1 == key) with
            | some (_, loChild) => work := (loChild, hiChild) :: work
            | none => nextLoCs := (key, hiChild) :: nextLoCs
          let parent' := uf.parent.set! hi lo
          let children1 := uf.children.set! lo nextLoCs
          let children2 := children1.set! hi []
          uf := { parent := parent', children := children2 }
  return (anyChanged, uf)

/-! ## 2. Steensgaard Flow-Class Partitioning of Polluted Polymorphic Containers -/

private inductive SlotKey where
  | var (f : FunId) (x : Var)
  | param (f : FunId) (idx : Nat)
  | ret (f : FunId)
  | jpParam (f : FunId) (j : JoinId) (idx : Nat)
  | monoData (origD : Nat)
  | monoField (origD : Nat) (ci : Nat) (fi : Nat)
  deriving BEq, Hashable, DecidableEq

private def dataHasAnyField (D : DataDecl IxCC.Key.CtorKey) : Bool :=
  D.ctors.any fun (_, fl) => fl.any (· == .any)

private structure FlowState where
  uf : UF := {}
  slots : Std.HashMap SlotKey Nat := {}

private def FlowState.getOrAdd (st : FlowState) (key : SlotKey) : Nat × FlowState :=
  match st.slots[key]? with
  | some id => (id, st)
  | none =>
    let (id, uf') := st.uf.add
    (id, { uf := uf', slots := st.slots.insert key id })

private def FlowState.unionKeys (st : FlowState) (k1 k2 : SlotKey) : Bool × FlowState :=
  let (id1, st1) := st.getOrAdd k1
  let (id2, st2) := st1.getOrAdd k2
  let (ch, uf') := st2.uf.union id1 id2
  (ch, { st2 with uf := uf' })

private def FlowState.unionFieldVar (st : FlowState) (f : FunId) (ownerVar : Var)
    (origD ci fi : Nat) (valVar : Var) : Bool × FlowState :=
  let (oid, st1) := st.getOrAdd (.var f ownerVar)
  let (cid, uf1) := st1.uf.fieldChild oid origD ci fi
  let st2 : FlowState := { st1 with uf := uf1 }
  let (vid, st3) := st2.getOrAdd (.var f valVar)
  let (ch, uf2) := st3.uf.union cid vid
  (ch, { st3 with uf := uf2 })

private def ctorOrigOf (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat)) :
    IxCC.Key.CtorKey → Option (Nat × Nat)
  | .src cid => ctorOrigMap[cid]?
  | _ => none

mutual

private def walkFlowCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) : Code → FlowState → FlowState
  | .bind y r k, s0 =>
    let s := Id.run do
      let mut s := s0
      match r with
      | .arg (.var z) =>
        (_, s) := s.unionKeys (.var f y) (.var f z)
      | .call g as =>
        for (a, idx) in as.zipIdx do
          if let .var z := a then
            (_, s) := s.unionKeys (.var f z) (.param g idx)
        (_, s) := s.unionKeys (.var f y) (.ret g)
      | .ctor c _ =>
        if let some (origD, _) := ctorOrigOf ctorOrigMap c.key then
          (_, s) := s.getOrAdd (.var f y)
          if !polluted.contains origD then
            (_, s) := s.unionKeys (.var f y) (.monoData origD)
        else if let .src _ := c.key then
          (_, s) := s.getOrAdd (.var f y)
      | .proj z c _ =>
        if let some (origD, _) := ctorOrigOf ctorOrigMap c then
          (_, s) := s.getOrAdd (.var f z)
          if !polluted.contains origD then
            (_, s) := s.unionKeys (.var f z) (.monoData origD)
      | _ => ()
      return s
    walkFlowCode ctorOrigMap polluted f k s
  | .jp j ps _ b k, s0 =>
    let s := Id.run do
      let mut s := s0
      for (p, idx) in ps.zipIdx do
        (_, s) := s.unionKeys (.var f p) (.jpParam f j idx)
      return s
    walkFlowCode ctorOrigMap polluted f k (walkFlowCode ctorOrigMap polluted f b s)
  | .jmp j as, s0 =>
    Id.run do
      let mut s := s0
      for (a, idx) in as.zipIdx do
        if let .var z := a then
          (_, s) := s.unionKeys (.var f z) (.jpParam f j idx)
      return s
  | .case _ alts dflt, s0 =>
    walkFlowOpt ctorOrigMap polluted f dflt (walkFlowAlts ctorOrigMap polluted f alts s0)
  | .ret (.var z), s0 =>
    (s0.unionKeys (.var f z) (.ret f)).2
  | .tcall g as, s0 =>
    Id.run do
      let mut s := s0
      for (a, idx) in as.zipIdx do
        if let .var z := a then
          (_, s) := s.unionKeys (.var f z) (.param g idx)
      (_, s) := s.unionKeys (.ret f) (.ret g)
      return s
  | _, s0 => s0

private def walkFlowAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) : List Alt → FlowState → FlowState
  | [], s => s
  | .mk _ b :: rest, s =>
    walkFlowAlts ctorOrigMap polluted f rest (walkFlowCode ctorOrigMap polluted f b s)

private def walkFlowOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) : Option Code → FlowState → FlowState
  | none, s => s
  | some c, s => walkFlowCode ctorOrigMap polluted f c s

end

private def addFlowEdges (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) (fd : IxCC.Fir.Fun) (st0 : FlowState) : FlowState := Id.run do
  let mut st := st0
  for ((p, _), idx) in fd.params.zipIdx do
    (_, st) := st.unionKeys (.var f p) (.param f idx)
  return walkFlowCode ctorOrigMap polluted f fd.body st

mutual

private def walkFieldCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) :
    Code → Bool × FlowState → Bool × FlowState
  | .bind y r k, (ch0, s0) =>
    let (ch, s) := Id.run do
      let mut ch := ch0
      let mut s := s0
      match r with
      | .ctor c as =>
        if let some (origD, ci) := ctorOrigOf ctorOrigMap c.key then
          let isPoll := polluted.contains origD
          for (a, fi) in as.zipIdx do
            if let .var z := a then
              let (uCh, s2) :=
                if selfRecFields.contains (origD, ci, fi) then
                  s.unionKeys (.var f z) (.var f y)
                else if isPoll then
                  s.unionFieldVar f y origD ci fi z
                else
                  s.unionKeys (.var f z) (.monoField origD ci fi)
              ch := ch || uCh
              s := s2
      | .proj z c fi =>
        if let some (origD, ci) := ctorOrigOf ctorOrigMap c then
          let (uCh, s2) :=
            if selfRecFields.contains (origD, ci, fi) then
              s.unionKeys (.var f y) (.var f z)
            else if polluted.contains origD then
              s.unionFieldVar f z origD ci fi y
            else
              s.unionKeys (.var f y) (.monoField origD ci fi)
          ch := ch || uCh
          s := s2
      | _ => ()
      return (ch, s)
    walkFieldCode ctorOrigMap polluted selfRecFields f k (ch, s)
  | .jp _ _ _ b k, acc =>
    walkFieldCode ctorOrigMap polluted selfRecFields f k
      (walkFieldCode ctorOrigMap polluted selfRecFields f b acc)
  | .case _ alts dflt, acc =>
    walkFieldOpt ctorOrigMap polluted selfRecFields f dflt
      (walkFieldAlts ctorOrigMap polluted selfRecFields f alts acc)
  | _, acc => acc

private def walkFieldAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) :
    List Alt → Bool × FlowState → Bool × FlowState
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    walkFieldAlts ctorOrigMap polluted selfRecFields f rest
      (walkFieldCode ctorOrigMap polluted selfRecFields f b acc)

private def walkFieldOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) :
    Option Code → Bool × FlowState → Bool × FlowState
  | none, acc => acc
  | some c, acc => walkFieldCode ctorOrigMap polluted selfRecFields f c acc

end

private def addFieldEdges (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat)) (f : FunId) (fd : IxCC.Fir.Fun)
    (st0 : FlowState) : Bool × FlowState :=
  walkFieldCode ctorOrigMap polluted selfRecFields f fd.body (false, st0)

/-! ## 3. O(1) `Array`-Backed Polyvariant Forward Data-Flow Fixpoint -/

private structure PolySt where
  vars : Array (Src.NatMap Shape)
  params : Array (List (Option Shape))
  rets : Array (Option Shape)
  fields : Array (Array (Array (Option Shape)))
  changed : Bool := false

private def PolySt.touch (st : PolySt) (ch : Bool) : PolySt :=
  if ch then { st with changed := true } else st

private structure PolyW where
  vm : Src.NatMap Shape
  st : PolySt

private structure PolyCxBase where
  closureIds : List (IxCC.Key.CtorKey × Nat) := []
  P : Program
  datasArr : Array Group
  srcKindMap : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind
  boolEnum : Option IxCC.Src.CId
  siteData : Std.HashMap (FunId × Var) (Nat × Nat)
  siteEnum : Std.HashMap (FunId × Var) IxCC.Src.CId := {}

private structure PolyCx where
  base : PolyCxBase
  widen : Bool
  f : FunId
  jps : Src.NatMap (List Var)
  paramList : List Var := []

private def fastClassify (srcKindMap : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind) :
    IxCC.Key.CtorKey → IxCC.Fir.ShapeInfer.Kind
  | .clo _ _ => .clo
  | .src cid => srcKindMap.getD cid .other
  | .arr => .other

private def joinFieldsFast (widen : Bool) (st : PolySt) (vm : Src.NatMap Shape)
    (d ci : Nat) (as : List Arg) : PolySt :=
  if hd : d < st.fields.size then
    let ctors := st.fields[d]
    if hci : ci < ctors.size then
      let cur := ctors[ci]
      if cur.size != as.length then st
      else Id.run do
        let mut next := cur
        let mut ch := false
        for (a, i) in as.zipIdx do
          if hi : i < next.size then
            let old := next[i]
            let new := joinOpt widen old (argShape? vm a)
            if new != old then
              next := next.set i new
              ch := true
        if !ch then return st
        else
          let ctors' := ctors.set ci next
          let fields' := st.fields.set d ctors'
          return { st with fields := fields', changed := true }
    else st
  else st

private def callArgsFast (widen : Bool) (w : PolyW) (g : FunId) (as : List Arg) : PolyW :=
  if hg : g < w.st.params.size then
    let cur := w.st.params[g]
    let new := joinList widen cur (as.map (argShape? w.vm))
    if new == cur then w
    else { w with st := { w.st with params := w.st.params.set g new, changed := true } }
  else w

private def joinRetFast (widen : Bool) (f : FunId) (w : PolyW) (r : Option Shape) : PolyW :=
  match r with
  | none => w
  | some σ =>
    if hf : f < w.st.rets.size then
      match w.st.rets[f] with
      | none =>
        { w with st := { w.st with rets := w.st.rets.set f (some σ), changed := true } }
      | some old =>
        let new := join widen old σ
        if new == old then w
        else { w with st := { w.st with rets := w.st.rets.set f (some new), changed := true } }
    else w

private def jmpArgsFast (widen : Bool) : List Var → List Arg → PolyW → PolyW
  | p :: ps, a :: as, w =>
    let (vm, ch) := setVarT {} [] widen w.vm p (argShape? w.vm a)
    jmpArgsFast widen ps as { vm, st := w.st.touch ch }
  | _, _, w => w

private def polyRhsShapeFast (cx : PolyCx) (w : PolyW) (lhs : Var) : Rhs → Option Shape × PolyW
  | .arg a => (argShape? w.vm a, w)
  | .ctor c as =>
    match cx.base.siteData[(cx.f, lhs)]? with
    | some (d, ci) =>
      let okLen := match w.st.fields[d]?.bind (·[ci]?) with
        | some arr => arr.size == as.length
        | none => false
      if okLen then
        (some (.data d), { w with st := joinFieldsFast cx.widen w.st w.vm d ci as })
      else (some .any, w)
    | none =>
      match cx.base.siteEnum[(cx.f, lhs)]? with
      | some ind => (some (if as.isEmpty then .enum ind else .any), w)
      | none =>
        match fastClassify cx.base.srcKindMap c.key with
        | .clo =>
          match cx.base.closureIds.lookup c.key with
          | none => (some (.fn .any .any), w)
          | some d =>
            (some (.data d), { w with st := joinFieldsFast cx.widen w.st w.vm d 0 as })
        | .enum ind => (some (if as.isEmpty then .enum ind else .any), w)
        | .data d ci =>
          let okLen := match w.st.fields[d]?.bind (·[ci]?) with
            | some arr => arr.size == as.length
            | none => false
          if okLen then
            (some (.data d), { w with st := joinFieldsFast cx.widen w.st w.vm d ci as })
          else (some .any, w)
        -- `buildSrcKindMap` records only `.enum` and `.data` kinds, so `fastClassify` never
        -- returns `ShapeInfer`'s list or auto-specialized kinds; like `.other` they claim nothing
        -- (`.any`), and `Fir.Shape.check` decides every proposal.
        | .other | .listNil | .listCons | .autoStruct _ | .autoOptNone _ | .autoOptSome .. =>
          (some .any, w)
  | .proj y c i =>
    match w.vm.get? y with
    | none => (none, w)
    | some (.data d) =>
      match (cx.base.datasArr[d]?).bind fun g => keyIndex c g.ctors 0 with
      | some ci =>
        match w.st.fields[d]?.bind (·[ci]?) |>.bind (·[i]?) with
        | some s => (s, w)
        | none => (some .any, w)
      | none => (some .any, w)
    | some (.natLt a) =>
      if cx.base.P.known.natSucc == some c && i == 0 then (some (.natLt a), w)
      else (some .any, w)
    | some (.word wd) =>
      if cx.base.P.known.natSucc == some c && i == 0 then (some (.natLt wd.size), w)
      else (some .any, w)
    | some σ =>
      if σ.le .nat && cx.base.P.known.natSucc == some c && i == 0 then (some .nat, w)
      else (some .any, w)
  | .prim op as =>
    -- If a non-numeric shape (`.data`/`.enum`/`.irr`) reaches a numeric primitive
    -- (e.g., in an unreachable arm of a defunctionalized `apply_k` dispatcher),
    -- widen that operand (and matching function parameter) to `.any` so
    -- `TypedLower` coerces through `.obj` instead of rejecting `.data -> .nat`.
    let w1 := as.foldl (init := w) fun acc a =>
      match a with
      | .var v =>
        match acc.vm.get? v with
        | some (.data _) | some (.enum _) | some .irr =>
          let (vm', ch1) := setVarT {} [] cx.widen acc.vm v (some .any)
          let st1 := acc.st.touch ch1
          let st2 := match cx.paramList.findIdx? (· == v) with
            | some idx =>
              if hf : cx.f < st1.params.size then
                let cur := st1.params[cx.f]
                let next := cur.set idx (some .any)
                if next == cur then st1
                else { st1 with params := st1.params.set cx.f next, changed := true }
              else st1
            | none => st1
          { vm := vm', st := st2 }
        | _ => acc
      | _ => acc
    if IxCC.Fir.Shape.isBoolPrim op then
      match cx.base.boolEnum with
      | some ind => (some (.enum ind), w1)
      | none => (some .any, w1)
    else ((argShapes? w1.vm as).map (IxCC.Fir.Shape.primShape op), w1)
  | .call g as =>
    let ret? := (w.st.rets[g]?).getD none
    (ret?, callArgsFast cx.widen w g as)

mutual

private def polyGoCodeFast (cx : PolyCx) : Code → PolyW → PolyW
  | .bind x r k, w =>
    let (s, w1) := polyRhsShapeFast cx w x r
    let (vm, ch) := setVarT {} [] cx.widen w1.vm x s
    polyGoCodeFast cx k { vm, st := w1.st.touch ch }
  | .jp _ _ _ body k, w => polyGoCodeFast cx k (polyGoCodeFast cx body w)
  | .jmp j as, w => jmpArgsFast cx.widen (cx.jps.getD j []) as w
  | .case _ alts d, w => polyGoOptFast cx d (polyGoAltsFast cx alts w)
  | .ret a, w => joinRetFast cx.widen cx.f w (argShape? w.vm a)
  | .tcall g as, w =>
    let w1 := callArgsFast cx.widen w g as
    joinRetFast cx.widen cx.f w1 ((w1.st.rets[g]?).getD none)
  | .trap, w => w

private def polyGoAltsFast (cx : PolyCx) : List Alt → PolyW → PolyW
  | [], w => w
  | .mk _ b :: rest, w => polyGoAltsFast cx rest (polyGoCodeFast cx b w)

private def polyGoOptFast (cx : PolyCx) : Option Code → PolyW → PolyW
  | none, w => w
  | some c, w => polyGoCodeFast cx c w

end

private def polyFunPassFast (cxBase : PolyCxBase) (widen : Bool) (st : PolySt) (fi : FunInfo) : PolySt :=
  let paramList := fi.fd.params.map (·.1)
  let cx : PolyCx := { base := cxBase, widen, f := fi.f, jps := fi.jps, paramList }
  let curVm := st.vars.getD fi.f .leaf
  let curPs := st.params.getD fi.f []
  -- `paramVars {} []` is `ShapeInfer.setVarT {} []`'s join (no array-specialization tables), the
  -- join this pass uses everywhere else.
  let (vm, ch) := paramVars {} [] widen paramList curPs (curVm, false)
  let w := polyGoCodeFast cx fi.fd.body { vm, st := st.touch ch }
  if hf : fi.f < w.st.vars.size then
    { w.st with vars := w.st.vars.set fi.f w.vm }
  else w.st

private def fillFast (funs : List FunInfo) (st0 : PolySt) : PolySt := Id.run do
  -- 1. Unseen function parameters.
  let mut params := st0.params
  let mut ch := false
  for fi in funs do
    if hf : fi.f < params.size then
      let cur := params[fi.f]
      if cur.any (·.isNone) then
        params := params.set fi.f (cur.map fun s => some (s.getD .any))
        ch := true
  if ch then return { st0 with params, changed := true }
  -- 2. Unseen join parameters.
  let mut vars := st0.vars
  for fi in funs do
    if hf : fi.f < vars.size then
      let vm := vars[fi.f]
      let missing := (fi.jps.toList.flatMap (·.2)).filter fun p => (vm.get? p).isNone
      if !missing.isEmpty then
        vars := vars.set fi.f (missing.foldl (fun m p => m.insert p .any) vm)
        ch := true
  if ch then return { st0 with vars, changed := true }
  -- 3. Unseen constructor fields.
  let mut fields := st0.fields
  let mut anyNone := false
  for d in [:fields.size] do
    if anyNone then break
    if hd : d < fields.size then
      let ctors := fields[d]
      for ci in [:ctors.size] do
        if hci : ci < ctors.size then
          if ctors[ci].any (·.isNone) then
            anyNone := true
            break
  if anyNone then
    fields := fields.map fun ctors =>
      ctors.map fun fl => fl.map fun s => some (s.getD .any)
    return { st0 with fields, changed := true }
  -- 4. Unseen function results.
  let mut rets := st0.rets
  for fi in funs do
    if hf : fi.f < rets.size then
      if rets[fi.f].isNone then
        rets := rets.set fi.f (some .any)
        ch := true
  if ch then return { st0 with rets, changed := true }
  return st0

private def polyLoopFast (cxBase : PolyCxBase) (cfg : Config) (funs : List FunInfo) :
    Nat → Nat → PolySt → PolySt
  | 0, _, st => st
  | fuel + 1, i, st =>
    let st1 := funs.foldl (polyFunPassFast cxBase (decide (cfg.widenAfter ≤ i))) { st with changed := false }
    if st1.changed then polyLoopFast cxBase cfg funs fuel (i + 1) st1
    else
      let st2 := fillFast funs st1
      if st2.changed then polyLoopFast cxBase cfg funs fuel (i + 1) st2 else st1

private def polyInitialFast (P : Program) (cfg : Config) (t : Tables) (funs : List FunInfo) : PolySt := Id.run do
  let maxFid := funs.foldl (fun m fi => max m (fi.f + 1)) P.size
  let vars : Array (Src.NatMap Shape) := Array.replicate maxFid .leaf
  let mut params : Array (List (Option Shape)) := Array.replicate maxFid []
  for fi in funs do
    if hf : fi.f < params.size then
      let initShape := if P.exports.contains fi.f then some cfg.rootParam else none
      params := params.set fi.f (List.replicate fi.fd.params.length initShape)
  let rets : Array (Option Shape) := Array.replicate maxFid none
  let fields : Array (Array (Array (Option Shape))) :=
    t.datas.toArray.map fun g =>
      g.ctors.toArray.map fun e => Array.replicate e.2 none
  return { vars, params, rets, fields, changed := false }

private def polyCertOfFast (t : Tables) (funs : List FunInfo) (st : PolySt) : ShapeCert :=
  let funs' := funs.foldl (init := (.leaf : Src.NatMap FunShapes)) fun m fi =>
    let vm := st.vars.getD fi.f .leaf
    let ps := st.params.getD fi.f []
    let vm := ((fi.fd.params.map (·.1)).zip ps).foldl (init := vm) fun m e =>
      m.insert e.1 (e.2.getD .any)
    let vars := vm.toList.foldl (init := (.leaf : Src.NatMap Shape)) fun m e =>
      if e.2 == .any then m else m.insert e.1 e.2
    let joins := fi.jps.toList.foldl (init := (.leaf : Src.NatMap (List Shape))) fun m e =>
      m.insert e.1 (e.2.map fun p => vars.getD p .any)
    m.insert fi.f
      { params := (fi.fd.params.map (·.1)).map fun x => vars.getD x .any
        ret := ((st.rets[fi.f]?).getD none).getD .any
        vars, joins }
  let datas' := (t.datas.zip st.fields.toList).map fun (g, fls) =>
    { ind := g.ind, params := []
      ctors := (g.ctors.zip fls.toList).map fun (c, fl) => (c.1, fl.toList.map (·.getD .any))
      struct := g.ctors.length == 1 }
  { funs := funs', datas := datas', enums := t.enums }

private def buildSrcKindMap (t : Tables) (limitDatas : Nat) :
    Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind := Id.run do
  let mut m : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind := {}
  for (ind, ks) in t.enums do
    for k in ks do
      if let .src cid := k then
        m := m.insert cid (.enum ind)
  for (g, d) in (t.datas.take limitDatas).zipIdx do
    for ((k, _), ci) in g.ctors.zipIdx do
      if let .src cid := k then
        m := m.insert cid (.data d ci)
  return m

/-! ## 4. Structural `DataDecl` Deduplication (Big-Nat Flow-Preserving) -/

private def natLimit56 : Nat := 2 ^ 56

private def isUnboundedNatShapePoly : Shape → Bool
  | .nat => true
  | .natLt b => decide (b > natLimit56 && b != 2 ^ 64)
  | _ => false

private def isNatArithPrimPoly : IxCC.Lam.Prim → Bool
  | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod
  | .natPow | .natGcd | .natLand | .natLor | .natXor | .natShl | .natShr => true
  | _ => false

private structure MulGraphPoly where
  edges : Std.HashMap (Nat × Nat) (List (Nat × Nat)) := {}
  muls : List (FunId × Var × List Var) := []

private def MulGraphPoly.addEdge (g : MulGraphPoly) (u v : Nat × Nat) : MulGraphPoly :=
  let prev := g.edges[u]?.getD []
  if prev.contains v then g else { g with edges := g.edges.insert u (v :: prev) }

mutual

private def collectMulGraphPolyCode (P : Program) (f : FunId)
    (jps : Std.HashMap JoinId (List Var)) : Code → MulGraphPoly → MulGraphPoly
  | .bind y r k, g0 =>
    let g1 := Id.run do
      let mut g := g0
      let yNode := (f, y + 1)
      match r with
      | .arg (.var x) => g := g.addEdge (f, x + 1) yNode
      | .prim op as =>
        if isNatArithPrimPoly op then
          for a in as do
            if let .var x := a then g := g.addEdge (f, x + 1) yNode
          if op == .natMul then
            let vs := as.filterMap fun | .var x => some x | _ => none
            g := { g with muls := (f, y, vs) :: g.muls }
      | .ctor c as =>
        if P.known.natSucc == some c.key then
          for a in as do
            if let .var x := a then g := g.addEdge (f, x + 1) yNode
      | .proj z c idx =>
        if P.known.natSucc == some c && idx == 0 then
          g := g.addEdge (f, z + 1) yNode
      | .call callee as =>
        if let some cfd := P.fun? callee then
          for ((gp, _), a) in cfd.params.zip as do
            if let .var x := a then g := g.addEdge (f, x + 1) (callee, gp + 1)
        g := g.addEdge (callee, 0) yNode
      | _ => ()
      return g
    collectMulGraphPolyCode P f jps k g1
  | .jp j ps _ b k, g0 =>
    let jps' := jps.insert j ps
    collectMulGraphPolyCode P f jps' k (collectMulGraphPolyCode P f jps' b g0)
  | .jmp j as, g0 =>
    Id.run do
      let mut g := g0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if let .var x := a then g := g.addEdge (f, x + 1) (f, p + 1)
      return g
  | .case _ alts dflt, g0 =>
    collectMulGraphPolyOpt P f jps dflt (collectMulGraphPolyAlts P f jps alts g0)
  | .ret (.var x), g0 => g0.addEdge (f, x + 1) (f, 0)
  | .ret _, g0 => g0
  | .tcall callee as, g0 =>
    Id.run do
      let mut g := g0
      if let some cfd := P.fun? callee then
        for ((gp, _), a) in cfd.params.zip as do
          if let .var x := a then g := g.addEdge (f, x + 1) (callee, gp + 1)
      g := g.addEdge (callee, 0) (f, 0)
      return g
  | .trap, g0 => g0

private def collectMulGraphPolyAlts (P : Program) (f : FunId)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → MulGraphPoly → MulGraphPoly
  | [], g => g
  | .mk _ b :: rest, g =>
    collectMulGraphPolyAlts P f jps rest (collectMulGraphPolyCode P f jps b g)

private def collectMulGraphPolyOpt (P : Program) (f : FunId)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → MulGraphPoly → MulGraphPoly
  | none, g => g
  | some c, g => collectMulGraphPolyCode P f jps c g

end

/-- Identify `.prim .natMul` bindings whose output lies on a directed scalar `Nat`
value-flow cycle back to one of its own operands (e.g. `mult := mult * 256` in
`decodeNatBlobAux`), avoiding false positives on non-accumulating `k * x` multiplies
inside structurally recursive functions. -/
private def cyclicNatMulSitesPoly (P : Program) : Std.HashSet (FunId × Var) := Id.run do
  let mut g : MulGraphPoly := {}
  for (f, fd) in P.funList do
    g := collectMulGraphPolyCode P f {} fd.body g
  let mut out : Std.HashSet (FunId × Var) := {}
  for (f, y, opVars) in g.muls do
    if opVars.isEmpty then continue
    let start : Nat × Nat := (f, y + 1)
    let mut targets : Std.HashSet (Nat × Nat) := ({} : Std.HashSet (Nat × Nat)).insert start
    for x in opVars do
      targets := targets.insert (f, x + 1)
    let mut seen : Std.HashSet (Nat × Nat) := {}
    let mut work : List (Nat × Nat) := g.edges[start]?.getD []
    let mut hit := false
    for _ in [0:4096] do
      match work with
      | [] => break
      | cur :: rest =>
        work := rest
        if targets.contains cur then
          hit := true
          break
        if !seen.contains cur then
          seen := seen.insert cur
          for nxt in g.edges[cur]?.getD [] do
            if !seen.contains nxt then
              work := nxt :: work
    if hit then
      out := out.insert (f, y)
  return out

private structure BigPolySt where
  vars : Std.HashSet (FunId × Var) := {}
  rets : Std.HashSet FunId := {}
  fields : Std.HashSet (Nat × Nat × Nat) := {}
  changed : Bool := false

private def BigPolySt.markVar (st : BigPolySt) (f : FunId) (x : Var) : BigPolySt :=
  if st.vars.contains (f, x) then st else { st with vars := st.vars.insert (f, x), changed := true }

private def BigPolySt.markRet (st : BigPolySt) (f : FunId) : BigPolySt :=
  if st.rets.contains f then st else { st with rets := st.rets.insert f, changed := true }

private def BigPolySt.markField (st : BigPolySt) (d ci fi : Nat) : BigPolySt :=
  if st.fields.contains (d, ci, fi) then st
  else { st with fields := st.fields.insert (d, ci, fi), changed := true }

private def dataCtorIdxPoly (D : DataDecl IxCC.Key.CtorKey) (k : IxCC.Key.CtorKey) :
    Option (Nat × List Shape) :=
  let rec go (i : Nat) : List (IxCC.Key.CtorKey × List Shape) → Option (Nat × List Shape)
    | [] => none
    | (k', fl) :: rest => if k' == k then some (i, fl) else go (i + 1) rest
  go 0 D.ctors

private def argBigPoly (st : BigPolySt) (f : FunId) : Arg → Bool
  | .var z => st.vars.contains (f, z)
  | .lit (.nat n) => decide (n ≥ natLimit56)
  | _ => false

mutual

private def bigPolyStepCode (P : Program) (cert : ShapeCert)
    (datasArr : Array (DataDecl IxCC.Key.CtorKey))
    (cyclicMuls : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : Code → BigPolySt → BigPolySt
  | .bind y r k, st0 =>
    let st := Id.run do
      let mut st := st0
      let yBigCand := isUnboundedNatShapePoly (fs.var y)
      match r with
      | .arg a =>
        if yBigCand && argBigPoly st f a then st := st.markVar f y
      | .prim op as =>
        if yBigCand && isNatArithPrimPoly op then
          let isSeed := op == .natPow || op == .natShl ||
            (op == .natMul && cyclicMuls.contains (f, y))
          if isSeed || as.any (argBigPoly st f) then
            st := st.markVar f y
      | .call g as =>
        if let some gfd := P.fun? g then
          let gfs := cert.fn g
          for ((gp, _), a) in gfd.params.zip as do
            if isUnboundedNatShapePoly (gfs.var gp) && argBigPoly st f a then
              st := st.markVar g gp
        if yBigCand && st.rets.contains g then
          st := st.markVar f y
      | .ctor c as =>
        if let .data d := fs.var y then
          if let some D := datasArr[d]? then
            if let some (ci, fl) := dataCtorIdxPoly D c.key then
              for ((a, sh), idx) in (as.zip fl).zipIdx do
                if isUnboundedNatShapePoly sh && argBigPoly st f a then
                  st := st.markField d ci idx
        else if yBigCand && P.known.natSucc == some c.key && as.any (argBigPoly st f) then
          st := st.markVar f y
      | .proj z c idx =>
        if yBigCand then
          match fs.var z with
          | .data d =>
            if let some D := datasArr[d]? then
              if let some (ci, _) := dataCtorIdxPoly D c then
                if st.fields.contains (d, ci, idx) then
                  st := st.markVar f y
          | _ =>
            if P.known.natSucc == some c && idx == 0 && st.vars.contains (f, z) then
              st := st.markVar f y
      return st
    bigPolyStepCode P cert datasArr cyclicMuls f fs jps k st
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    let st1 := bigPolyStepCode P cert datasArr cyclicMuls f fs jps' b st0
    bigPolyStepCode P cert datasArr cyclicMuls f fs jps' k st1
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      if let some ps := jps[j]? then
        for (p, a) in ps.zip as do
          if isUnboundedNatShapePoly (fs.var p) && argBigPoly st f a then
            st := st.markVar f p
      return st
  | .case _ alts dflt, st0 =>
    bigPolyStepOpt P cert datasArr cyclicMuls f fs jps dflt
      (bigPolyStepAlts P cert datasArr cyclicMuls f fs jps alts st0)
  | .ret a, st0 =>
    if isUnboundedNatShapePoly fs.ret && argBigPoly st0 f a then st0.markRet f else st0
  | .tcall g as, st0 =>
    Id.run do
      let mut st := st0
      if let some gfd := P.fun? g then
        let gfs := cert.fn g
        for ((gp, _), a) in gfd.params.zip as do
          if isUnboundedNatShapePoly (gfs.var gp) && argBigPoly st f a then
            st := st.markVar g gp
      if isUnboundedNatShapePoly fs.ret && st.rets.contains g then
        st := st.markRet f
      return st
  | .trap, st0 => st0

private def bigPolyStepAlts (P : Program) (cert : ShapeCert)
    (datasArr : Array (DataDecl IxCC.Key.CtorKey))
    (cyclicMuls : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : List Alt → BigPolySt → BigPolySt
  | [], st => st
  | .mk _ b :: rest, st =>
    bigPolyStepAlts P cert datasArr cyclicMuls f fs jps rest
      (bigPolyStepCode P cert datasArr cyclicMuls f fs jps b st)

private def bigPolyStepOpt (P : Program) (cert : ShapeCert)
    (datasArr : Array (DataDecl IxCC.Key.CtorKey))
    (cyclicMuls : Std.HashSet (FunId × Var)) (f : FunId) (fs : FunShapes)
    (jps : Std.HashMap JoinId (List Var)) : Option Code → BigPolySt → BigPolySt
  | none, st => st
  | some c, st => bigPolyStepCode P cert datasArr cyclicMuls f fs jps c st

end

/-- Identify `DataDecl` IDs in `cert` that receive an arbitrary-precision `Nat` value
(large literal `≥ 2^56`, `natPow`, `natShl`, or cyclic multiplicative loop `natMul`),
so structural deduplication keeps big-`Nat` containers (e.g. `Option Nat` in
`decodeNatBlobAux` / `rawNatLit?`) disjoint from small-`Nat` containers (e.g. `Option Nat`
in `slotAdvance?`). -/
private def inferBigPolyDatas (P : Program) (cert : ShapeCert) : Std.HashSet Nat := Id.run do
  let datasArr := cert.datas.toArray
  let cyclicMuls := cyclicNatMulSitesPoly P
  let mut st : BigPolySt := {}
  for _ in [0:32] do
    st := { st with changed := false }
    for (f, fd) in P.funList do
      st := bigPolyStepCode P cert datasArr cyclicMuls f (cert.fn f) {} fd.body st
    if !st.changed then break
  return st.fields.fold (init := ({} : Std.HashSet Nat)) fun s (d, _, _) => s.insert d

private def shapeHash : Shape → UInt64
  | .any => 1
  | .irr => 2
  | .nat => 3
  | .natLt b => b.toUInt64 * 1099511628211 + 5
  | .word w => (w.bits.toUInt64 + 1) * 1099511628211 + 7
  | .enum ind => ind.toUInt64 * 1099511628211 + 11
  | .data d => d.toUInt64 * 1099511628211 + 13
  | .fn a b => ((shapeHash a * 1099511628211) ^^^ shapeHash b) + 17
  | .inter a b => ((shapeHash a * 1099511628211) ^^^ shapeHash b) + 19
  | .arr e n => ((shapeHash e * 1099511628211) ^^^ (n.getD 0).toUInt64) + 23

private def ctorsHash (ctors : List (IxCC.Key.CtorKey × List Shape)) : UInt64 :=
  ctors.foldl (init := 14695981039346656037) fun h (_, fl) =>
    fl.foldl (fun h' s => (h' * 1099511628211) ^^^ shapeHash s) (h * 1099511628211 + fl.length.toUInt64)

private def remapShape (f : Nat → Nat) : Shape → Shape
  | .data d => .data (f d)
  | .fn a b => .fn (remapShape f a) (remapShape f b)
  | .inter a b => .inter (remapShape f a) (remapShape f b)
  | .arr e n => .arr (remapShape f e) n
  | s => s

private def remapFunShapes (f : Nat → Nat) (fs : FunShapes) : FunShapes :=
  { params := fs.params.map (remapShape f)
    ret := remapShape f fs.ret
    vars := Src.NatMap.ofList (fs.vars.toList.map fun (v, s) => (v, remapShape f s))
    joins := Src.NatMap.ofList (fs.joins.toList.map fun (j, ss) => (j, ss.map (remapShape f))) }

private def dedupDatasStep (cert : ShapeCert) (bigDatas : Std.HashSet Nat) :
    ShapeCert × Std.HashSet Nat × Bool := Id.run do
  let n := cert.datas.length
  if n ≤ 1 then return (cert, bigDatas, false)
  let sentinel := n + 1000000
  let mut sigBuckets :
      Std.HashMap (IxCC.Src.CId × Nat × Bool × UInt64) (List (List (IxCC.Key.CtorKey × List Shape) × Nat)) := {}
  let mut newDatas : Array (DataDecl IxCC.Key.CtorKey) := #[]
  let mut oldToNew : Array Nat := Array.replicate n 0
  for (D, d) in cert.datas.zipIdx do
    let normCtors := D.ctors.map fun (k, fl) =>
      (k, fl.map (remapShape fun x => if x == d then sentinel else x))
    let bKey := (D.ind, D.ctors.length, bigDatas.contains d, ctorsHash normCtors)
    let bucket := sigBuckets[bKey]?.getD []
    match bucket.find? (fun p => p.1 == normCtors) with
    | some (_, idx) =>
      oldToNew := oldToNew.set! d idx
    | none =>
      let idx := newDatas.size
      sigBuckets := sigBuckets.insert bKey ((normCtors, idx) :: bucket)
      newDatas := newDatas.push D
      oldToNew := oldToNew.set! d idx
  if newDatas.size == n then return (cert, bigDatas, false)
  let mapFn (d : Nat) : Nat := oldToNew.getD d d
  let datas' := newDatas.toList.map fun D =>
    { D with ctors := D.ctors.map fun (k, fl) => (k, fl.map (remapShape mapFn)) }
  let funs' := Src.NatMap.ofList (cert.funs.toList.map fun (fid, fs) => (fid, remapFunShapes mapFn fs))
  let bigDatas' := bigDatas.fold (init := ({} : Std.HashSet Nat)) fun s d => s.insert (mapFn d)
  return ({ cert with funs := funs', datas := datas' }, bigDatas', true)

private def dedupDatas (cert : ShapeCert) (bigDatas : Std.HashSet Nat := {}) : ShapeCert := Id.run do
  let mut cur := cert
  let mut curBig := bigDatas
  for _ in [0:6] do
    let (nxt, nxtBig, ch) := dedupDatasStep cur curBig
    cur := nxt
    curBig := nxtBig
    if !ch then break
  return cur

mutual

private def collectCtorSitesCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) :
    Code → Array (FunId × Var × Nat × Nat) → Array (FunId × Var × Nat × Nat)
  | .bind y (.ctor c _) k, acc =>
    let acc1 := match ctorOrigOf ctorOrigMap c.key with
      | some (origD, ci) => if polluted.contains origD then acc.push (f, y, origD, ci) else acc
      | none => acc
    collectCtorSitesCode ctorOrigMap polluted f k acc1
  | .bind _ _ k, acc => collectCtorSitesCode ctorOrigMap polluted f k acc
  | .jp _ _ _ b k, acc =>
    collectCtorSitesCode ctorOrigMap polluted f k (collectCtorSitesCode ctorOrigMap polluted f b acc)
  | .case _ alts dflt, acc =>
    collectCtorSitesOpt ctorOrigMap polluted f dflt (collectCtorSitesAlts ctorOrigMap polluted f alts acc)
  | _, acc => acc

private def collectCtorSitesAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) :
    List Alt → Array (FunId × Var × Nat × Nat) → Array (FunId × Var × Nat × Nat)
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    collectCtorSitesAlts ctorOrigMap polluted f rest (collectCtorSitesCode ctorOrigMap polluted f b acc)

private def collectCtorSitesOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (f : FunId) :
    Option Code → Array (FunId × Var × Nat × Nat) → Array (FunId × Var × Nat × Nat)
  | none, acc => acc
  | some c, acc => collectCtorSitesCode ctorOrigMap polluted f c acc

end

/-! ## 5. Source Polymorphic-Inductive Classifier & Entry Point (Fail-Closed via `Fir.Shape.check`) -/

/-- True iff `t` is a type-valued sort or arrow into a sort (`Type u`, `α → Type v`). -/
def isTypeSortTerm : IxCC.Src.Term → Bool
  | .sort _ => true
  | .pi _ _ cod => isTypeSortTerm cod
  | _ => false

/-- True iff any of the leading `params` binders of `t` is type-valued (`Type u`, `α → Type v`),
separating genuine polymorphic containers (`List α`, `Option α`, `Prod α β`, `Except ε α`,
`KeyTrie md α`, `AddrTrie α`, `RoleTrie α`, `KeyNode α`, `Array α`, `Sigma`) from
value-indexed monomorphic inductives (`Expr md`, `Key md`, `ConstantInfo md`, `Level`,
`Declaration md`, `Fin n`, `BitVec n`). -/
def hasTypeParam : Nat → IxCC.Src.Term → Bool
  | 0, _ => false
  | k + 1, .pi _ dom cod => isTypeSortTerm dom || hasTypeParam k cod
  | _ + 1, _ => false

/-- True iff `ind` in `src` is a genuine type-polymorphic inductive. -/
def isPolyIndOfSrc (src : IxCC.Src.Program) (ind : IxCC.Src.CId) : Bool :=
  match src.decl? ind with
  | some (.induct _ _ params _ type _) => hasTypeParam params type
  | _ => false

/-- Head constant `CId` of a `Src.Term` (stripping applications). -/
def termHeadConst? : IxCC.Src.Term → Option IxCC.Src.CId
  | .const c _ => some c
  | .app f _ _ _ => termHeadConst? f
  | _ => none

private def ctorRelevantFieldDoms : Nat → IxCC.Src.Term → List IxCC.Src.Term
  | k + 1, .pi _ _ cod => ctorRelevantFieldDoms k cod
  | 0, .pi b dom cod =>
    if b.rel.alwaysIrr then ctorRelevantFieldDoms 0 cod
    else dom :: ctorRelevantFieldDoms 0 cod
  | _, _ => []

/-- Self-recursive field indices of constructor `ctorCid` from its `Src` declaration type,
returned only when relevant source field count matches post-erasure `firArity`. -/
def ctorSelfRecFieldsOfSrc (src : IxCC.Src.Program) (ctorCid : IxCC.Src.CId)
    (firArity : Nat) : List Nat :=
  match src.decl? ctorCid with
  | some (.ctor _ _ ind _ params _ type) =>
    let doms := ctorRelevantFieldDoms params type
    if doms.length == firArity then
      doms.zipIdx.filterMap fun (dom, fi) =>
        if termHeadConst? dom == some ind then some fi else none
    else []
  | _ => []

private def dataIsPoly (cfg : Config) (isPolyInd : IxCC.Src.CId → Bool)
    (D : DataDecl IxCC.Key.CtorKey) : Bool :=
  D.ctors.any fun (k, _) =>
    match k with
    | .src cid =>
      match cfg.indOf cid with
      | some ind => isPolyInd ind
      | none => false
    | _ => false

private def dataRefsAnyPolluted (polluted : Std.HashSet Nat)
    (D : DataDecl IxCC.Key.CtorKey) : Bool :=
  D.ctors.any fun (_, fl) =>
    fl.any fun s =>
      match s with
      | .data d' => polluted.contains d'
      | _ => false

/-- Diagnostic summary of `PolyShapeInfer` (untrusted). -/
def formatShapeDiag (P : Program) (cert : ShapeCert) (cert0Datas pollutedCnt maxClass polyGroups : Nat)
    (outcome : String) (whyFail? : Option String) : String := Id.run do
  let mut totalParams := 0
  let mut anyParams := 0
  let mut anyFuns : Array String := #[]
  for (f, fd) in P.funList do
    let fs := cert.fn f
    let mut fAny := 0
    for s in fs.params do
      totalParams := totalParams + 1
      if s == .any then
        anyParams := anyParams + 1
        fAny := fAny + 1
    if fAny > 0 && anyFuns.size < 8 then
      anyFuns := anyFuns.push s!"f{f}({fAny}/{fd.params.length})"
  let whyStr := match whyFail? with
    | some w => s!", whyFail={w}"
    | none => ""
  return s!"outcome={outcome}, cert0Datas={cert0Datas}, polluted={pollutedCnt}, maxClass={maxClass}, \
    polyGroups={polyGroups}, finalDatas={cert.datas.length}, anyParams={anyParams}/{totalParams}, \
    sampleAny=[{String.intercalate "," anyFuns.toList}]{whyStr}"

private structure Constructed where
  src : Std.HashSet IxCC.Src.CId := {}
  closures : List IxCC.Key.CtorKey := []

mutual

private def collectConstructedSrcCode : Code → Constructed → Constructed
  | .bind _ (.ctor c _) k, acc =>
    let acc1 := match c.key with
      | .src cid => { acc with src := acc.src.insert cid }
      | .clo .. =>
        if acc.closures.contains c.key then acc
        else { acc with closures := c.key :: acc.closures }
      | .arr => acc
    collectConstructedSrcCode k acc1
  | .bind _ _ k, acc => collectConstructedSrcCode k acc
  | .jp _ _ _ b k, acc => collectConstructedSrcCode k (collectConstructedSrcCode b acc)
  | .case _ alts d, acc => collectConstructedSrcOpt d (collectConstructedSrcAlts alts acc)
  | _, acc => acc

private def collectConstructedSrcAlts :
    List Alt → Constructed → Constructed
  | [], acc => acc
  | .mk _ b :: rest, acc => collectConstructedSrcAlts rest (collectConstructedSrcCode b acc)

private def collectConstructedSrcOpt :
    Option Code → Constructed → Constructed
  | none, acc => acc
  | some c, acc => collectConstructedSrcCode c acc

end

private def closureTable (gs : List Group) : List (IxCC.Key.CtorKey × Nat) :=
  gs.zipIdx.filterMap fun (g, d) =>
    match g.ctors with
    | [(k, _)] => if IxCC.Fir.Shape.isClo k then some (k, d) else none
    | _ => none

/-- Only constructor keys actually bound by this program need a capture
layout. The data tag is fresh with respect to source and enum entries. -/
private def captureGroups (P : Program) (keys : List IxCC.Key.CtorKey) (t : Tables) : List Group :=
  let start := 1 + t.datas.foldl (fun n g => max n g.ind) (t.enums.foldl (fun n e => max n e.1) 0)
  keys.zipIdx.filterMap fun (key, i) =>
    (P.ctorInfo? key).map fun c => { ind := start + i, ctors := [(key, c.arity)] }


mutual

private def collectEnumSitesCode (enumCtorMap : Std.HashMap IxCC.Src.CId IxCC.Src.CId)
    (f : FunId) :
    Code → Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId) →
      Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId)
  | .bind y (.ctor c []) k, acc =>
    let acc1 := match c.key with
      | .src cid =>
        match enumCtorMap[cid]? with
        | some ind => acc.push (f, y, ind, cid)
        | none => acc
      | _ => acc
    collectEnumSitesCode enumCtorMap f k acc1
  | .bind _ _ k, acc => collectEnumSitesCode enumCtorMap f k acc
  | .jp _ _ _ b k, acc =>
    collectEnumSitesCode enumCtorMap f k (collectEnumSitesCode enumCtorMap f b acc)
  | .case _ alts dflt, acc =>
    collectEnumSitesOpt enumCtorMap f dflt (collectEnumSitesAlts enumCtorMap f alts acc)
  | _, acc => acc

private def collectEnumSitesAlts (enumCtorMap : Std.HashMap IxCC.Src.CId IxCC.Src.CId)
    (f : FunId) :
    List Alt → Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId) →
      Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId)
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    collectEnumSitesAlts enumCtorMap f rest (collectEnumSitesCode enumCtorMap f b acc)

private def collectEnumSitesOpt (enumCtorMap : Std.HashMap IxCC.Src.CId IxCC.Src.CId)
    (f : FunId) :
    Option Code → Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId) →
      Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId)
  | none, acc => acc
  | some c, acc => collectEnumSitesCode enumCtorMap f c acc

end

private def proposeLayout (choices : Std.HashMap Nat (Option Shape)) (rep : Nat) (sh : Shape) :
    Std.HashMap Nat (Option Shape) :=
  match choices[rep]? with
  | none => choices.insert rep (some sh)
  | some (some prev) => if prev == sh then choices else choices.insert rep none
  | some none => choices

/-- A projected field of an unconstructed constructor gets no forward
input. Other arguments of a shared consumer can constrain it to a single
enum or monomorphic data layout. Ambiguous classes stay unknown. -/
private def missingFields (fst : FlowState) (constructed : Constructed)
    (groups : List Group) (polluted : Std.HashSet Nat)
    (sites : Array (FunId × Var × IxCC.Src.CId × Nat))
    (fresh : Std.HashMap (Nat × IxCC.Src.CId) IxCC.Src.CId) :
    List (Nat × Nat × Nat × Shape) := Id.run do
  let mut choices : Std.HashMap Nat (Option Shape) := {}
  for (f, y, ind, rep) in sites do
    if fst.slots.contains (.var f y) then
      choices := proposeLayout choices rep (.enum (fresh[(rep, ind)]?.getD ind))
  let mut uf := fst.uf
  let mut mono := 0
  for orig in [:groups.length] do
    if !polluted.contains orig then
      if let some slot := fst.slots[SlotKey.monoData orig]? then
        let (rep, uf') := uf.find slot
        uf := uf'
        choices := proposeLayout choices rep (.data mono)
      mono := mono + 1
  let mut next := 0
  let mut hints := []
  for (g, orig) in groups.zipIdx do
    if !polluted.contains orig then
      for ((key, n), ci) in g.ctors.zipIdx do
        if let .src cid := key then
          if !constructed.src.contains cid then
            for i in [:n] do
              if let some slot := fst.slots[SlotKey.monoField orig ci i]? then
                let (rep, uf') := uf.find slot
                uf := uf'
                if let some (some e) := choices[rep]? then
                  hints := (next, ci, i, e) :: hints
      next := next + 1
  return hints

private def seedFieldHints (st : PolySt) (hints : List (Nat × Nat × Nat × Shape)) : PolySt :=
  { st with fields := hints.foldl (fun fs (d, ci, i, sh) =>
      fs.modify d fun cs => cs.modify ci fun fl => fl.modify i fun old => old.or (some sh)) st.fields }

/-- Infer a polyvariant `ShapeCert` on `P` alongside an untrusted diagnostic string. -/
def inferPolyWithDiag (P : Program) (cfg : Config := {})
    (isPolyInd : IxCC.Src.CId → Bool := fun _ => true)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat := fun _ _ => []) : ShapeCert × String := Id.run do
  let funs := funInfos P
  let mut constructedSrc : Constructed := {}
  for fi in funs do
    constructedSrc := collectConstructedSrcCode fi.fd.body constructedSrc
  let t0Raw := tables P cfg
  let t0 : Tables := {
    t0Raw with
    datas := t0Raw.datas ++ captureGroups P constructedSrc.closures t0Raw
    enums := t0Raw.enums.map fun (ind, ks) =>
      let isBool := ks.any fun k => P.known.boolTrue == some k || P.known.boolFalse == some k
      if isBool then
        -- Canonicalize 2-constructor `Bool` enum order to `[boolFalse, boolTrue]` so
        -- `TypedLower.enumDecls` always emits `[falseCtor, trueCtor]`, matching the
        -- `findBoolEnumDesc` invariant assumed by `BytesPrimLink`, `CodecPrimLink`,
        -- `KernelPrimLink`, and `ContainerPrimLink`.
        match P.known.boolFalse, P.known.boolTrue with
        | some kf, some kt =>
          if ks.length == 2 && ks.contains kf && ks.contains kt then (ind, [kf, kt]) else (ind, ks)
        | _, _ => (ind, ks)
      else
        let live := ks.filter fun k =>
          match k with
          | .src cid => constructedSrc.src.contains cid
          | _ => true
        if live.isEmpty then (ind, ks) else (ind, live)
  }
  let cx0 : PolyCxBase :=
    { P
      datasArr := t0.datas.toArray
      closureIds := closureTable t0.datas
      srcKindMap := buildSrcKindMap t0 t0.datas.length
      boolEnum := boolEnum? P t0
      siteData := {} }
  let cert0 := polyCertOfFast t0 funs (polyLoopFast cx0 cfg funs cfg.rounds 0 (polyInitialFast P cfg t0 funs))
  -- Identify polluted `DataDecl`s (strictly restricted to type-polymorphic inductives,
  -- closed transitively over nested polymorphic containers like `KeyNode`/`AddrTrie`/`KeyTrie`)
  -- and self-recursive fields (from both `cert0` and `src`).
  let mut polluted : Std.HashSet Nat := {}
  let mut selfRecFields : Std.HashSet (Nat × Nat × Nat) := {}
  for (D, d) in cert0.datas.zipIdx do
    if dataIsPoly cfg isPolyInd D && dataHasAnyField D then
      polluted := polluted.insert d
    for ((k, fl), ci) in D.ctors.zipIdx do
      for (sh, fi) in fl.zipIdx do
        if sh == .data d then
          selfRecFields := selfRecFields.insert (d, ci, fi)
      if let .src cid := k then
        for fi in srcSelfRecFields cid fl.length do
          selfRecFields := selfRecFields.insert (d, ci, fi)
  for _ in [0:12] do
    let mut added := false
    for (D, d) in cert0.datas.zipIdx do
      if !polluted.contains d && dataIsPoly cfg isPolyInd D && dataRefsAnyPolluted polluted D then
        polluted := polluted.insert d
        added := true
    if !added then break
  -- Multi-ctor non-`Bool` enums eligible for flow-class subset splitting (separates
  -- content-addressed single-ctor flows like `Mode.anon` from `Ordering` / `WDefSafety`).
  let mut enumCtorMap : Std.HashMap IxCC.Src.CId IxCC.Src.CId := {}
  let mut enumCtorLen : Std.HashMap IxCC.Src.CId Nat := {}
  let mut maxEnumInd : IxCC.Src.CId := 0
  for (ind, ks) in t0.enums do
    if ind > maxEnumInd then maxEnumInd := ind
    let isBool := ks.any fun k => P.known.boolTrue == some k || P.known.boolFalse == some k
    if !isBool && decide (ks.length ≥ 2) then
      enumCtorLen := enumCtorLen.insert ind ks.length
      for k in ks do
        if let .src cid := k then
          enumCtorMap := enumCtorMap.insert cid ind
  if polluted.isEmpty && enumCtorMap.isEmpty && !cert0.datas.any dataHasAnyField then
    return (cert0, formatShapeDiag P cert0 cert0.datas.length 0 0 cert0.datas.length "clean0" none)
  -- O(1) map from source constructor ID to `(origD, ci)` in `t0.datas`.
  let mut ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat) := {}
  for (g, d) in t0.datas.zipIdx do
    for ((k, _), ci) in g.ctors.zipIdx do
      if let .src cid := k then
        ctorOrigMap := ctorOrigMap.insert cid (d, ci)
  -- Steensgaard flow-class partitioning (handles arbitrarily nested polluted containers).
  let mut fst : FlowState := {}
  for fi in funs do
    fst := addFlowEdges ctorOrigMap polluted fi.f fi.fd fst
  for _ in [0:16] do
    let mut changed := false
    for fi in funs do
      let (ch, fst') := addFieldEdges ctorOrigMap polluted selfRecFields fi.f fi.fd fst
      changed := changed || ch
      fst := fst'
    if !changed then break
  -- Collect all polluted constructor sites and their `(repY, origD)` equivalence classes.
  let mut ctorSites : Array (FunId × Var × Nat × Nat) := #[]
  for fi in funs do
    ctorSites := collectCtorSitesCode ctorOrigMap polluted fi.f fi.fd.body ctorSites
  let mut uf := fst.uf
  let mut siteReps : Array (FunId × Var × Nat × Nat × Nat) := Array.emptyWithCapacity ctorSites.size
  let mut repOrder : Array (Nat × Nat) := #[]
  let mut seenReps : Std.HashSet (Nat × Nat) := {}
  let mut classCount : Std.HashMap Nat Nat := {}
  for (f, y, origD, ci) in ctorSites do
    let mut repY := 0
    if let some idY := fst.slots[SlotKey.var f y]? then
      let (r, uf') := uf.find idY
      uf := uf'
      repY := r
    siteReps := siteReps.push (f, y, origD, ci, repY)
    if !seenReps.contains (repY, origD) then
      seenReps := seenReps.insert (repY, origD)
      repOrder := repOrder.push (repY, origD)
      classCount := classCount.insert origD (classCount[origD]?.getD 0 + 1)
  let maxClass := classCount.fold (init := 0) fun acc _ cnt => max acc cnt
  -- Split multi-ctor non-`Bool` enum flow classes whose constructed ctor set is a strict subset.
  let mut enumSites : Array (FunId × Var × IxCC.Src.CId × IxCC.Src.CId) := #[]
  if !enumCtorMap.isEmpty then
    for fi in funs do
      enumSites := collectEnumSitesCode enumCtorMap fi.f fi.fd.body enumSites
  let mut enumSiteReps : Array (FunId × Var × IxCC.Src.CId × Nat) :=
    Array.emptyWithCapacity enumSites.size
  let mut enumClassCids : Std.HashMap (Nat × IxCC.Src.CId) (List IxCC.Src.CId) := {}
  for (f, y, ind, cid) in enumSites do
    let mut repY := 0
    if let some idY := fst.slots[SlotKey.var f y]? then
      let (r, uf') := uf.find idY
      uf := uf'
      repY := r
    enumSiteReps := enumSiteReps.push (f, y, ind, repY)
    let cur := enumClassCids[(repY, ind)]?.getD []
    if !cur.contains cid then
      enumClassCids := enumClassCids.insert (repY, ind) (cid :: cur)
  let mut extraEnums : Array (IxCC.Src.CId × List IxCC.Key.CtorKey) := #[]
  let mut subsetToFresh : Std.HashMap (IxCC.Src.CId × List IxCC.Src.CId) IxCC.Src.CId := {}
  let mut repToFreshEnum : Std.HashMap (Nat × IxCC.Src.CId) IxCC.Src.CId := {}
  let mut nextEnumInd : IxCC.Src.CId := maxEnumInd + 1
  for ((repY, ind), cids) in enumClassCids.toList do
    let fullLen := enumCtorLen[ind]?.getD 0
    if !cids.isEmpty && decide (cids.length < fullLen) then
      let sortedCids := (cids.toArray.qsort (· < ·)).toList
      let mut freshInd : IxCC.Src.CId := 0
      match subsetToFresh[(ind, sortedCids)]? with
      | some existing => freshInd := existing
      | none =>
        freshInd := nextEnumInd
        nextEnumInd := nextEnumInd + 1
        subsetToFresh := subsetToFresh.insert (ind, sortedCids) freshInd
        extraEnums := extraEnums.push (freshInd, sortedCids.map IxCC.Key.CtorKey.src)
      repToFreshEnum := repToFreshEnum.insert (repY, ind) freshInd
  let mut siteEnum : Std.HashMap (FunId × Var) IxCC.Src.CId := {}
  for (f, y, ind, repY) in enumSiteReps do
    if let some freshInd := repToFreshEnum[(repY, ind)]? then
      siteEnum := siteEnum.insert (f, y) freshInd
  -- Assign one `DataDecl` per non-polluted entry first, then split polluted classes smallest-first.
  let mut newGroups : Array Group := #[]
  for (g, d) in t0.datas.zipIdx do
    if !polluted.contains d then
      newGroups := newGroups.push g
  let nonPollutedCount := newGroups.size
  let sortedReps := repOrder.qsort fun a b =>
    let ca := classCount[a.2]?.getD 0
    let cb := classCount[b.2]?.getD 0
    if ca != cb then ca < cb
    else if a.2 != b.2 then a.2 < b.2
    else a.1 < b.1
  let mut repToNewD : Std.HashMap (Nat × Nat) Nat := {}
  let mut mergedOrig : Std.HashMap Nat Nat := {}
  for (r, origD) in sortedReps do
    if let some g := t0.datas[origD]? then
      let cnt := classCount[origD]?.getD 0
      if cnt > 4096 || newGroups.size ≥ 8192 then
        let mut newD := 0
        match mergedOrig[origD]? with
        | some d0 => newD := d0
        | none =>
          newD := newGroups.size
          newGroups := newGroups.push g
          mergedOrig := mergedOrig.insert origD newD
        repToNewD := repToNewD.insert (r, origD) newD
      else
        let newD := newGroups.size
        newGroups := newGroups.push g
        repToNewD := repToNewD.insert (r, origD) newD
  let hints := missingFields fst constructedSrc t0.datas polluted enumSiteReps repToFreshEnum
  if decide (newGroups.size ≤ t0.datas.length) && extraEnums.isEmpty && hints.isEmpty then
    return (cert0, formatShapeDiag P cert0 cert0.datas.length polluted.size maxClass newGroups.size "nosplit" none)
  let tPoly : Tables := { enums := t0.enums ++ extraEnums.toList, datas := newGroups.toList }
  let mut siteData : Std.HashMap (FunId × Var) (Nat × Nat) := {}
  for (f, y, origD, ci, repY) in siteReps do
    if let some newD := repToNewD[(repY, origD)]? then
      siteData := siteData.insert (f, y) (newD, ci)
  let cxPoly : PolyCxBase :=
    { P
      datasArr := newGroups
      closureIds := closureTable newGroups.toList
      srcKindMap := buildSrcKindMap { tPoly with enums := t0.enums } nonPollutedCount
      boolEnum := boolEnum? P tPoly
      siteData
      siteEnum }
  let init := seedFieldHints (polyInitialFast P cfg tPoly funs) hints
  let stFin := polyLoopFast cxPoly cfg funs cfg.rounds 0 init
  let certPoly := polyCertOfFast tPoly funs stFin
  let bigPolyDatas := inferBigPolyDatas P certPoly
  let certDedup := dedupDatas certPoly bigPolyDatas
  if IxCC.Fir.Shape.check P certDedup then
    return (certDedup, formatShapeDiag P certDedup cert0.datas.length polluted.size maxClass newGroups.size "dedup" none)
  else if certPoly.datas.length ≤ 2048 && IxCC.Fir.Shape.check P certPoly then
    return (certPoly, formatShapeDiag P certPoly cert0.datas.length polluted.size maxClass newGroups.size "poly" none)
  else
    let why? := P.funList.findSome? fun (f, fd) => IxCC.Fir.ShapeInfer.whyFun P certDedup f fd
    return (cert0, formatShapeDiag P cert0 cert0.datas.length polluted.size maxClass newGroups.size "fallback-mono0" why?)

/-- Infer a polyvariant `ShapeCert` on `P`:
1. Runs baseline monovariant `Fir.ShapeInfer.infer`.
2. If any `DataDecl` has `.any` fields (e.g. polymorphic `Option`, `Prod`, `List`,
   `Except`), partitions its value-flow graph with Union-Find into disjoint
   instantiation classes, assigns fresh `DataDecl` IDs per class, and re-runs
   the forward dataflow fixpoint.
3. Deduplicates structurally identical `DataDecl`s and validates with
   `Fir.Shape.check P`. Falls back cleanly to baseline monovariant `cert0` if
   validation ever refuses. -/
def inferPoly (P : Program) (cfg : Config := {})
    (isPolyInd : IxCC.Src.CId → Bool := fun _ => true)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat := fun _ _ => []) : ShapeCert :=
  (inferPolyWithDiag P cfg isPolyInd srcSelfRecFields).1

/-- Infer and fail-closed verify a polyvariant `ShapeCert` on `P`, returning diagnostic stats,
falling back to monovariant `Fir.ShapeInfer.run` if needed. -/
def runPolyWithDiag (P : Program) (cfg : Config := {})
    (isPolyInd : IxCC.Src.CId → Bool := fun _ => true)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat := fun _ _ => []) : ShapeCert × Bool × String :=
  let (cert, diag) := inferPolyWithDiag P cfg isPolyInd srcSelfRecFields
  if IxCC.Fir.Shape.check P cert then (cert, true, diag)
  else
    let (cert1, ok1) := IxCC.Fir.ShapeInfer.run P cfg
    (cert1, ok1, s!"{diag} (postCheckFail->mono={ok1})")

/-- Infer and fail-closed verify a polyvariant `ShapeCert` on `P`, falling back to
monovariant `Fir.ShapeInfer.run` if needed. -/
def runPoly (P : Program) (cfg : Config := {})
    (isPolyInd : IxCC.Src.CId → Bool := fun _ => true)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat := fun _ _ => []) : ShapeCert × Bool :=
  let (cert, ok, _) := runPolyWithDiag P cfg isPolyInd srcSelfRecFields
  (cert, ok)

private def testClosureField : Bool :=
  let c : CtorInfo := { key := .clo (.const 401 []) 1, tag := 0, nobj := 1, fieldKinds := [.shared] }
  let fn : IxCC.Fir.Fun := { (default : IxCC.Fir.Fun) with
    params := [], vars := 2
    body := .bind 0 (.ctor c [.lit (.nat 6)]) (.bind 1 (.proj 0 c.key 0) (.ret (.var 1))) }
  let P : Program := { (default : Program) with
    size := 1, exports := [0], funs := .leaf |>.insert 0 fn
    ctors := [⟨c.key, c.tag, c.arity⟩] }
  let (cert, ok) := runPoly P
  ok && IxCC.Fir.Shape.check P cert && (cert.fn 0).ret == .natLt 7

#guard testClosureField

private def testUnseenField (numeric conflict : Bool) : Bool :=
  let args : List Arg := if numeric then [.lit (.nat 13)] else []
  let kinds : List IxCC.Own.Kind := if numeric then [.shared] else []
  let a : CtorInfo := { key := .src 10, tag := 0, nobj := args.length, fieldKinds := kinds }
  let b : CtorInfo := { key := .src 11, tag := 1, nobj := args.length, fieldKinds := kinds }
  let c : CtorInfo := { key := .src 12, tag := 0, nobj := args.length, fieldKinds := kinds }
  let d : CtorInfo := { key := .src 13, tag := 1, nobj := args.length, fieldKinds := kinds }
  let extra : Code → Code := fun k =>
    if conflict then
      .bind 5 (.ctor c args) <| .bind 6 (.call 1 [.var 5]) <|
        .bind 7 (.ctor d args) <| .bind 8 (.call 1 [.var 7]) k
    else k
  let live : CtorInfo := { key := .src 20, tag := 0, nobj := 0, fieldKinds := [] }
  let dead : CtorInfo := { key := .src 21, tag := 1, nobj := 1, fieldKinds := [.shared] }
  let f0 : IxCC.Fir.Fun := { (default : IxCC.Fir.Fun) with
    params := [], vars := 9
    body := extra <| .bind 0 (.ctor a args) <| .bind 1 (.call 1 [.var 0]) <| .bind 2 (.ctor live []) <|
      .case 2 [.mk live.key (.bind 3 (.ctor b args) (.tcall 1 [.var 3])),
               .mk dead.key (.bind 4 (.proj 2 dead.key 0) (.tcall 1 [.var 4]))] none }
  let f1 : IxCC.Fir.Fun := { (default : IxCC.Fir.Fun) with
    params := [(0, .obj)], vars := 1, body := .ret (.var 0) }
  let P : Program := { (default : Program) with
    size := 2, exports := [0], funs := (.leaf : Src.NatMap _).insert 0 f0 |>.insert 1 f1
    ctors := [a, b, c, d, live, dead].map fun c => ⟨c.key, c.tag, c.arity⟩ }
  let cfg : Config := { indOf := fun c => if c < 12 then some 1 else if c < 20 then some 2 else some 3 }
  let (cert, ok) := runPoly P cfg (fun _ => false)
  let expected := if conflict then Shape.any else (cert.fn 0).var 0
  ok && IxCC.Fir.Shape.check P cert && (cert.fn 1).params == [expected] &&
    (cert.fn 0).var 4 == expected && (conflict || expected != .any)

#guard testUnseenField false false
#guard testUnseenField false true
#guard testUnseenField true false
#guard testUnseenField true true

end IxCC.AiurBackend.PolyShapeInfer
