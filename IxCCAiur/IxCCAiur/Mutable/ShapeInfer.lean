import IxCC.Fir.Shape
import IxCC.Fir.ShapeInfer
import IxCC.Fir.Proof.Shape
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Zero-TCB Polyvariant `ShapeInfer` for `IxCCAiur.Mutable` (`IxCCAiur.Mutable.ShapeInfer`)

Produces a certified `IxCC.Fir.Shape.ShapeCert` tailored specifically for the
`IxCCAiur.Mutable` Perceus/FBIP backend:

1. **Pure-FIR inductive reconstruction (`inferIndOfFromFir`):** `compileFirToMutable`
   receives only `F : IxCC.Fir.Program` (never `Src.Program`). We reconstruct
   constructor-to-inductive grouping directly from `F.ctors`, `F.known` (`Bool`,
   `List`, excluding `Nat`), `.case` arm co-occurrence, and tag-disjoint direct
   constructor merges at `.ret`/`.jmp`/`.case` sites — with optional `Src.Program`
   `Config` / `isPolyInd` / `srcSelfRecFields` overrides when available.
2. **First-class polyvariant `List` + `Array` element shapes (no x86-64 `flowsOkArr`
   demotion):**
   - Unlike `IxCC.AiurBackend.PolyShapeInfer`, `List` (`nil`/`cons`) is kept as a
     first-class polyvariant `DataDecl` (not discarded via `listBase`), so `List HExpr`,
     `List Level`, `List Key`, `List Expr`, `List Declaration`, `List Nat`, etc. each
     get dedicated `DataDecl`s with exact element shapes.
   - All 12 `Src.ArrOp` primitives (`empty`, `replicate`, `size`, `get`, `set`, `push`,
     `pop`, `append`, `extract`, `copySlice`, `ofList`, `toList`, plus `toLimbs`/
     `ofLimbs`) are tracked with full element shapes (`arr e len`), Steensgaard
     array-element congruence closure (`ChildKey.arrElem`), and backward propagation
     for polymorphic `Array.empty` / element-bound raising — WITHOUT x86-64
     `flowsOkArr` packed-array demotion, because `IxCC.Fir.Shape.check` alone is sound
     for any `arr e len` in `IxCCAiur.Mutable`.
   - Unlike `PolyShapeInfer`, `.prim` operands are never forcibly widened from `.data`/
     `.enum`/`.irr` to `.any`.
3. **Polymorphic parameter quarantine & lexical `JoinId` scoping:**
   - Polymorphic helper parameters called with incompatible element/container shapes
     (e.g. `List.length`, `List.reverse`, `Option.isSome`) are quarantined from
     Steensgaard argument-to-parameter merging so they do not cross-contaminate
     unrelated callers.
   - Join-point lookup is lexically scoped (and duplicate sibling `JoinId`s, if any,
     are synchronized), so inference stays sound even on un-renamed FIR.
4. **Zero TCB:** Every returned certificate is independently verified fail-closed by
   the already-certified `IxCC.Fir.Shape.check`. All soundness theorems depend only on
   `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCAiur.Mutable.ShapeInfer

open IxCC.Shape (Shape DataDecl)
open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Program CtorInfo)
open IxCC.Fir.Shape (ShapeCert FunShapes natBoundOfPrim)
open IxCC.Fir.ShapeInfer (Config Group Tables
  emptyElem join joinOpt joinList keyIndex
  boolEnum? argShape? argShapes?)

/-! ## 1. Default Configuration & Pure-FIR Inductive Grouping (`inferIndOfFromFir`) -/

/-- Default shape-inference configuration for `IxCCAiur.Mutable`: assumes export
parameters are naturals below `2 ^ 63` (matching `IxCCAiur.Mutable.fieldEntryLimit`),
with branch-bound narrowing enabled. -/
def defaultMutShapeConfig : Config :=
  { indOf := fun _ => none
    rootParam := .natLt (2 ^ 63)
    rounds := 384
    widenAfter := 6
    narrow := true
    maxDynDatas := 2048
    natPackTags := false }

private structure TagUF where
  parent : Array Nat := #[]
  tags : Array (List Nat) := #[]

private def TagUF.init (tagList : Array Nat) : TagUF :=
  { parent := Array.ofFn (n := tagList.size) fun i => i.1
    tags := tagList.map fun t => [t] }

private def TagUF.find (uf : TagUF) (x : Nat) : Nat × TagUF := Id.run do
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

private def mergeTags (a b : List Nat) : List Nat :=
  b.foldl (init := a) fun acc t => if acc.contains t then acc else t :: acc

private def TagUF.unionCore (checkDisjoint : Bool) (uf0 : TagUF) (a b : Nat) : TagUF :=
  let (ra, uf1) := uf0.find a
  let (rb, uf2) := uf1.find b
  if ra == rb then uf2
  else
    let (lo, hi) := if ra < rb then (ra, rb) else (rb, ra)
    if hi < uf2.parent.size then
      let ta := uf2.tags.getD lo []
      let tb := uf2.tags.getD hi []
      if checkDisjoint && ta.any (tb.contains ·) then uf2
      else
        { parent := uf2.parent.set! hi lo
          tags := (uf2.tags.set! lo (mergeTags ta tb)).set! hi [] }
    else uf2

private def addUniqueNat (xs : List Nat) (x : Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

private def mergeUniqueNat (a b : List Nat) : List Nat :=
  b.foldl addUniqueNat a

private structure DirectCtorAcc where
  varCtors : Std.HashMap Var (List Nat) := {}
  jpCtors : Std.HashMap (JoinId × Nat) (List Nat) := {}
  retCtors : List Nat := []
  caseForced : List (List Nat) := []
  caseSoft : List (List Nat) := []

private def DirectCtorAcc.addVar (a : DirectCtorAcc) (x : Var) (cs : List Nat) : DirectCtorAcc :=
  if cs.isEmpty then a
  else
    let cur := a.varCtors[x]?.getD []
    { a with varCtors := a.varCtors.insert x (mergeUniqueNat cur cs) }

private def DirectCtorAcc.addJp (a : DirectCtorAcc) (j idx : Nat) (cs : List Nat) : DirectCtorAcc :=
  if cs.isEmpty then a
  else
    let cur := a.jpCtors[(j, idx)]?.getD []
    { a with jpCtors := a.jpCtors.insert (j, idx) (mergeUniqueNat cur cs) }

private def DirectCtorAcc.addRet (a : DirectCtorAcc) (cs : List Nat) : DirectCtorAcc :=
  if cs.isEmpty then a
  else { a with retCtors := mergeUniqueNat a.retCtors cs }

private def ctorIdxOfKey (cidToIdx : Std.HashMap IxCC.Src.CId Nat) : IxCC.Key.CtorKey → Option Nat
  | .src cid => cidToIdx[cid]?
  | _ => none

private def isDispatchKey : IxCC.Key.GKey → Bool
  | .dispatch _ => true
  | _ => false

mutual

private def scanDirectCtorsCode (cidToIdx : Std.HashMap IxCC.Src.CId Nat)
    (funRetCtors : Std.HashMap FunId (List Nat)) (allowSoft : Bool)
    (jps : IxCC.Src.NatMap (List Var)) : Code → DirectCtorAcc → DirectCtorAcc
  | .bind x r k, acc0 =>
    let acc1 :=
      match r with
      | .ctor c _ =>
        match ctorIdxOfKey cidToIdx c.key with
        | some idx => acc0.addVar x [idx]
        | none => acc0
      | .arg (.var z) =>
        acc0.addVar x (acc0.varCtors[z]?.getD [])
      | .call g _ =>
        if allowSoft then acc0.addVar x (funRetCtors[g]?.getD []) else acc0
      | _ => acc0
    scanDirectCtorsCode cidToIdx funRetCtors allowSoft jps k acc1
  | .jp j ps isRec b k, acc0 =>
    let jpsK := jps.insert j ps
    let jpsB := if isRec then jpsK else jps
    let acc1 := scanDirectCtorsCode cidToIdx funRetCtors allowSoft jpsK k acc0
    let acc2 := ps.zipIdx.foldl (init := acc1) fun a (p, idx) =>
      a.addVar p (a.jpCtors[(j, idx)]?.getD [])
    scanDirectCtorsCode cidToIdx funRetCtors allowSoft jpsB b acc2
  | .jmp j as, acc0 =>
    if !allowSoft then acc0
    else
      as.zipIdx.foldl (init := acc0) fun a (arg, idx) =>
        match arg with
        | .var z => a.addJp j idx (a.varCtors[z]?.getD [])
        | _ => a
  | .case x alts d, acc0 =>
    let altIdxs := alts.filterMap fun a => ctorIdxOfKey cidToIdx a.key
    let acc1 :=
      if altIdxs.length ≥ 2 then
        { acc0 with caseForced := altIdxs :: acc0.caseForced }
      else acc0
    let acc2 :=
      if allowSoft && !altIdxs.isEmpty then
        let scrutCs := acc1.varCtors[x]?.getD []
        if !scrutCs.isEmpty then
          { acc1 with caseSoft := (mergeUniqueNat altIdxs scrutCs) :: acc1.caseSoft }
        else acc1
      else acc1
    scanDirectCtorsOpt cidToIdx funRetCtors allowSoft jps d
      (scanDirectCtorsAlts cidToIdx funRetCtors allowSoft jps alts acc2)
  | .ret (.var z), acc0 =>
    if allowSoft then acc0.addRet (acc0.varCtors[z]?.getD []) else acc0
  | .tcall g _, acc0 =>
    if allowSoft then acc0.addRet (funRetCtors[g]?.getD []) else acc0
  | _, acc0 => acc0

private def scanDirectCtorsAlts (cidToIdx : Std.HashMap IxCC.Src.CId Nat)
    (funRetCtors : Std.HashMap FunId (List Nat)) (allowSoft : Bool)
    (jps : IxCC.Src.NatMap (List Var)) : List Alt → DirectCtorAcc → DirectCtorAcc
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    scanDirectCtorsAlts cidToIdx funRetCtors allowSoft jps rest
      (scanDirectCtorsCode cidToIdx funRetCtors allowSoft jps b acc)

private def scanDirectCtorsOpt (cidToIdx : Std.HashMap IxCC.Src.CId Nat)
    (funRetCtors : Std.HashMap FunId (List Nat)) (allowSoft : Bool)
    (jps : IxCC.Src.NatMap (List Var)) : Option Code → DirectCtorAcc → DirectCtorAcc
  | none, acc => acc
  | some c, acc => scanDirectCtorsCode cidToIdx funRetCtors allowSoft jps c acc

end

private def unionGroupList (checkDisjoint : Bool) (uf0 : TagUF) (xs : List Nat) : TagUF :=
  match xs with
  | [] => uf0
  | h :: rest => rest.foldl (fun uf x => uf.unionCore checkDisjoint h x) uf0

/-- Reconstruct a constructor-to-inductive map `Src.CId → Option Src.CId` purely from
`F : IxCC.Fir.Program` (requiring no `Src.Program`):
- Excludes `F.known.natZero` / `F.known.natSucc` (handled as `Nat`).
- Unconditionally groups `F.known.boolFalse`/`boolTrue`, `F.known.listNil`/`listCons`,
  and constructors co-occurring in any multi-arm `.case`.
- Merges constructors that meet directly at the same `.ret`, `.jmp` parameter, or
  `.case` scrutinee in non-`dispatch` functions whenever their tag sets are disjoint.
- Assigns every remaining `.src` constructor in `F.ctors` to its own singleton group
  (covering single-constructor structs like `Prod.mk` and record types). -/
def inferIndOfFromFir (F : Program) : IxCC.Src.CId → Option IxCC.Src.CId :=
  let map := buildMap F
  fun cid => map[cid]?
where
  buildMap (F : Program) : Std.HashMap IxCC.Src.CId IxCC.Src.CId := Id.run do
    let isNatKey (k : IxCC.Key.CtorKey) : Bool :=
      F.known.natZero == some k || F.known.natSucc == some k
    let mut cids : Array IxCC.Src.CId := #[]
    let mut tags : Array Nat := #[]
    let mut cidToIdx : Std.HashMap IxCC.Src.CId Nat := {}
    for r in F.ctors do
      if !isNatKey r.key then
        if let .src cid := r.key then
          if !cidToIdx.contains cid then
            let idx := cids.size
            cids := cids.push cid
            tags := tags.push r.tag
            cidToIdx := cidToIdx.insert cid idx
    if cids.isEmpty then return {}
    let mut uf := TagUF.init tags
    -- 1. Pinned `Bool` and `List` constructor pairs are always grouped unconditionally.
    if let (some kf, some kt) := (F.known.boolFalse, F.known.boolTrue) then
      if let (some i1, some i2) := (ctorIdxOfKey cidToIdx kf, ctorIdxOfKey cidToIdx kt) then
        uf := uf.unionCore false i1 i2
    if let (some kn, some kc) := (F.known.listNil, F.known.listCons) then
      if let (some i1, some i2) := (ctorIdxOfKey cidToIdx kn, ctorIdxOfKey cidToIdx kc) then
        uf := uf.unionCore false i1 i2
    -- 2. Pass 1: collect direct return constructor sets & forced multi-arm `case` groups.
    let mut funRetCtors : Std.HashMap FunId (List Nat) := {}
    let mut softMerges : Array (List Nat) := #[]
    for (fid, fd) in F.funList do
      let allowSoft := !isDispatchKey fd.key
      let acc := scanDirectCtorsCode cidToIdx {} allowSoft .leaf fd.body {}
      for grp in acc.caseForced do
        uf := unionGroupList false uf grp
      if allowSoft then
        if !acc.retCtors.isEmpty then
          funRetCtors := funRetCtors.insert fid acc.retCtors
          if acc.retCtors.length ≥ 2 then
            softMerges := softMerges.push acc.retCtors
        for (_, cs) in acc.jpCtors.toList do
          if cs.length ≥ 2 then
            softMerges := softMerges.push cs
        for grp in acc.caseSoft do
          if grp.length ≥ 2 then
            softMerges := softMerges.push grp
    -- 3. Pass 2: propagate 1-hop direct return ctors into callers' `case`/`ret`/`jmp`.
    for (_, fd) in F.funList do
      let allowSoft := !isDispatchKey fd.key
      if allowSoft then
        let acc := scanDirectCtorsCode cidToIdx funRetCtors true .leaf fd.body {}
        if acc.retCtors.length ≥ 2 then
          softMerges := softMerges.push acc.retCtors
        for (_, cs) in acc.jpCtors.toList do
          if cs.length ≥ 2 then
            softMerges := softMerges.push cs
        for grp in acc.caseSoft do
          if grp.length ≥ 2 then
            softMerges := softMerges.push grp
    -- 4. Apply tag-disjoint soft merges (prevents accidentally merging distinct structs).
    for grp in softMerges do
      uf := unionGroupList true uf grp
    -- 5. Choose the smallest `Src.CId` in each equivalence class as the canonical inductive ID.
    let mut repMinCid : Std.HashMap Nat IxCC.Src.CId := {}
    let mut reps : Array Nat := Array.replicate cids.size 0
    for i in [:cids.size] do
      let (r, uf') := uf.find i
      uf := uf'
      reps := reps.set! i r
      let cid := cids.getD i 0
      match repMinCid[r]? with
      | some cur => if cid < cur then repMinCid := repMinCid.insert r cid
      | none => repMinCid := repMinCid.insert r cid
    let mut out : Std.HashMap IxCC.Src.CId IxCC.Src.CId := {}
    for i in [:cids.size] do
      let cid := cids.getD i 0
      let r := reps.getD i i
      out := out.insert cid (repMinCid[r]?.getD cid)
    return out

/-- Default `Config` built purely from `F : Program` using `inferIndOfFromFir F`. -/
def mutShapeConfigFromFir (F : Program) : Config :=
  { defaultMutShapeConfig with indOf := inferIndOfFromFir F }

/-! ## 2. First-Class `List`-Inclusive Table Construction -/

private structure MutTables where
  enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey) := []
  datas : List Group := []
  listNil : Option IxCC.Key.CtorKey := none
  listCons : Option IxCC.Key.CtorKey := none
  /-- `(origD, nilCi, consCi)` in `datas` when `P` has pinned `List` constructors. -/
  listOrig? : Option (Nat × Nat × Nat) := none
  deriving Inhabited

private def buildMutTables (P : Program) (cfg : Config) : MutTables := Id.run do
  let listC := IxCC.Fir.listCtors P.ctors P.known
  let listNilK := listC.map (·.1.key)
  let listConsK := listC.map (·.2.key)
  let fallbackIndOf := inferIndOfFromFir P
  let indOfC (cid : IxCC.Src.CId) : Option IxCC.Src.CId :=
    match cfg.indOf cid with
    | some ind => some ind
    | none => fallbackIndOf cid
  -- Force `List.nil` and `List.cons` to share one inductive ID even if a custom `cfg.indOf`
  -- leaves one unmapped.
  let listInd? : Option IxCC.Src.CId :=
    match listNilK, listConsK with
    | some (.src cNil), some (.src cCons) =>
      match indOfC cNil, indOfC cCons with
      | some i1, _ => some i1
      | none, some i2 => some i2
      | none, none => some cNil
    | _, _ => none
  -- Force `Bool.false` and `Bool.true` to share one inductive ID.
  let boolInd? : Option IxCC.Src.CId :=
    match P.known.boolFalse, P.known.boolTrue with
    | some (.src cF), some (.src cT) =>
      match indOfC cF, indOfC cT with
      | some i1, _ => some i1
      | none, some i2 => some i2
      | none, none => some cF
    | _, _ => none
  let isNatSpecial (k : IxCC.Key.CtorKey) : Bool :=
    P.known.natZero == some k || P.known.natSucc == some k
  let mut groups : List Group := []
  for r in P.ctors do
    if !isNatSpecial r.key then
      if let .src cid := r.key then
        let ind? : Option IxCC.Src.CId :=
          if listNilK == some r.key || listConsK == some r.key then listInd?
          else if P.known.boolFalse == some r.key || P.known.boolTrue == some r.key then boolInd?
          else indOfC cid
        if let some ind := ind? then
          groups := IxCC.Fir.ShapeInfer.addCtor ind r.key r.arity groups
  let rawEnums := (groups.filter fun g => g.ctors.all (·.2 == 0)).map fun g =>
    (g.ind, g.ctors.map (·.1))
  -- Canonicalize 2-constructor `Bool` enum order to `[boolFalse, boolTrue]`.
  let enums := rawEnums.map fun (ind, ks) =>
    match P.known.boolFalse, P.known.boolTrue with
    | some kf, some kt =>
      if ks.length == 2 && ks.contains kf && ks.contains kt then (ind, [kf, kt])
      else (ind, ks)
    | _, _ => (ind, ks)
  let datas := groups.filter fun g => !g.ctors.all (·.2 == 0)
  let listOrig? : Option (Nat × Nat × Nat) :=
    match listNilK, listConsK with
    | some kn, some kc =>
      (datas.zipIdx).findSome? fun (g, d) =>
        match keyIndex kn g.ctors 0, keyIndex kc g.ctors 0 with
        | some nilCi, some consCi => some (d, nilCi, consCi)
        | _, _ => none
    | _, _ => none
  return { enums, datas, listNil := listNilK, listCons := listConsK, listOrig? }

private def boolEnumMut? (P : Program) (enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey)) :
    Option IxCC.Src.CId :=
  boolEnum? P { enums }

/-! ## 3. Multi-Occurrence Join-Point Inventory -/

private structure MutFunInfo where
  f : FunId
  fd : IxCC.Fir.Fun
  /-- Every `JoinId` mapped to ALL occurrence parameter lists (1 entry in normal FIR;
  `≥ 2` entries when sibling `jp`s share a `JoinId`). -/
  jpOccs : List (JoinId × List (List Var))

mutual

private def collectJpOccsCode :
    Code → Std.HashMap JoinId (List (List Var)) → Std.HashMap JoinId (List (List Var))
  | .bind _ _ k, m => collectJpOccsCode k m
  | .jp j ps _ b k, m =>
    let cur := m[j]?.getD []
    let m1 := m.insert j (cur ++ [ps])
    collectJpOccsCode k (collectJpOccsCode b m1)
  | .case _ alts d, m => collectJpOccsOpt d (collectJpOccsAlts alts m)
  | _, m => m

private def collectJpOccsAlts :
    List Alt → Std.HashMap JoinId (List (List Var)) → Std.HashMap JoinId (List (List Var))
  | [], m => m
  | .mk _ b :: rest, m => collectJpOccsAlts rest (collectJpOccsCode b m)

private def collectJpOccsOpt :
    Option Code → Std.HashMap JoinId (List (List Var)) → Std.HashMap JoinId (List (List Var))
  | none, m => m
  | some c, m => collectJpOccsCode c m

end

private def mutFunInfos (P : Program) : List MutFunInfo :=
  P.funs.toList.map fun (f, fd) =>
    let m := collectJpOccsCode fd.body {}
    { f, fd, jpOccs := m.toList }

/-! ## 4. Imperative Steensgaard Union-Find with Data-Field AND Array-Element Children -/

private inductive ChildKey where
  | field (origD : Nat) (ci : Nat) (fi : Nat)
  | arrElem
  deriving BEq, Hashable, DecidableEq

private structure UF where
  parent : Array Nat := #[]
  children : Array (List (ChildKey × Nat)) := #[]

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

private def UF.child (uf : UF) (x : Nat) (key : ChildKey) : Nat × UF :=
  let (r, uf1) := uf.find x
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

/-! ## 5. O(1) `Array`-Backed Forward Data-Flow Engine with `Array` & `List` Element Tracking -/

private structure PolySt where
  vars : Array (IxCC.Src.NatMap Shape)
  params : Array (List (Option Shape))
  rets : Array (Option Shape)
  fields : Array (Array (Array (Option Shape)))
  changed : Bool := false

private def PolySt.touch (st : PolySt) (ch : Bool) : PolySt :=
  if ch then { st with changed := true } else st

private structure PolyW where
  vm : IxCC.Src.NatMap Shape
  st : PolySt

private structure PolyCxBase where
  P : Program
  datasArr : Array Group
  srcKindMap : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind
  boolEnum : Option IxCC.Src.CId
  /-- Per-site override `(f, lhs) ↦ (dataId, ctorIdx)` for split polymorphic constructors
  and `.prim (.arr .toList)` sites. -/
  siteData : Std.HashMap (FunId × Var) (Nat × Nat)
  /-- `dataId ↦ (nilCi, consCi)` for every `List` `DataDecl` in `datasArr`. -/
  listDecls : Std.HashMap Nat (Nat × Nat)
  narrow : Bool := true
  /-- When `true` (dead-function pass), `st.fields` is read-only so dead functions can
  never pollute live `DataDecl`s. -/
  frozenFields : Bool := false
  /-- Functions whose `params` are frozen read-only (live functions during dead-function
  inference). -/
  frozenFuns : Std.HashSet FunId := {}

private structure PolyCx where
  base : PolyCxBase
  widen : Bool
  f : FunId

private def setVarMut (widen : Bool) (vm : IxCC.Src.NatMap Shape) (x : Var) (r : Option Shape) :
    IxCC.Src.NatMap Shape × Bool :=
  match r with
  | none => (vm, false)
  | some σ =>
    match vm.get? x with
    | none => (vm.insert x σ, true)
    | some old =>
      let new := join widen old σ
      if new == old then (vm, false) else (vm.insert x new, true)

private def paramVarsMut (widen : Bool) :
    List Var → List (Option Shape) → IxCC.Src.NatMap Shape × Bool → IxCC.Src.NatMap Shape × Bool
  | x :: xs, s :: ss, (vm, ch) =>
    let (vm', ch') := setVarMut widen vm x s
    paramVarsMut widen xs ss (vm', ch || ch')
  | _, _, acc => acc

private def fastClassify (srcKindMap : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind) :
    IxCC.Key.CtorKey → IxCC.Fir.ShapeInfer.Kind
  | .clo _ _ => .clo
  | .src cid => srcKindMap.getD cid .other
  | .arr => .other

private def joinSingleField (widen : Bool) (st : PolySt) (d ci fi : Nat) (s? : Option Shape) :
    PolySt :=
  match s? with
  | none => st
  | some _ =>
    if hd : d < st.fields.size then
      let ctors := st.fields[d]
      if hci : ci < ctors.size then
        let cur := ctors[ci]
        if hfi : fi < cur.size then
          let old := cur[fi]
          let new := joinOpt widen old s?
          if new == old then st
          else
            let cur' := cur.set fi new
            let ctors' := ctors.set ci cur'
            { st with fields := st.fields.set d ctors', changed := true }
        else st
      else st
    else st

private def joinFieldsFast (widen : Bool) (st : PolySt) (vm : IxCC.Src.NatMap Shape)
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

private def ctorArgsFitFrozen (vm : IxCC.Src.NatMap Shape)
    (fl : Array (Option Shape)) (as : List Arg) : Bool :=
  fl.size == as.length &&
    (as.zipIdx).all fun (a, i) =>
      match argShape? vm a, fl[i]?.bind id with
      | none, _ => true
      | some σ, some τ => σ.le τ
      | some _, none => false

private def callArgsFast (frozenFuns : Std.HashSet FunId) (widen : Bool) (w : PolyW)
    (g : FunId) (as : List Arg) : PolyW :=
  if frozenFuns.contains g then w
  else if hg : g < w.st.params.size then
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
    let (vm, ch) := setVarMut widen w.vm p (argShape? w.vm a)
    jmpArgsFast widen ps as { vm, st := w.st.touch ch }
  | _, _, w => w

/-- Array primitive transfer function for `IxCCAiur.Mutable`: tracks arbitrary element shapes
(`natLt`, `nat`, `enum`, `data`, nested `arr`, etc.) with `emptyElem` bottom sentinel for
`Array.empty`, and bridges `ofList`/`toList` directly to polyvariant `List` `DataDecl`s. -/
private def arrRhsShapeMut (cx : PolyCx) (w : PolyW) (lhs : Var) (op : IxCC.Src.ArrOp)
    (as : List Arg) : Option Shape × PolyW :=
  match op with
  | .empty =>
    match as with
    | [_] => (some (.arr emptyElem (some 0)), w)
    | _ => (some (.arr .any none), w)
  | .ofList =>
    match as with
    | [a] =>
      match argShape? w.vm a with
      | none => (none, w)
      | some (.data d) =>
        match cx.base.listDecls[d]? with
        | some (_, consCi) =>
          let elem? := w.st.fields[d]?.bind (·[consCi]?) |>.bind (·[0]?)
          let tail? := w.st.fields[d]?.bind (·[consCi]?) |>.bind (·[1]?)
          let tailOk := match tail? with
            | none => true
            | some none => true
            | some (some (.data d')) => d' == d
            | _ => false
          if tailOk then
            match elem? with
            | some (some e) => (some (.arr e none), w)
            | some none => (some (.arr emptyElem none), w)
            | none => (some (.arr .any none), w)
          else (some (.arr .any none), w)
        | none => (some (.arr .any none), w)
      | some _ => (some (.arr .any none), w)
    | _ => (some (.arr .any none), w)
  | .toList =>
    match as with
    | [a] =>
      match argShape? w.vm a with
      | none => (none, w)
      | some (.arr e _) =>
        let listTarget? : Option (Nat × Nat) :=
          match cx.base.siteData[(cx.f, lhs)]? with
          | some (d, _) => (cx.base.listDecls[d]?).map fun (_, consCi) => (d, consCi)
          | none =>
            match cx.base.P.known.listCons with
            | some (.src cCons) =>
              match cx.base.srcKindMap[cCons]? with
              | some (.data d _) => (cx.base.listDecls[d]?).map fun (_, consCi) => (d, consCi)
              | _ => none
            | _ => none
        match listTarget? with
        | some (d, consCi) =>
          if cx.base.frozenFields then
            let elemOk := match w.st.fields[d]?.bind (·[consCi]?) |>.bind (·[0]?) with
              | some (some ef) => e == emptyElem || e.le ef
              | _ => false
            let tailOk := match (w.st.fields[d]?.bind (·[consCi]?) |>.bind (·[1]?)) with
              | some (some (Shape.data d')) => d' == d
              | _ => false
            if elemOk && tailOk then (some (.data d), w) else (some .any, w)
          else
            let st1 := if e == emptyElem then w.st else joinSingleField cx.widen w.st d consCi 0 (some e)
            let st2 := joinSingleField cx.widen st1 d consCi 1 (some (.data d))
            (some (.data d), { w with st := st2 })
        | none => (some .any, w)
      | some _ => (some .any, w)
    | _ => (some .any, w)
  | _ =>
    match argShapes? w.vm as with
    | none => (none, w)
    | some σs =>
      let res : Option Shape :=
        match op, σs with
        | .replicate, [_, ν] => some (.arr ν none)
        | .size, [.arr _ (some n)] => some (.natLt (n + 1))
        | .size, [_] => some .nat
        | .get, [.arr e _, _] => if e == emptyElem then none else some e
        | .set, [.arr e n, _, ν] => some (.arr (join cx.widen e ν) n)
        | .push, [.arr e n, ν] => some (.arr (join cx.widen e ν) (n.map (· + 1)))
        | .pop, [.arr e n] => some (.arr e (n.map (· - 1)))
        | .append, [.arr e _, .arr e' _] => some (.arr (join cx.widen e e') none)
        | .extract, [.arr e _, _, _] => some (.arr e none)
        | .copySlice, [.arr e _, _, .arr e' _, _, _] => some (.arr (join cx.widen e e') none)
        | .toLimbs, [_] => some (.arr (.natLt (2 ^ 64)) none)
        | .ofLimbs, [_] => some .nat
        | op, σs => some (IxCC.Fir.Shape.arrShape op σs)
      (res, w)

private def polyRhsShapeMut (cx : PolyCx) (w : PolyW) (lhs : Var) : Rhs → Option Shape × PolyW
  | .arg a => (argShape? w.vm a, w)
  | .ctor c as =>
    match cx.base.siteData[(cx.f, lhs)]? with
    | some (d, ci) =>
      match w.st.fields[d]?.bind (·[ci]?) with
      | some arr =>
        if arr.size != as.length then (some .any, w)
        else if cx.base.frozenFields then
          if ctorArgsFitFrozen w.vm arr as then (some (.data d), w) else (some .any, w)
        else
          (some (.data d), { w with st := joinFieldsFast cx.widen w.st w.vm d ci as })
      | none => (some .any, w)
    | none =>
      match fastClassify cx.base.srcKindMap c.key with
      | .clo => (some (.fn .any .any), w)
      | .enum ind => (some (if as.isEmpty then .enum ind else .any), w)
      | .data d ci =>
        match w.st.fields[d]?.bind (·[ci]?) with
        | some arr =>
          if arr.size != as.length then (some .any, w)
          else if cx.base.frozenFields then
            if ctorArgsFitFrozen w.vm arr as then (some (.data d), w) else (some .any, w)
          else
            (some (.data d), { w with st := joinFieldsFast cx.widen w.st w.vm d ci as })
        | none => (some .any, w)
      | _ => (some .any, w)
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
    match op with
    | .arr aop => arrRhsShapeMut cx w lhs aop as
    | _ =>
      if IxCC.Fir.Shape.isBoolPrim op then
        match cx.base.boolEnum with
        | some ind => (some (.enum ind), w)
        | none => (some .any, w)
      else ((argShapes? w.vm as).map (IxCC.Fir.Shape.primShape op), w)
  | .call g as =>
    let ret? := (w.st.rets[g]?).getD none
    (ret?, callArgsFast cx.base.frozenFuns cx.widen w g as)

mutual

private def polyGoCodeMut (cx : PolyCx) (jps : IxCC.Src.NatMap (List Var)) : Code → PolyW → PolyW
  | .bind x (.prim op as) (.case b alts d), w =>
    let (s, w1) := polyRhsShapeMut cx w x (.prim op as)
    let (vm, ch) := setVarMut cx.widen w1.vm x s
    let w2 : PolyW := { vm, st := w1.st.touch ch }
    if cx.base.narrow && b == x && cx.base.P.known.boolTrue != cx.base.P.known.boolFalse then
      match natBoundOfPrim op as with
      | some fact =>
        if fact.var != x then polyGoOptMut cx jps d (polyGoAltsBoundMut cx jps fact alts w2)
        else polyGoOptMut cx jps d (polyGoAltsMut cx jps alts w2)
      | none => polyGoOptMut cx jps d (polyGoAltsMut cx jps alts w2)
    else polyGoOptMut cx jps d (polyGoAltsMut cx jps alts w2)
  | .bind x r k, w =>
    let (s, w1) := polyRhsShapeMut cx w x r
    let (vm, ch) := setVarMut cx.widen w1.vm x s
    polyGoCodeMut cx jps k { vm, st := w1.st.touch ch }
  | .jp j ps isRec body k, w =>
    let jpsK := jps.insert j ps
    let jpsB := if isRec then jpsK else jps
    polyGoCodeMut cx jpsK k (polyGoCodeMut cx jpsB body w)
  | .jmp j as, w => jmpArgsFast cx.widen (jps.getD j []) as w
  | .case _ alts d, w => polyGoOptMut cx jps d (polyGoAltsMut cx jps alts w)
  | .ret a, w => joinRetFast cx.widen cx.f w (argShape? w.vm a)
  | .tcall g as, w =>
    let w1 := callArgsFast cx.base.frozenFuns cx.widen w g as
    joinRetFast cx.widen cx.f w1 ((w1.st.rets[g]?).getD none)
  | .trap, w => w

private def polyGoAltsMut (cx : PolyCx) (jps : IxCC.Src.NatMap (List Var)) :
    List Alt → PolyW → PolyW
  | [], w => w
  | .mk _ b :: rest, w => polyGoAltsMut cx jps rest (polyGoCodeMut cx jps b w)

private def polyGoAltsBoundMut (cx : PolyCx) (jps : IxCC.Src.NatMap (List Var))
    (fact : IxCC.Fir.Shape.NatBoundFact) : List Alt → PolyW → PolyW
  | [], w => w
  | .mk key b :: rest, w =>
    if fact.matchesKey cx.base.P.known key then
      let saved := w.vm.get? fact.var
      let refined : Shape :=
        match saved with
        | some σ =>
          if (Shape.natLt fact.bound).le σ && !σ.le (.natLt fact.bound) then .natLt fact.bound
          else σ
        | none => .natLt fact.bound
      let wAfter := polyGoCodeMut cx jps b { w with vm := w.vm.insert fact.var refined }
      let vmRestored :=
        match saved with
        | some σ => wAfter.vm.insert fact.var σ
        | none => wAfter.vm.erase fact.var
      polyGoAltsBoundMut cx jps fact rest { wAfter with vm := vmRestored }
    else
      polyGoAltsBoundMut cx jps fact rest (polyGoCodeMut cx jps b w)

private def polyGoOptMut (cx : PolyCx) (jps : IxCC.Src.NatMap (List Var)) :
    Option Code → PolyW → PolyW
  | none, w => w
  | some c, w => polyGoCodeMut cx jps c w

end

/-- Synchronize sibling `jp` occurrences sharing a `JoinId` so every occurrence's parameter
variables hold the pointwise join of all occurrences. -/
private def syncDupJpOccs (widen : Bool) (jpOccs : List (JoinId × List (List Var)))
    (vm0 : IxCC.Src.NatMap Shape) : IxCC.Src.NatMap Shape × Bool := Id.run do
  let mut vm := vm0
  let mut ch := false
  for (_, occs) in jpOccs do
    match occs with
    | [] | [_] => pure ()
    | first :: rest =>
      let mut acc : List (Option Shape) := first.map fun p => vm.get? p
      for ps in rest do
        if ps.length == first.length then
          acc := joinList widen acc (ps.map fun p => vm.get? p)
      for ps in occs do
        if ps.length == first.length then
          for (p, s?) in ps.zip acc do
            let (vm', c) := setVarMut widen vm p s?
            vm := vm'
            ch := ch || c
  return (vm, ch)

private def polyFunPassMut (cxBase : PolyCxBase) (widen : Bool) (st : PolySt)
    (fi : MutFunInfo) : PolySt :=
  let paramList := fi.fd.params.map (·.1)
  let cx : PolyCx := { base := cxBase, widen, f := fi.f }
  let curVm := st.vars.getD fi.f .leaf
  let curPs := st.params.getD fi.f []
  let (vm0, ch0) := paramVarsMut widen paramList curPs (curVm, false)
  let w := polyGoCodeMut cx .leaf fi.fd.body { vm := vm0, st := st.touch ch0 }
  let (vm1, ch1) := syncDupJpOccs widen fi.jpOccs w.vm
  let st1 := w.st.touch ch1
  if hf : fi.f < st1.vars.size then
    { st1 with vars := st1.vars.set fi.f vm1 }
  else st1

private def fillMut (cxBase : PolyCxBase) (funs : List MutFunInfo) (st0 : PolySt) : PolySt := Id.run do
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
      let allJpVars := fi.jpOccs.flatMap fun (_, occs) => occs.flatMap id
      let missing := allJpVars.filter fun p => (vm.get? p).isNone
      if !missing.isEmpty then
        vars := vars.set fi.f (missing.foldl (fun m p => m.insert p .any) vm)
        ch := true
  if ch then return { st0 with vars, changed := true }
  -- 3. Unseen constructor fields (for `List` `DataDecl`s whose `cons` tail is unseen, fill
  --    tail with `.data d` so `listDataElem?` remains valid).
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
    for d in [:fields.size] do
      if hd : d < fields.size then
        let ctors := fields[d]
        let listConsCi? := (cxBase.listDecls[d]?).map (·.2)
        let mut ctors' := ctors
        for ci in [:ctors.size] do
          if hci : ci < ctors'.size then
            let fl := ctors'[ci]
            if fl.any (·.isNone) then
              let isListCons := listConsCi? == some ci
              let fl' := fl.mapIdx fun fi s =>
                match s with
                | some _ => s
                | none =>
                  if isListCons && fi == 1 then some (.data d)
                  else some .any
              ctors' := ctors'.set ci fl'
        fields := fields.set d ctors'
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

private def polyForwardOnlyMut (cxBase : PolyCxBase) (cfg : Config) (funs : List MutFunInfo) :
    Nat → Nat → PolySt → PolySt
  | 0, _, st => st
  | fuel + 1, i, st =>
    let st1 := funs.foldl (polyFunPassMut cxBase (decide (cfg.widenAfter ≤ i))) { st with changed := false }
    if st1.changed then polyForwardOnlyMut cxBase cfg funs fuel (i + 1) st1 else st1

private def polyLoopMut (cxBase : PolyCxBase) (cfg : Config) (funs : List MutFunInfo) :
    Nat → Nat → PolySt → PolySt
  | 0, _, st => st
  | fuel + 1, i, st =>
    let st1 := funs.foldl (polyFunPassMut cxBase (decide (cfg.widenAfter ≤ i))) { st with changed := false }
    if st1.changed then polyLoopMut cxBase cfg funs fuel (i + 1) st1
    else
      let st2 := fillMut cxBase funs st1
      if st2.changed then polyLoopMut cxBase cfg funs fuel (i + 1) st2 else st1

/-- Stabilization-only forward loop (without calling `fillMut`), run after backward
array-element propagation so `get`/call consequences of raised element shapes propagate. -/
private def polyStabilizeMut (cxBase : PolyCxBase) (funs : List MutFunInfo) :
    Nat → PolySt → PolySt
  | 0, st => st
  | fuel + 1, st =>
    let st1 := funs.foldl (polyFunPassMut cxBase true) { st with changed := false }
    if st1.changed then polyStabilizeMut cxBase funs fuel st1 else st1

/-! ### Live/Dead Reachability & Demand-Driven Unseen-Field Inference -/

mutual

private def calleesCodeMut : Code → List FunId → List FunId
  | .bind _ (.call g _) k, acc => calleesCodeMut k (if acc.contains g then acc else g :: acc)
  | .bind _ _ k, acc => calleesCodeMut k acc
  | .jp _ _ _ b k, acc => calleesCodeMut k (calleesCodeMut b acc)
  | .case _ alts d, acc => calleesOptMut d (calleesAltsMut alts acc)
  | .tcall g _, acc => if acc.contains g then acc else g :: acc
  | _, acc => acc

private def calleesAltsMut : List Alt → List FunId → List FunId
  | [], acc => acc
  | .mk _ b :: rest, acc => calleesAltsMut rest (calleesCodeMut b acc)

private def calleesOptMut : Option Code → List FunId → List FunId
  | none, acc => acc
  | some c, acc => calleesCodeMut c acc

end

private def reachStepMut (edges : List (FunId × List FunId)) (seen : IxCC.Src.NatMap Bool) :
    IxCC.Src.NatMap Bool × Bool :=
  edges.foldl (init := (seen, false)) fun (m, ch) (f, cs) =>
    if m.getD f false then
      cs.foldl (init := (m, ch)) fun (m', ch') g =>
        if m'.getD g false then (m', ch') else (m'.insert g true, true)
    else (m, ch)

private def reachLoopMut (edges : List (FunId × List FunId)) :
    Nat → IxCC.Src.NatMap Bool → IxCC.Src.NatMap Bool
  | 0, seen => seen
  | fuel + 1, seen =>
    let (seen', ch) := reachStepMut edges seen
    if ch then reachLoopMut edges fuel seen' else seen

private def reachableFunsMut (P : Program) (funs : List MutFunInfo) : IxCC.Src.NatMap Bool :=
  if P.exports.isEmpty then
    funs.foldl (init := (.leaf : IxCC.Src.NatMap Bool)) fun m fi => m.insert fi.f true
  else
    let edges := funs.map fun fi => (fi.f, calleesCodeMut fi.fd.body [])
    let init := P.exports.foldl (init := (.leaf : IxCC.Src.NatMap Bool)) fun m f => m.insert f true
    reachLoopMut edges (funs.length + 1) init

mutual

private def collectConstructedCidsCode :
    Code → Std.HashSet IxCC.Src.CId → Std.HashSet IxCC.Src.CId
  | .bind _ (.ctor c _) k, s =>
    let s1 := match c.key with | .src cid => s.insert cid | _ => s
    collectConstructedCidsCode k s1
  | .bind _ _ k, s => collectConstructedCidsCode k s
  | .jp _ _ _ b k, s => collectConstructedCidsCode k (collectConstructedCidsCode b s)
  | .case _ alts d, s =>
    collectConstructedCidsOpt d (collectConstructedCidsAlts alts s)
  | _, s => s

private def collectConstructedCidsAlts :
    List Alt → Std.HashSet IxCC.Src.CId → Std.HashSet IxCC.Src.CId
  | [], s => s
  | .mk _ b :: rest, s => collectConstructedCidsAlts rest (collectConstructedCidsCode b s)

private def collectConstructedCidsOpt :
    Option Code → Std.HashSet IxCC.Src.CId → Std.HashSet IxCC.Src.CId
  | none, s => s
  | some c, s => collectConstructedCidsCode c s

end

private def collectConstructedCids (funs : List MutFunInfo) : Std.HashSet IxCC.Src.CId :=
  funs.foldl (init := {}) fun s fi => collectConstructedCidsCode fi.fd.body s

private def hasEmptyElem : Shape → Bool
  | .inter .any .any => true
  | .arr e _ => hasEmptyElem e
  | .fn a b => hasEmptyElem a || hasEmptyElem b
  | .inter a b => hasEmptyElem a || hasEmptyElem b
  | _ => false

private def isConcreteDemand (σ : Shape) : Bool :=
  σ != .any && !hasEmptyElem σ

/-- Build map from `.src cid` to its unique `Shape` (`.enum ind`, `.data d`, or `.nat`)
whenever `cid` belongs to exactly one `enum` or non-split `DataDecl`. -/
private def buildUniqueCtorShape (P : Program)
    (enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey)) (datasArr : Array Group) :
    Std.HashMap IxCC.Src.CId Shape := Id.run do
  let mut counts : Std.HashMap IxCC.Src.CId Nat := {}
  let mut shapes : Std.HashMap IxCC.Src.CId Shape := {}
  for (ind, ks) in enums do
    for k in ks do
      if let .src cid := k then
        counts := counts.insert cid (counts[cid]?.getD 0 + 1)
        shapes := shapes.insert cid (.enum ind)
  for (g, d) in datasArr.toList.zipIdx do
    for (k, _) in g.ctors do
      if let .src cid := k then
        counts := counts.insert cid (counts[cid]?.getD 0 + 1)
        shapes := shapes.insert cid (.data d)
  let mut out : Std.HashMap IxCC.Src.CId Shape := {}
  for (cid, cnt) in counts.toList do
    if cnt == 1 then
      if let some σ := shapes[cid]? then
        out := out.insert cid σ
  if let some (.src cz) := P.known.natZero then out := out.insert cz .nat
  if let some (.src cs) := P.known.natSucc then out := out.insert cs .nat
  return out

private def uniqueShapeOfKey (uniq : Std.HashMap IxCC.Src.CId Shape) :
    IxCC.Key.CtorKey → Option Shape
  | .src cid => uniq[cid]?
  | _ => none

private def uniqueShapeOfAlts (uniq : Std.HashMap IxCC.Src.CId Shape) (alts : List Alt) :
    Option Shape := Id.run do
  let mut found : Option Shape := none
  for (.mk ck _) in alts do
    if let some σ := uniqueShapeOfKey uniq ck then
      match found with
      | none => found := some σ
      | some σ0 => if σ0 != σ then return none
  return found

/-- For a split container constructor `c` (such as `List.cons` or `Option.some`), search
`datasArr` for a `DataDecl d` whose field `i` of `c` already matches `target` (for `List`,
also checking tail consistency). Returns the first match so pre-dedup duplicate copies do
not spuriously suppress a match. -/
private def findMatchingDataForProj (datasArr : Array Group)
    (listDecls : Std.HashMap Nat (Nat × Nat)) (st : PolySt)
    (c : IxCC.Key.CtorKey) (i : Nat) (target : Shape) : Option Nat := Id.run do
  if !isConcreteDemand target then return none
  for d in [:datasArr.size] do
    if hd : d < datasArr.size then
      let g := datasArr[d]
      if let some ci := keyIndex c g.ctors 0 then
        if let some (some fsh) := st.fields[d]?.bind (·[ci]?) |>.bind (·[i]?) then
          if fsh == target then
            let listOk := match listDecls[d]? with
              | some (_, consCi) =>
                if ci == consCi then
                  match st.fields[d]?.bind (·[consCi]?) |>.bind (·[1]?) with
                  | some (some (Shape.data d')) => d' == d
                  | some none => true
                  | _ => false
                else true
              | none => true
            if listOk then return some d
  return none

/-- Allocate a fresh demand-driven `List sx` or 2-ctor `Option`-shaped `DataDecl` when
`proj y c 0` demands a concrete element shape `sx` that no existing split `DataDecl`
currently instantiates (e.g., `List IndType` in an unconstructed `indDecl` arm). -/
private def materializeDemandContainer (P : Program) (allowWrite : Bool)
    (datasArr : Array Group) (listDecls : Std.HashMap Nat (Nat × Nat)) (st : PolySt)
    (c : IxCC.Key.CtorKey) (i : Nat) (sx : Shape) :
    Option (Nat × Array Group × Std.HashMap Nat (Nat × Nat) × PolySt) := Id.run do
  if !allowWrite || i != 0 || !isConcreteDemand sx || datasArr.size ≥ 4096 then return none
  -- Case 1: `List.cons`
  if P.known.listCons == some c then
    for (ld, (nilCi, consCi)) in listDecls.toList do
      if let some g := datasArr[ld]? then
        let dNew := datasArr.size
        let fls : Array (Array (Option Shape)) :=
          (g.ctors.toArray).mapIdx fun ci (_, arity) =>
            if ci == consCi && arity == 2 then #[some sx, some (.data dNew)]
            else Array.replicate arity none
        let datasArr' := datasArr.push g
        let listDecls' := listDecls.insert dNew (nilCi, consCi)
        let st' := { st with fields := st.fields.push fls, changed := true }
        return some (dNew, datasArr', listDecls', st')
  -- Case 2: 2-constructor `Option`-like container (`[0-ary, c(1)]`)
  for d in [:datasArr.size] do
    if hd : d < datasArr.size then
      let g := datasArr[d]
      if g.ctors.length == 2 then
        if let some ci := keyIndex c g.ctors 0 then
          let otherCi := 1 - ci
          if let (some (_, 1), some (_, 0)) := (g.ctors[ci]?, g.ctors[otherCi]?) then
            let dNew := datasArr.size
            let fls : Array (Array (Option Shape)) :=
              (g.ctors.toArray).mapIdx fun idx (_, arity) =>
                if idx == ci then #[some sx] else Array.replicate arity none
            let datasArr' := datasArr.push g
            let st' := { st with fields := st.fields.push fls, changed := true }
            return some (dNew, datasArr', listDecls, st')
  return none

private def demandVar (unseenVars : Std.HashSet Var) (vm : IxCC.Src.NatMap Shape)
    (x : Var) (expected : Shape) : IxCC.Src.NatMap Shape × Bool :=
  if !isConcreteDemand expected then (vm, false)
  else
    match vm.get? x with
    | none => (vm.insert x expected, true)
    | some cur =>
      if unseenVars.contains x && expected.le cur && !cur.le expected then
        (vm.insert x expected, true)
      else (vm, false)

private def demandArg (unseenVars : Std.HashSet Var) (vm : IxCC.Src.NatMap Shape)
    (a : Arg) (expected : Shape) : IxCC.Src.NatMap Shape × Bool :=
  match a with
  | .var y => demandVar unseenVars vm y expected
  | _ => (vm, false)

private def demandArgs (unseenVars : Std.HashSet Var) :
    List Arg → List (Option Shape) → IxCC.Src.NatMap Shape × Bool →
      IxCC.Src.NatMap Shape × Bool
  | a :: as, some τ :: τs, (vm, ch) =>
    let (vm', c) := demandArg unseenVars vm a τ
    demandArgs unseenVars as τs (vm', ch || c)
  | _ :: as, none :: τs, acc => demandArgs unseenVars as τs acc
  | _, _, acc => acc

private def demandField (allowWrite : Bool) (unseenFields : Std.HashSet (Nat × Nat × Nat))
    (constructedCids : Std.HashSet IxCC.Src.CId) (datasArr : Array Group)
    (st : PolySt) (d ci fi : Nat) (expected : Shape) : PolySt × Bool :=
  if !allowWrite || !isConcreteDemand expected || !unseenFields.contains (d, ci, fi) then (st, false)
  else if hd : d < st.fields.size then
    let ctors := st.fields[d]
    if hci : ci < ctors.size then
      let fl := ctors[ci]
      if hfi : fi < fl.size then
        let isUnconstructed :=
          match (datasArr[d]?).bind fun g => g.ctors[ci]? with
          | some (.src cid, _) => !constructedCids.contains cid
          | _ => false
        match fl[fi] with
        | none =>
          let fl' := fl.set fi (some expected)
          let ctors' := ctors.set ci fl'
          ({ st with fields := st.fields.set d ctors', changed := true }, true)
        | some cur =>
          let next :=
            if isUnconstructed && expected.le cur && !cur.le expected then expected
            else if cur.le expected then cur
            else join true cur expected
          if next == cur then (st, false)
          else
            let fl' := fl.set fi (some next)
            let ctors' := ctors.set ci fl'
            ({ st with fields := st.fields.set d ctors', changed := true }, true)
      else (st, false)
    else (st, false)
  else (st, false)

private structure DemandState where
  vm : IxCC.Src.NatMap Shape
  st : PolySt
  datasArr : Array Group
  listDecls : Std.HashMap Nat (Nat × Nat)
  ret? : Option Shape := none
  changed : Bool := false

private def isNatDomainPrim : IxCC.Lam.Prim → Bool
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd
  | .natLand | .natLor | .natXor | .natShl | .natShr | .natPred
  | .natBeq | .natBle | .natBlt => true
  | _ => false

mutual

private def demandUnseenCodeMut (cxBase : PolyCxBase) (uniq : Std.HashMap IxCC.Src.CId Shape)
    (allowFieldWrite allowMaterialize : Bool) (unseenFields : Std.HashSet (Nat × Nat × Nat))
    (constructedCids : Std.HashSet IxCC.Src.CId) (unseenVars : Std.HashSet Var)
    (f : FunId) (jps : IxCC.Src.NatMap (List Var)) : Code → DemandState → DemandState
  | .bind x r k, ds0 =>
    -- Walk continuation `k` first (bottom-up demand propagation).
    let ds1 := demandUnseenCodeMut cxBase uniq allowFieldWrite allowMaterialize unseenFields
      constructedCids unseenVars f jps k ds0
    let sx? := ds1.vm.get? x
    match r with
    | .arg a =>
      -- Backward from `x` to `a`, and forward from `a` to `x`.
      let (vm1, c1) := match sx? with
        | some sx => demandArg unseenVars ds1.vm a sx
        | none => (ds1.vm, false)
      let (vm2, c2) := match argShape? vm1 a with
        | some sa => demandVar unseenVars vm1 x sa
        | none => (vm1, false)
      { ds1 with vm := vm2, changed := ds1.changed || c1 || c2 }
    | .ctor c as =>
      let (vm0, c0) :=
        if sx?.isNone then
          match cxBase.siteData[(f, x)]? with
          | some (d, _) => demandVar unseenVars ds1.vm x (.data d)
          | none =>
            match uniqueShapeOfKey uniq c.key with
            | some σ => demandVar unseenVars ds1.vm x σ
            | none => (ds1.vm, false)
        else (ds1.vm, false)
      match vm0.get? x with
      | some (.data d) =>
        match (ds1.datasArr[d]?).bind fun g => keyIndex c.key g.ctors 0 with
        | some ci =>
          match ds1.st.fields[d]?.bind (·[ci]?) with
          | some fl =>
            let (vm1, c1) := demandArgs unseenVars as fl.toList (vm0, false)
            { ds1 with vm := vm1, changed := ds1.changed || c0 || c1 }
          | none => { ds1 with vm := vm0, changed := ds1.changed || c0 }
        | none => { ds1 with vm := vm0, changed := ds1.changed || c0 }
      | _ => { ds1 with vm := vm0, changed := ds1.changed || c0 }
    | .proj y c i =>
      -- 1. Infer `y` from unique constructor `c`, existing matching split DataDecl, or
      --    fresh demand-materialized `List`/`Option` DataDecl.
      let (vm0, datas0, listDecls0, st0, c0) :=
        if (ds1.vm.get? y).isNone then
          match uniqueShapeOfKey uniq c with
          | some σ =>
            let (v, ch) := demandVar unseenVars ds1.vm y σ
            (v, ds1.datasArr, ds1.listDecls, ds1.st, ch)
          | none =>
            match sx? with
            | some sx =>
              match findMatchingDataForProj ds1.datasArr ds1.listDecls ds1.st c i sx with
              | some d =>
                let (v, ch) := demandVar unseenVars ds1.vm y (.data d)
                (v, ds1.datasArr, ds1.listDecls, ds1.st, ch)
              | none =>
                match materializeDemandContainer cxBase.P (allowFieldWrite && allowMaterialize) ds1.datasArr
                    ds1.listDecls ds1.st c i sx with
                | some (dNew, da', ld', st') =>
                  let (v, _) := demandVar unseenVars ds1.vm y (.data dNew)
                  (v, da', ld', st', true)
                | none => (ds1.vm, ds1.datasArr, ds1.listDecls, ds1.st, false)
            | none => (ds1.vm, ds1.datasArr, ds1.listDecls, ds1.st, false)
        else (ds1.vm, ds1.datasArr, ds1.listDecls, ds1.st, false)
      -- 2. Propagate between `st.fields[d][ci][i]` and `x`.
      match vm0.get? y with
      | some (.data d) =>
        match (datas0[d]?).bind fun g => keyIndex c g.ctors 0 with
        | some ci =>
          match st0.fields[d]?.bind (·[ci]?) |>.bind (·[i]?) with
          | some (some fsh) =>
            let (vm1, c1) := demandVar unseenVars vm0 x fsh
            let (st1, c2) := match vm1.get? x with
              | some sx => demandField allowFieldWrite unseenFields constructedCids datas0 st0 d ci i sx
              | none => (st0, false)
            { ds1 with vm := vm1, st := st1, datasArr := datas0, listDecls := listDecls0,
                       changed := ds1.changed || c0 || c1 || c2 }
          | some none =>
            match vm0.get? x with
            | some sx =>
              let (st1, c1) := demandField allowFieldWrite unseenFields constructedCids datas0 st0 d ci i sx
              { ds1 with vm := vm0, st := st1, datasArr := datas0, listDecls := listDecls0,
                         changed := ds1.changed || c0 || c1 }
            | none =>
              { ds1 with vm := vm0, st := st0, datasArr := datas0, listDecls := listDecls0,
                         changed := ds1.changed || c0 }
          | none =>
            { ds1 with vm := vm0, st := st0, datasArr := datas0, listDecls := listDecls0,
                       changed := ds1.changed || c0 }
        | none =>
          { ds1 with vm := vm0, st := st0, datasArr := datas0, listDecls := listDecls0,
                     changed := ds1.changed || c0 }
      | some σ =>
        if σ.le .nat && cxBase.P.known.natSucc == some c && i == 0 then
          let (vm1, c1) := demandVar unseenVars vm0 x σ
          { ds1 with vm := vm1, st := st0, datasArr := datas0, listDecls := listDecls0,
                     changed := ds1.changed || c0 || c1 }
        else
          -- Even if `y` is currently `.any`, if `c` is an unconstructed unique constructor of
          -- `DataDecl d`, consumer demand on `x` still safely types unseen field `(d, ci, i)`.
          let (st1, c1) :=
            match c, uniqueShapeOfKey uniq c, vm0.get? x with
            | .src cid, some (.data d), some sx =>
              if !constructedCids.contains cid then
                match (datas0[d]?).bind fun g => keyIndex c g.ctors 0 with
                | some ci => demandField allowFieldWrite unseenFields constructedCids datas0 st0 d ci i sx
                | none => (st0, false)
              else (st0, false)
            | _, _, _ => (st0, false)
          { ds1 with vm := vm0, st := st1, datasArr := datas0, listDecls := listDecls0,
                     changed := ds1.changed || c0 || c1 }
      | none =>
        { ds1 with vm := vm0, st := st0, datasArr := datas0, listDecls := listDecls0,
                   changed := ds1.changed || c0 }
    | .prim op as =>
      let (vm1, c1) :=
        if isNatDomainPrim op then
          as.foldl (init := (ds1.vm, false)) fun (vm, ch) a =>
            let (vm', c) := demandArg unseenVars vm a .nat
            (vm', ch || c)
        else
          match op, as with
          | .word _ .ofNat, [a] => demandArg unseenVars ds1.vm a .nat
          | .word w _, _ =>
            as.foldl (init := (ds1.vm, false)) fun (vm, ch) a =>
              let (vm', c) := demandArg unseenVars vm a (.natLt w.size)
              (vm', ch || c)
          | .arr .get, [a, idx] =>
            let (v1, c1) := demandArg unseenVars ds1.vm idx .nat
            match sx? with
            | some sx =>
              if isConcreteDemand sx then
                let (v2, c2) := demandArg unseenVars v1 a (.arr sx none)
                (v2, c1 || c2)
              else (v1, c1)
            | none => (v1, c1)
          | .arr .set, [a, idx, v] =>
            let (v1, c1) := demandArg unseenVars ds1.vm idx .nat
            match sx? with
            | some (.arr e _) =>
              if isConcreteDemand e then
                let (v2, c2) := demandArg unseenVars v1 a (.arr e none)
                let (v3, c3) := demandArg unseenVars v2 v e
                (v3, c1 || c2 || c3)
              else (v1, c1)
            | _ => (v1, c1)
          | .arr .push, [a, v] =>
            match sx? with
            | some (.arr e _) =>
              if isConcreteDemand e then
                let (v1, c1) := demandArg unseenVars ds1.vm a (.arr e none)
                let (v2, c2) := demandArg unseenVars v1 v e
                (v2, c1 || c2)
              else (ds1.vm, false)
            | _ => (ds1.vm, false)
          | .arr .pop, [a] | .arr .extract, [a, _, _] =>
            match sx? with
            | some (.arr e _) =>
              if isConcreteDemand e then demandArg unseenVars ds1.vm a (.arr e none)
              else (ds1.vm, false)
            | _ => (ds1.vm, false)
          | .arr .append, [a, b] | .arr .copySlice, [a, _, b, _, _] =>
            match sx? with
            | some (.arr e _) =>
              if isConcreteDemand e then
                let (v1, c1) := demandArg unseenVars ds1.vm a (.arr e none)
                let (v2, c2) := demandArg unseenVars v1 b (.arr e none)
                (v2, c1 || c2)
              else (ds1.vm, false)
            | _ => (ds1.vm, false)
          | .arr .toList, [a] =>
            match sx? with
            | some (.data d) =>
              match ds1.listDecls[d]? with
              | some (_, consCi) =>
                match ds1.st.fields[d]?.bind (·[consCi]?) |>.bind (·[0]?) with
                | some (some e) =>
                  if isConcreteDemand e then demandArg unseenVars ds1.vm a (.arr e none)
                  else (ds1.vm, false)
                | _ => (ds1.vm, false)
              | none => (ds1.vm, false)
            | _ => (ds1.vm, false)
          | _, _ => (ds1.vm, false)
      { ds1 with vm := vm1, changed := ds1.changed || c1 }
    | .call g as =>
      let ps := ds1.st.params.getD g []
      let (vm1, c1) := demandArgs unseenVars as ps (ds1.vm, false)
      let (vm2, c2) := match ds1.st.rets.getD g none with
        | some rsh => demandVar unseenVars vm1 x rsh
        | none => (vm1, false)
      { ds1 with vm := vm2, changed := ds1.changed || c1 || c2 }
  | .jp j ps isRec b k, ds0 =>
    let jpsK := jps.insert j ps
    let jpsB := if isRec then jpsK else jps
    -- Demand inside `b` first so `ps` pick up consumer demands, then `k` propagates to `jmp` args.
    let ds1 := demandUnseenCodeMut cxBase uniq allowFieldWrite allowMaterialize unseenFields
      constructedCids unseenVars f jpsB b ds0
    demandUnseenCodeMut cxBase uniq allowFieldWrite allowMaterialize unseenFields
      constructedCids unseenVars f jpsK k ds1
  | .jmp j as, ds0 =>
    let ps := (jps.getD j []).map fun p => ds0.vm.get? p
    let (vm1, c1) := demandArgs unseenVars as ps (ds0.vm, false)
    { ds0 with vm := vm1, changed := ds0.changed || c1 }
  | .case y alts d, ds0 =>
    let ds1 := demandUnseenOptMut cxBase uniq allowFieldWrite allowMaterialize unseenFields
      constructedCids unseenVars f jps d
        (demandUnseenAltsMut cxBase uniq allowFieldWrite allowMaterialize unseenFields
          constructedCids unseenVars f jps alts ds0)
    match uniqueShapeOfAlts uniq alts with
    | some σ =>
      let (vm1, c1) := demandVar unseenVars ds1.vm y σ
      { ds1 with vm := vm1, changed := ds1.changed || c1 }
    | none => ds1
  | .ret a, ds0 =>
    let expRet? := ds0.ret?.orElse fun _ => ds0.st.rets.getD f none
    let (vm1, c1) := match expRet? with
      | some rsh => demandArg unseenVars ds0.vm a rsh
      | none => (ds0.vm, false)
    let ret' := match expRet?, argShape? vm1 a with
      | none, some sa => if isConcreteDemand sa then some sa else none
      | cur, _ => cur
    { ds0 with vm := vm1, ret? := ret', changed := ds0.changed || c1 || (ret' != ds0.ret?) }
  | .tcall g as, ds0 =>
    let ps := ds0.st.params.getD g []
    let (vm1, c1) := demandArgs unseenVars as ps (ds0.vm, false)
    let ret' := match ds0.ret?, ds0.st.rets.getD g none with
      | none, some rsh => if isConcreteDemand rsh then some rsh else none
      | cur, _ => cur
    { ds0 with vm := vm1, ret? := ret', changed := ds0.changed || c1 || (ret' != ds0.ret?) }
  | .trap, ds0 => ds0

private def demandUnseenAltsMut (cxBase : PolyCxBase) (uniq : Std.HashMap IxCC.Src.CId Shape)
    (allowFieldWrite allowMaterialize : Bool) (unseenFields : Std.HashSet (Nat × Nat × Nat))
    (constructedCids : Std.HashSet IxCC.Src.CId) (unseenVars : Std.HashSet Var)
    (f : FunId) (jps : IxCC.Src.NatMap (List Var)) :
    List Alt → DemandState → DemandState
  | [], ds => ds
  | .mk _ b :: rest, ds =>
    demandUnseenAltsMut cxBase uniq allowFieldWrite allowMaterialize unseenFields constructedCids
      unseenVars f jps rest
        (demandUnseenCodeMut cxBase uniq allowFieldWrite allowMaterialize unseenFields
          constructedCids unseenVars f jps b ds)

private def demandUnseenOptMut (cxBase : PolyCxBase) (uniq : Std.HashMap IxCC.Src.CId Shape)
    (allowFieldWrite allowMaterialize : Bool) (unseenFields : Std.HashSet (Nat × Nat × Nat))
    (constructedCids : Std.HashSet IxCC.Src.CId) (unseenVars : Std.HashSet Var)
    (f : FunId) (jps : IxCC.Src.NatMap (List Var)) :
    Option Code → DemandState → DemandState
  | none, ds => ds
  | some c, ds =>
    demandUnseenCodeMut cxBase uniq allowFieldWrite allowMaterialize unseenFields constructedCids
      unseenVars f jps c ds

end

private def syncUnseenParamsFromVm (f : FunId) (unseenParams : Std.HashSet (FunId × Nat))
    (vm : IxCC.Src.NatMap Shape) (idx : Nat) :
    List Var → List (Option Shape) → List (Option Shape) × Bool
  | x :: xs, cur :: rest =>
    let (rest', chRest) := syncUnseenParamsFromVm f unseenParams vm (idx + 1) xs rest
    if !unseenParams.contains (f, idx) then (cur :: rest', chRest)
    else
      match vm.get? x, cur with
      | some s, some s0 =>
        if isConcreteDemand s && s != s0 then (some s :: rest', true) else (cur :: rest', chRest)
      | some s, none =>
        if isConcreteDemand s then (some s :: rest', true) else (cur :: rest', chRest)
      | none, _ => (cur :: rest', chRest)
  | _, rest => (rest, false)

private def collectUnseenSnapshot (funs : List MutFunInfo) (st : PolySt) :
    Std.HashSet (Nat × Nat × Nat) × Std.HashSet (FunId × Nat) ×
      Std.HashMap FunId (Std.HashSet Var) := Id.run do
  let mut unseenFields : Std.HashSet (Nat × Nat × Nat) := {}
  for d in [:st.fields.size] do
    if hd : d < st.fields.size then
      let ctors := st.fields[d]
      for ci in [:ctors.size] do
        if hci : ci < ctors.size then
          let fl := ctors[ci]
          for fi in [:fl.size] do
            if hfi : fi < fl.size then
              if fl[fi].isNone then
                unseenFields := unseenFields.insert (d, ci, fi)
  let mut unseenParams : Std.HashSet (FunId × Nat) := {}
  let mut unseenVarsMap : Std.HashMap FunId (Std.HashSet Var) := {}
  for fi in funs do
    let ps := st.params.getD fi.f []
    for (p?, idx) in ps.zipIdx do
      if p?.isNone then
        unseenParams := unseenParams.insert (fi.f, idx)
    let vm := st.vars.getD fi.f .leaf
    let mut uvs : Std.HashSet Var := {}
    for v in [:fi.fd.vars] do
      if (vm.get? v).isNone then
        uvs := uvs.insert v
    unseenVarsMap := unseenVarsMap.insert fi.f uvs
  return (unseenFields, unseenParams, unseenVarsMap)

private def demandUnseenLoopMut (cxBase : PolyCxBase) (uniq : Std.HashMap IxCC.Src.CId Shape)
    (allowFieldWrite allowMaterialize : Bool) (unseenFields : Std.HashSet (Nat × Nat × Nat))
    (unseenParams : Std.HashSet (FunId × Nat))
    (unseenVarsMap : Std.HashMap FunId (Std.HashSet Var))
    (constructedCids : Std.HashSet IxCC.Src.CId)
    (funs : List MutFunInfo) : Nat → PolySt → PolyCxBase × PolySt
  | 0, st => (cxBase, st)
  | fuel + 1, st0 => Id.run do
    let mut st := st0
    let mut datasArr := cxBase.datasArr
    let mut listDecls := cxBase.listDecls
    let mut anyCh := false
    for fi in funs do
      let vm0 := st.vars.getD fi.f .leaf
      let uvs := unseenVarsMap[fi.f]?.getD {}
      let ds := demandUnseenCodeMut { cxBase with datasArr, listDecls } uniq allowFieldWrite
        allowMaterialize unseenFields constructedCids uvs fi.f .leaf fi.fd.body
        { vm := vm0, st, datasArr, listDecls, ret? := st.rets.getD fi.f none, changed := false }
      let (vm1, cJp) := syncDupJpOccs true fi.jpOccs ds.vm
      st := ds.st
      datasArr := ds.datasArr
      listDecls := ds.listDecls
      if ds.changed || cJp then
        if hf : fi.f < st.vars.size then
          st := { st with vars := st.vars.set fi.f vm1 }
        anyCh := true
      if hf : fi.f < st.params.size then
        let (ps', cPs) := syncUnseenParamsFromVm fi.f unseenParams vm1 0
          (fi.fd.params.map (·.1)) st.params[fi.f]
        if cPs then
          st := { st with params := st.params.set fi.f ps' }
          anyCh := true
      if hf : fi.f < st.rets.size then
        if st.rets[fi.f].isNone then
          if let some r := ds.ret? then
            if isConcreteDemand r then
              st := { st with rets := st.rets.set fi.f (some r) }
              anyCh := true
    let cxNext : PolyCxBase := { cxBase with datasArr, listDecls }
    if anyCh then
      let stFwd := polyStabilizeMut cxNext funs 16 st
      demandUnseenLoopMut cxNext uniq allowFieldWrite allowMaterialize unseenFields unseenParams
        unseenVarsMap constructedCids funs fuel stFwd
    else (cxNext, st)

private def polyInitialMut (P : Program) (cfg : Config) (datas : List Group)
    (funs : List MutFunInfo) : PolySt := Id.run do
  let maxFid := funs.foldl (fun m fi => max m (fi.f + 1)) P.size
  let vars : Array (IxCC.Src.NatMap Shape) := Array.replicate maxFid .leaf
  let mut params : Array (List (Option Shape)) := Array.replicate maxFid []
  for fi in funs do
    if hf : fi.f < params.size then
      let initShape := if P.exports.contains fi.f then some cfg.rootParam else none
      params := params.set fi.f (List.replicate fi.fd.params.length initShape)
  let rets : Array (Option Shape) := Array.replicate maxFid none
  let fields : Array (Array (Array (Option Shape))) :=
    datas.toArray.map fun g =>
      g.ctors.toArray.map fun e => Array.replicate e.2 none
  return { vars, params, rets, fields, changed := false }

/-! ## 6. Backward Propagation for Polymorphic `Array.empty` & Element-Bound Raising -/

/-- Raise `y`'s array shape in `vm` when `expected` has a strictly wider (or concrete vs
`emptyElem`) element shape. Preserves `y`'s static length `n`. -/
private def pushBackArrArg (vm : IxCC.Src.NatMap Shape) (a : Arg) (expected : Shape) :
    IxCC.Src.NatMap Shape × Bool :=
  match a, expected with
  | .var y, .arr e' _ =>
    if e' == emptyElem then (vm, false)
    else
      match vm.get? y with
      | some (.arr e n) =>
        if e == emptyElem then (vm.insert y (.arr e' n), true)
        else if e.le e' && !e'.le e then (vm.insert y (.arr e' n), true)
        else (vm, false)
      | _ => (vm, false)
  | _, _ => (vm, false)

private def pushBackArrArgs :
    List Arg → List Shape → IxCC.Src.NatMap Shape × Bool → IxCC.Src.NatMap Shape × Bool
  | a :: as, s :: ss, (vm, ch) =>
    let (vm', c) := pushBackArrArg vm a s
    pushBackArrArgs as ss (vm', ch || c)
  | _, _, acc => acc

private structure BackpropState where
  vm : IxCC.Src.NatMap Shape
  st : PolySt
  changed : Bool

private def raiseEmptyRet (st : PolySt) (g : FunId) (expected : Shape) : PolySt × Bool :=
  match expected with
  | .arr e' _ =>
    if e' == emptyElem then (st, false)
    else if hg : g < st.rets.size then
      match st.rets[g] with
      | some (.arr e n) =>
        if e == emptyElem then
          ({ st with rets := st.rets.set g (some (.arr e' n)), changed := true }, true)
        else (st, false)
      | _ => (st, false)
    else (st, false)
  | _ => (st, false)

private def raiseEmptyListElem (cxBase : PolyCxBase) (st : PolySt) (d : Nat) (e' : Shape) :
    PolySt × Bool :=
  if e' == emptyElem then (st, false)
  else
    match cxBase.listDecls[d]? with
    | some (_, consCi) =>
      if hd : d < st.fields.size then
        let ctors := st.fields[d]
        if hci : consCi < ctors.size then
          let fl := ctors[consCi]
          if h0 : 0 < fl.size then
            match fl[0] with
            | none | some (.inter .any .any) =>
              let fl1 := fl.set 0 (some e')
              let fl2 := if h1 : 1 < fl1.size then
                  match fl1[1] with
                  | none => fl1.set 1 (some (.data d))
                  | some _ => fl1
                else fl1
              let ctors' := ctors.set consCi fl2
              ({ st with fields := st.fields.set d ctors', changed := true }, true)
            | _ => (st, false)
          else (st, false)
        else (st, false)
      else (st, false)
    | none => (st, false)

mutual

private def backpropCodeMut (cxBase : PolyCxBase) (f : FunId)
    (jps : IxCC.Src.NatMap (List Var)) : Code → BackpropState → BackpropState
  | .bind x r k, bs0 =>
    let sx := bs0.vm.getD x .any
    let bs1 : BackpropState :=
      match r with
      | .arg a =>
        let (vm', c) := pushBackArrArg bs0.vm a sx
        { bs0 with vm := vm', changed := bs0.changed || c }
      | .ctor c as =>
        match sx with
        | .data d =>
          match (cxBase.datasArr[d]?).bind fun g => keyIndex c.key g.ctors 0 with
          | some ci =>
            match bs0.st.fields[d]?.bind (·[ci]?) with
            | some fl =>
              let expFl := fl.toList.map (·.getD .any)
              let (vm', c) := pushBackArrArgs as expFl (bs0.vm, false)
              { bs0 with vm := vm', changed := bs0.changed || c }
            | none => bs0
          | none => bs0
        | _ => bs0
      | .prim (.arr .push) [a, _]
      | .prim (.arr .set) [a, _, _]
      | .prim (.arr .pop) [a]
      | .prim (.arr .extract) [a, _, _] =>
        let (vm', c) := pushBackArrArg bs0.vm a sx
        { bs0 with vm := vm', changed := bs0.changed || c }
      | .prim (.arr .append) [a, b]
      | .prim (.arr .copySlice) [a, _, b, _, _] =>
        let (v1, c1) := pushBackArrArg bs0.vm a sx
        let (v2, c2) := pushBackArrArg v1 b sx
        { bs0 with vm := v2, changed := bs0.changed || c1 || c2 }
      | .prim (.arr .ofList) [a] =>
        match argShape? bs0.vm a, sx with
        | some (.data d), .arr e' _ =>
          let (st', c) := raiseEmptyListElem cxBase bs0.st d e'
          { bs0 with st := st', changed := bs0.changed || c }
        | _, _ => bs0
      | .call g as =>
        let ps := (bs0.st.params.getD g []).map (·.getD .any)
        let (vm', c1) := pushBackArrArgs as ps (bs0.vm, false)
        let (st', c2) := raiseEmptyRet bs0.st g sx
        { vm := vm', st := st', changed := bs0.changed || c1 || c2 }
      | _ => bs0
    backpropCodeMut cxBase f jps k bs1
  | .jp j ps isRec b k, bs0 =>
    let jpsK := jps.insert j ps
    let jpsB := if isRec then jpsK else jps
    backpropCodeMut cxBase f jpsK k (backpropCodeMut cxBase f jpsB b bs0)
  | .jmp j as, bs0 =>
    let ps := (jps.getD j []).map fun p => bs0.vm.getD p .any
    let (vm', c) := pushBackArrArgs as ps (bs0.vm, false)
    { bs0 with vm := vm', changed := bs0.changed || c }
  | .case _ alts d, bs0 =>
    backpropOptMut cxBase f jps d (backpropAltsMut cxBase f jps alts bs0)
  | .ret a, bs0 =>
    let retS := (bs0.st.rets.getD f none).getD .any
    let (vm', c) := pushBackArrArg bs0.vm a retS
    { bs0 with vm := vm', changed := bs0.changed || c }
  | .tcall g as, bs0 =>
    let ps := (bs0.st.params.getD g []).map (·.getD .any)
    let (vm', c1) := pushBackArrArgs as ps (bs0.vm, false)
    let retS := (bs0.st.rets.getD f none).getD .any
    let (st', c2) := raiseEmptyRet bs0.st g retS
    { vm := vm', st := st', changed := bs0.changed || c1 || c2 }
  | .trap, bs0 => bs0

private def backpropAltsMut (cxBase : PolyCxBase) (f : FunId)
    (jps : IxCC.Src.NatMap (List Var)) : List Alt → BackpropState → BackpropState
  | [], bs => bs
  | .mk _ b :: rest, bs =>
    backpropAltsMut cxBase f jps rest (backpropCodeMut cxBase f jps b bs)

private def backpropOptMut (cxBase : PolyCxBase) (f : FunId)
    (jps : IxCC.Src.NatMap (List Var)) : Option Code → BackpropState → BackpropState
  | none, bs => bs
  | some c, bs => backpropCodeMut cxBase f jps c bs

end

private def syncParamsFromVm (vm : IxCC.Src.NatMap Shape) :
    List Var → List (Option Shape) → List (Option Shape) × Bool
  | x :: xs, cur :: rest =>
    let (rest', chRest) := syncParamsFromVm vm xs rest
    match vm.get? x, cur with
    | some s, some s0 =>
      if s != s0 then (some s :: rest', true) else (cur :: rest', chRest)
    | some s, none => (some s :: rest', true)
    | none, _ => (cur :: rest', chRest)
  | _, rest => (rest, false)

private def backpropLoopMut (cxBase : PolyCxBase) (funs : List MutFunInfo) :
    Nat → PolySt → PolySt
  | 0, st => st
  | fuel + 1, st0 => Id.run do
    let mut st := st0
    let mut anyCh := false
    for fi in funs do
      let vm0 := st.vars.getD fi.f .leaf
      let bs := backpropCodeMut cxBase fi.f .leaf fi.fd.body { vm := vm0, st, changed := false }
      let (vm1, cJp) := syncDupJpOccs true fi.jpOccs bs.vm
      st := bs.st
      if bs.changed || cJp then
        if hf : fi.f < st.vars.size then
          st := { st with vars := st.vars.set fi.f vm1 }
        anyCh := true
      if hf : fi.f < st.params.size then
        let (ps', cPs) := syncParamsFromVm vm1 (fi.fd.params.map (·.1)) st.params[fi.f]
        if cPs then
          st := { st with params := st.params.set fi.f ps' }
          anyCh := true
    if anyCh then backpropLoopMut cxBase funs fuel st else st

/-- 3-phase inference for reachable (`liveFuns`) functions:
1. Forward-only fixpoint + array-empty backprop (leaves unconstructed constructor fields as
   `none` so dead `case` arms never poison live functions or `DataDecl`s).
2. Demand-driven inference for unseen constructor fields & dead-branch-only functions
   (propagating consumer demands from `call`, `ctor`, `case`, `proj`, `prim`, `ret`
   interleaved with forward stabilization).
3. Final fill of any remaining genuinely unconstrained slots + array backprop + stabilization. -/
private def polyInferLiveMut (P : Program) (cfg : Config)
    (enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey))
    (cxBase : PolyCxBase) (liveFuns : List MutFunInfo) (stInit : PolySt)
    (allowMaterialize : Bool := true) : PolyCxBase × PolySt :=
  let stA1 := polyForwardOnlyMut cxBase cfg liveFuns cfg.rounds 0 stInit
  let stA2 := backpropLoopMut cxBase liveFuns 16 stA1
  let stA3 := polyForwardOnlyMut cxBase cfg liveFuns 64 cfg.widenAfter stA2
  let (unseenFields, unseenParams, unseenVarsMap) := collectUnseenSnapshot liveFuns stA3
  let uniq := buildUniqueCtorShape P enums cxBase.datasArr
  let constructedCids := collectConstructedCids liveFuns
  let (cxB, stB1) := demandUnseenLoopMut cxBase uniq true allowMaterialize unseenFields unseenParams
    unseenVarsMap constructedCids liveFuns 24 stA3
  let stB2 := backpropLoopMut cxB liveFuns 16 stB1
  let stB3 := polyForwardOnlyMut cxB cfg liveFuns 64 cfg.widenAfter stB2
  let stC1 := polyLoopMut cxB cfg liveFuns cfg.rounds cfg.widenAfter stB3
  let stC2 := backpropLoopMut cxB liveFuns 16 stC1
  (cxB, polyStabilizeMut cxB liveFuns 64 stC2)

/-- Demand-driven + forward inference for unreachable (`deadFuns`) functions with all live
`DataDecl` fields and live function signatures strictly frozen read-only. -/
private def inferDeadFunsMut (P : Program) (cfg : Config)
    (enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey))
    (cxBase : PolyCxBase) (liveFuns deadFuns : List MutFunInfo) (stLive : PolySt) : PolySt :=
  if deadFuns.isEmpty then stLive
  else
    let frozenFuns : Std.HashSet FunId := liveFuns.foldl (init := {}) fun s fi => s.insert fi.f
    let cxDead : PolyCxBase := { cxBase with frozenFields := true, frozenFuns }
    let (_, unseenParams, unseenVarsMap) := collectUnseenSnapshot deadFuns stLive
    let uniq := buildUniqueCtorShape P enums cxBase.datasArr
    let (_, stD1) := demandUnseenLoopMut cxDead uniq false false {} unseenParams unseenVarsMap {}
      deadFuns 16 stLive
    let stD2 := polyLoopMut cxDead cfg deadFuns 64 cfg.widenAfter stD1
    let stD3 := backpropLoopMut cxDead deadFuns 12 stD2
    polyStabilizeMut cxDead deadFuns 32 stD3

/-- Replace unresolved `emptyElem` sentinels with `.any` before emitting `ShapeCert`. -/
private def cleanMutShape : Shape → Shape
  | .inter .any .any => .any
  | .arr e n => .arr (cleanMutShape e) n
  | .fn a b => .fn (cleanMutShape a) (cleanMutShape b)
  | .inter a b => .inter (cleanMutShape a) (cleanMutShape b)
  | σ => σ

private def polyCertOfMut (enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey))
    (datas : List Group) (listDecls : Std.HashMap Nat (Nat × Nat))
    (funs : List MutFunInfo) (st : PolySt) : ShapeCert :=
  let funs' := funs.foldl (init := (.leaf : IxCC.Src.NatMap FunShapes)) fun m fi =>
    let vm0 := st.vars.getD fi.f .leaf
    let ps := st.params.getD fi.f []
    let vm1 := ((fi.fd.params.map (·.1)).zip ps).foldl (init := vm0) fun m e =>
      m.insert e.1 (cleanMutShape (e.2.getD .any))
    let (vm2, _) := syncDupJpOccs true fi.jpOccs vm1
    let vars := vm2.toList.foldl (init := (.leaf : IxCC.Src.NatMap Shape)) fun m e =>
      let s := cleanMutShape e.2
      if s == .any then m else m.insert e.1 s
    let joins := fi.jpOccs.foldl (init := (.leaf : IxCC.Src.NatMap (List Shape))) fun m (j, occs) =>
      match occs with
      | ps0 :: _ => m.insert j (ps0.map fun p => vars.getD p .any)
      | [] => m
    m.insert fi.f
      { params := (fi.fd.params.map (·.1)).map fun x => vars.getD x .any
        ret := cleanMutShape (((st.rets[fi.f]?).getD none).getD .any)
        vars, joins }
  let datas' := (datas.zip st.fields.toList).zipIdx.map fun ((g, fls), d) =>
    let listConsCi? := (listDecls[d]?).map (·.2)
    { ind := g.ind, params := []
      ctors := (g.ctors.zip fls.toList).zipIdx.map fun ((c, fl), ci) =>
        let isListCons := listConsCi? == some ci
        let flClean := fl.toList.zipIdx.map fun (o, fi) =>
          match o with
          | some s => cleanMutShape s
          | none => if isListCons && fi == 1 then .data d else .any
        (c.1, flClean)
      struct := g.ctors.length == 1 }
  { funs := funs', datas := datas', enums }

private def buildSrcKindMapMut (enums : List (IxCC.Src.CId × List IxCC.Key.CtorKey))
    (datas : List Group) (limitDatas : Nat) :
    Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind := Id.run do
  let mut m : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind := {}
  for (ind, ks) in enums do
    for k in ks do
      if let .src cid := k then
        m := m.insert cid (.enum ind)
  for (g, d) in (datas.take limitDatas).zipIdx do
    for ((k, _), ci) in g.ctors.zipIdx do
      if let .src cid := k then
        m := m.insert cid (.data d ci)
  return m

/-! ## 7. Pure-FIR Self-Recursion, Polymorphism & Poly-Parameter Quarantine -/

private def dataHasAnyField (D : DataDecl IxCC.Key.CtorKey) : Bool :=
  D.ctors.any fun (_, fl) => fl.any (· == .any)

private def ctorOrigOf (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat)) :
    IxCC.Key.CtorKey → Option (Nat × Nat)
  | .src cid => ctorOrigMap[cid]?
  | _ => none

mutual

/-- Detect self-recursive fields `(origD, ci, fi)` purely from `F`: whenever `y := proj z c fi`
(where `z` aliases a parameter `pidx` of `f` or a recursive `jp` parameter `pidx`) flows
into a self-recursive `call f`/`tcall f` (or recursive `jmp j`) at the same parameter index
`pidx`, `(origD, ci, fi)` is structurally self-recursive. -/
private def detectSelfRecCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (f : FunId)
    (aliasParam : Std.HashMap Var (Nat × Nat)) -- var ↦ (scopeId, pidx) where scopeId=0 is fun
    (projFrom : Std.HashMap Var (Nat × Nat × Nat × Nat × Nat)) -- var ↦ (scopeId, pidx, origD, ci, fi)
    (recJps : Std.HashMap JoinId Nat) :
    Code → Std.HashSet (Nat × Nat × Nat) → Std.HashSet (Nat × Nat × Nat)
  | .bind x r k, acc0 =>
    let (ap1, pf1, acc1) :=
      match r with
      | .arg (.var z) =>
        let ap' := match aliasParam[z]? with | some v => aliasParam.insert x v | none => aliasParam
        let pf' := match projFrom[z]? with | some v => projFrom.insert x v | none => projFrom
        (ap', pf', acc0)
      | .proj z c fi =>
        let pf' :=
          match ctorOrigOf ctorOrigMap c, aliasParam[z]? with
          | some (origD, ci), some (sc, pidx) => projFrom.insert x (sc, pidx, origD, ci, fi)
          | _, _ =>
            match ctorOrigOf ctorOrigMap c, projFrom[z]? with
            | some (origD, ci), some (sc, pidx, origD0, _, _) =>
              if origD == origD0 then projFrom.insert x (sc, pidx, origD, ci, fi) else projFrom
            | _, _ => projFrom
        (aliasParam, pf', acc0)
      | .call g as =>
        let acc' :=
          if g == f then
            as.zipIdx.foldl (init := acc0) fun s (a, idx) =>
              match a with
              | .var z =>
                match projFrom[z]? with
                | some (0, pidx, origD, ci, fi) =>
                  if pidx == idx then s.insert (origD, ci, fi) else s
                | _ => s
              | _ => s
          else acc0
        (aliasParam, projFrom, acc')
      | _ => (aliasParam, projFrom, acc0)
    detectSelfRecCode ctorOrigMap f ap1 pf1 recJps k acc1
  | .jp j ps isRec b k, acc0 =>
    let accK := detectSelfRecCode ctorOrigMap f aliasParam projFrom recJps k acc0
    if isRec then
      let sc := j + 1
      let apB := ps.zipIdx.foldl (init := aliasParam) fun m (p, idx) => m.insert p (sc, idx)
      detectSelfRecCode ctorOrigMap f apB projFrom (recJps.insert j sc) b accK
    else
      detectSelfRecCode ctorOrigMap f aliasParam projFrom recJps b accK
  | .jmp j as, acc0 =>
    match recJps[j]? with
    | some sc =>
      as.zipIdx.foldl (init := acc0) fun s (a, idx) =>
        match a with
        | .var z =>
          match projFrom[z]? with
          | some (sc', pidx, origD, ci, fi) =>
            if sc' == sc && pidx == idx then s.insert (origD, ci, fi) else s
          | _ => s
        | _ => s
    | none => acc0
  | .tcall g as, acc0 =>
    if g == f then
      as.zipIdx.foldl (init := acc0) fun s (a, idx) =>
        match a with
        | .var z =>
          match projFrom[z]? with
          | some (0, pidx, origD, ci, fi) =>
            if pidx == idx then s.insert (origD, ci, fi) else s
          | _ => s
        | _ => s
    else acc0
  | .case _ alts d, acc0 =>
    detectSelfRecOpt ctorOrigMap f aliasParam projFrom recJps d
      (detectSelfRecAlts ctorOrigMap f aliasParam projFrom recJps alts acc0)
  | _, acc0 => acc0

private def detectSelfRecAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (f : FunId)
    (aliasParam : Std.HashMap Var (Nat × Nat))
    (projFrom : Std.HashMap Var (Nat × Nat × Nat × Nat × Nat))
    (recJps : Std.HashMap JoinId Nat) :
    List Alt → Std.HashSet (Nat × Nat × Nat) → Std.HashSet (Nat × Nat × Nat)
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    detectSelfRecAlts ctorOrigMap f aliasParam projFrom recJps rest
      (detectSelfRecCode ctorOrigMap f aliasParam projFrom recJps b acc)

private def detectSelfRecOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (f : FunId)
    (aliasParam : Std.HashMap Var (Nat × Nat))
    (projFrom : Std.HashMap Var (Nat × Nat × Nat × Nat × Nat))
    (recJps : Std.HashMap JoinId Nat) :
    Option Code → Std.HashSet (Nat × Nat × Nat) → Std.HashSet (Nat × Nat × Nat)
  | none, acc => acc
  | some c, acc => detectSelfRecCode ctorOrigMap f aliasParam projFrom recJps c acc

end

private def detectSelfRecFieldsFir (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (funs : List MutFunInfo) : Std.HashSet (Nat × Nat × Nat) := Id.run do
  let mut out : Std.HashSet (Nat × Nat × Nat) := {}
  for fi in funs do
    let mut ap : Std.HashMap Var (Nat × Nat) := {}
    for ((p, _), idx) in fi.fd.params.zipIdx do
      ap := ap.insert p (0, idx)
    out := detectSelfRecCode ctorOrigMap fi.f ap {} {} fi.fd.body out
  return out

/-- Coarse shape tag used to detect heterogeneous constructor fields and polymorphic
function parameters purely from `F` and `cert0`. -/
private inductive CoarseShape where
  | nat
  | irr
  | enum (ind : IxCC.Src.CId)
  | data (d : Nat)
  | arr (elem : Option CoarseShape)
  | fn
  deriving BEq, Hashable

private def coarseOfShape : Shape → Option CoarseShape
  | .any | .inter _ _ => none
  | .irr => some .irr
  | .nat | .natLt _ | .word _ => some .nat
  | .enum ind => some (.enum ind)
  | .data d => some (.data d)
  | .fn _ _ => some .fn
  | .arr e _ => some (.arr (coarseOfShape e))

mutual

/-- Collect per-`(origD, ci, fi)` concrete non-`any` argument coarse shapes seen at `.ctor`
sites in `cert0` to identify genuinely polymorphic containers purely from `F`. -/
private def scanHeteroFieldsCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (fsh : FunShapes) :
    Code → Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool) →
      Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool)
  | .bind _ (.ctor c as) k, acc0 =>
    let acc1 :=
      match ctorOrigOf ctorOrigMap c.key with
      | some (origD, ci) =>
        as.zipIdx.foldl (init := acc0) fun m (a, fi) =>
          let cs? := coarseOfShape (IxCC.Fir.Shape.argShape fsh a)
          match cs? with
          | none => m
          | some cs =>
            let key := (origD, ci, fi)
            match m[key]? with
            | none => m.insert key (some cs, false)
            | some (some prev, hetero) =>
              if hetero || prev == cs then m
              else m.insert key (some prev, true)
            | some (none, hetero) => m.insert key (some cs, hetero)
      | none => acc0
    scanHeteroFieldsCode ctorOrigMap fsh k acc1
  | .bind _ _ k, acc => scanHeteroFieldsCode ctorOrigMap fsh k acc
  | .jp _ _ _ b k, acc =>
    scanHeteroFieldsCode ctorOrigMap fsh k (scanHeteroFieldsCode ctorOrigMap fsh b acc)
  | .case _ alts d, acc =>
    scanHeteroFieldsOpt ctorOrigMap fsh d (scanHeteroFieldsAlts ctorOrigMap fsh alts acc)
  | _, acc => acc

private def scanHeteroFieldsAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (fsh : FunShapes) :
    List Alt → Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool) →
      Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool)
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    scanHeteroFieldsAlts ctorOrigMap fsh rest (scanHeteroFieldsCode ctorOrigMap fsh b acc)

private def scanHeteroFieldsOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (fsh : FunShapes) :
    Option Code → Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool) →
      Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool)
  | none, acc => acc
  | some c, acc => scanHeteroFieldsCode ctorOrigMap fsh c acc

end

private def dataRefsAnyPolluted (polluted : Std.HashSet Nat)
    (D : DataDecl IxCC.Key.CtorKey) : Bool :=
  D.ctors.any fun (_, fl) =>
    fl.any fun s =>
      match s with
      | .data d' => polluted.contains d'
      | .arr (.data d') _ => polluted.contains d'
      | _ => false

/-- Identify genuinely polymorphic `DataDecl`s purely from `F` and `cert0`:
1. `List` (if it has an `.any` field in `cert0`).
2. Any `DataDecl` whose constructor sites pass ≥ 2 incompatible coarse shapes to the same
   field (e.g. `Option`, `Prod`, `SilentM`, `KeyNode`, `RoleTrie`, `AddrTrie`).
3. Transitive closure over compact container structs/inductives (`≤ 4` ctors, max arity
   `≤ 4`) that hold a polluted `DataDecl` and are themselves passed/constructed at ≥ 2
   distinct places (e.g. `KeyTrie` wrapping `RoleTrie` + `AddrTrie`). -/
private def inferPollutedDatasFir (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat)) (cert0 : ShapeCert)
    (funs : List MutFunInfo) : Std.HashSet Nat := Id.run do
  let mut fieldSeen : Std.HashMap (Nat × Nat × Nat) (Option CoarseShape × Bool) := {}
  for fi in funs do
    fieldSeen := scanHeteroFieldsCode ctorOrigMap (cert0.fn fi.f) fi.fd.body fieldSeen
  let mut polluted : Std.HashSet Nat := {}
  if let some (listD, _, _) := listOrig? then
    if let some D := cert0.data? listD then
      if dataHasAnyField D then
        polluted := polluted.insert listD
  for ((origD, _, _), (_, hetero)) in fieldSeen.toList do
    if hetero then
      if let some D := cert0.data? origD then
        if dataHasAnyField D then
          polluted := polluted.insert origD
  for _ in [0:12] do
    let mut added := false
    for (D, d) in cert0.datas.zipIdx do
      if !polluted.contains d && dataRefsAnyPolluted polluted D then
        let smallContainer :=
          D.ctors.length ≤ 4 && D.ctors.all fun (_, fl) => fl.length ≤ 4
        if smallContainer then
          polluted := polluted.insert d
          added := true
    if !added then break
  return polluted

/-! ### Polymorphic Parameter Quarantine (Pre-Steensgaard Intra-Procedural Fingerprint) -/

private structure LocalSlotState where
  uf : UF := {}
  vars : Std.HashMap Var Nat := {}

private def LocalSlotState.getVar (st : LocalSlotState) (x : Var) : Nat × LocalSlotState :=
  match st.vars[x]? with
  | some id => (id, st)
  | none =>
    let (id, uf') := st.uf.add
    (id, { uf := uf', vars := st.vars.insert x id })

private def LocalSlotState.unionVars (st : LocalSlotState) (x y : Var) : LocalSlotState :=
  let (i1, st1) := st.getVar x
  let (i2, st2) := st1.getVar y
  let (_, uf') := st2.uf.union i1 i2
  { st2 with uf := uf' }

private def LocalSlotState.unionChildVar (st : LocalSlotState) (owner : Var) (ck : ChildKey)
    (val : Var) : LocalSlotState :=
  let (oid, st1) := st.getVar owner
  let (cid, uf1) := st1.uf.child oid ck
  let st2 : LocalSlotState := { st1 with uf := uf1 }
  let (vid, st3) := st2.getVar val
  let (_, uf2) := st3.uf.union cid vid
  { st3 with uf := uf2 }

mutual

private def localFlowCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (jps : IxCC.Src.NatMap (List Var)) : Code → LocalSlotState → LocalSlotState
  | .bind y r k, st0 =>
    let st1 :=
      match r with
      | .arg (.var z) => st0.unionVars y z
      | .ctor c as =>
        match ctorOrigOf ctorOrigMap c.key with
        | some (origD, ci) =>
          as.zipIdx.foldl (init := st0) fun s (a, fi) =>
            match a with
            | .var z =>
              if selfRecFields.contains (origD, ci, fi) then s.unionVars y z
              else s.unionChildVar y (.field origD ci fi) z
            | _ => s
        | none => st0
      | .proj z c fi =>
        match ctorOrigOf ctorOrigMap c with
        | some (origD, ci) =>
          if selfRecFields.contains (origD, ci, fi) then st0.unionVars y z
          else st0.unionChildVar z (.field origD ci fi) y
        | none => st0
      | .prim (.arr op) as =>
        match op, as with
        | .replicate, [_, .var v] => st0.unionChildVar y .arrElem v
        | .get, [.var a, _] => st0.unionChildVar a .arrElem y
        | .set, [.var a, _, .var v] => (st0.unionVars y a).unionChildVar a .arrElem v
        | .set, [.var a, _, _] => st0.unionVars y a
        | .push, [.var a, .var v] => (st0.unionVars y a).unionChildVar a .arrElem v
        | .push, [.var a, _] => st0.unionVars y a
        | .pop, [.var a] | .extract, [.var a, _, _] => st0.unionVars y a
        | .append, [.var a, .var b] | .copySlice, [.var a, _, .var b, _, _] =>
          (st0.unionVars y a).unionVars y b
        | .ofList, [.var l] =>
          match listOrig? with
          | some (listD, _, consCi) =>
            let (idY, s1) := st0.getVar y
            let (elemY, uf1) := s1.uf.child idY .arrElem
            let s2 : LocalSlotState := { s1 with uf := uf1 }
            let (idL, s3) := s2.getVar l
            let (hdL, uf2) := s3.uf.child idL (.field listD consCi 0)
            let (_, uf3) := uf2.union elemY hdL
            { s3 with uf := uf3 }
          | none => st0
        | .toList, [.var a] =>
          match listOrig? with
          | some (listD, _, consCi) =>
            let (idA, s1) := st0.getVar a
            let (elemA, uf1) := s1.uf.child idA .arrElem
            let s2 : LocalSlotState := { s1 with uf := uf1 }
            let (idY, s3) := s2.getVar y
            let (hdY, uf2) := s3.uf.child idY (.field listD consCi 0)
            let (_, uf3) := uf2.union elemA hdY
            { s3 with uf := uf3 }
          | none => st0
        | _, _ => st0
      | _ => st0
    localFlowCode ctorOrigMap selfRecFields listOrig? jps k st1
  | .jp j ps isRec b k, st0 =>
    let jpsK := jps.insert j ps
    let jpsB := if isRec then jpsK else jps
    localFlowCode ctorOrigMap selfRecFields listOrig? jpsK k
      (localFlowCode ctorOrigMap selfRecFields listOrig? jpsB b st0)
  | .jmp j as, st0 =>
    let ps := jps.getD j []
    (ps.zip as).foldl (init := st0) fun s (p, a) =>
      match a with | .var z => s.unionVars p z | _ => s
  | .case _ alts d, st0 =>
    localFlowOpt ctorOrigMap selfRecFields listOrig? jps d
      (localFlowAlts ctorOrigMap selfRecFields listOrig? jps alts st0)
  | _, st0 => st0

private def localFlowAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (jps : IxCC.Src.NatMap (List Var)) : List Alt → LocalSlotState → LocalSlotState
  | [], st => st
  | .mk _ b :: rest, st =>
    localFlowAlts ctorOrigMap selfRecFields listOrig? jps rest
      (localFlowCode ctorOrigMap selfRecFields listOrig? jps b st)

private def localFlowOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (jps : IxCC.Src.NatMap (List Var)) : Option Code → LocalSlotState → LocalSlotState
  | none, st => st
  | some c, st => localFlowCode ctorOrigMap selfRecFields listOrig? jps c st

end

private def coarseBaseOfShape (polluted : Std.HashSet Nat) : Shape → Option CoarseShape
  | .any | .inter _ _ => none
  | .irr => some .irr
  | .nat | .natLt _ | .word _ => some .nat
  | .enum ind => some (.enum ind)
  | .data d => if polluted.contains d then none else some (.data d)
  | .fn _ _ => some .fn
  | .arr e _ =>
    match coarseBaseOfShape polluted e with
    | some ce => some (.arr (some ce))
    | none => none

private inductive ParamSlot where
  | root
  | child (ck : ChildKey)
  deriving BEq, Hashable, DecidableEq

private def recordSlotCoarse (m : Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool))
    (g idx : Nat) (slot : ParamSlot) (cs : CoarseShape) :
    Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool) :=
  let key := (g, idx, slot)
  match m[key]? with
  | none => m.insert key (cs, false)
  | some (prev, conflict) =>
    if conflict || prev == cs then m
    else m.insert key (prev, true)

mutual

private def scanCallFingerprintsCode (polluted : Std.HashSet Nat) (fsh : FunShapes)
    (uf : UF) (vars : Std.HashMap Var Nat)
    (repRootCoarse : Std.HashMap Nat CoarseShape)
    (repChildCoarse : Std.HashMap (Nat × ChildKey) CoarseShape) :
    Code → Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool) →
      Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool)
  | .bind _ (.call g as) k, acc0 =>
    let acc1 := as.zipIdx.foldl (init := acc0) fun m (a, idx) =>
      let m1 := match coarseBaseOfShape polluted (IxCC.Fir.Shape.argShape fsh a) with
        | some cs => recordSlotCoarse m g idx .root cs
        | none => m
      match a with
      | .var z =>
        match vars[z]? with
        | some id =>
          let r := (uf.find id).1
          let m2 := match repRootCoarse[r]? with
            | some cs => recordSlotCoarse m1 g idx .root cs
            | none => m1
          let csList := uf.children.getD r []
          csList.foldl (init := m2) fun m' (ck, cid) =>
            let rc := (uf.find cid).1
            match repRootCoarse[rc]? with
            | some ccs => recordSlotCoarse m' g idx (.child ck) ccs
            | none =>
              match repChildCoarse[(r, ck)]? with
              | some ccs => recordSlotCoarse m' g idx (.child ck) ccs
              | none => m'
        | none => m1
      | _ => m1
    scanCallFingerprintsCode polluted fsh uf vars repRootCoarse repChildCoarse k acc1
  | .bind _ _ k, acc =>
    scanCallFingerprintsCode polluted fsh uf vars repRootCoarse repChildCoarse k acc
  | .jp _ _ _ b k, acc =>
    scanCallFingerprintsCode polluted fsh uf vars repRootCoarse repChildCoarse k
      (scanCallFingerprintsCode polluted fsh uf vars repRootCoarse repChildCoarse b acc)
  | .case _ alts d, acc =>
    scanCallFingerprintsOpt polluted fsh uf vars repRootCoarse repChildCoarse d
      (scanCallFingerprintsAlts polluted fsh uf vars repRootCoarse repChildCoarse alts acc)
  | .tcall g as, acc0 =>
    as.zipIdx.foldl (init := acc0) fun m (a, idx) =>
      let m1 := match coarseBaseOfShape polluted (IxCC.Fir.Shape.argShape fsh a) with
        | some cs => recordSlotCoarse m g idx .root cs
        | none => m
      match a with
      | .var z =>
        match vars[z]? with
        | some id =>
          let r := (uf.find id).1
          let m2 := match repRootCoarse[r]? with
            | some cs => recordSlotCoarse m1 g idx .root cs
            | none => m1
          let csList := uf.children.getD r []
          csList.foldl (init := m2) fun m' (ck, cid) =>
            let rc := (uf.find cid).1
            match repRootCoarse[rc]? with
            | some ccs => recordSlotCoarse m' g idx (.child ck) ccs
            | none =>
              match repChildCoarse[(r, ck)]? with
              | some ccs => recordSlotCoarse m' g idx (.child ck) ccs
              | none => m'
        | none => m1
      | _ => m1
  | _, acc => acc

private def scanCallFingerprintsAlts (polluted : Std.HashSet Nat) (fsh : FunShapes)
    (uf : UF) (vars : Std.HashMap Var Nat)
    (repRootCoarse : Std.HashMap Nat CoarseShape)
    (repChildCoarse : Std.HashMap (Nat × ChildKey) CoarseShape) :
    List Alt → Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool) →
      Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool)
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    scanCallFingerprintsAlts polluted fsh uf vars repRootCoarse repChildCoarse rest
      (scanCallFingerprintsCode polluted fsh uf vars repRootCoarse repChildCoarse b acc)

private def scanCallFingerprintsOpt (polluted : Std.HashSet Nat) (fsh : FunShapes)
    (uf : UF) (vars : Std.HashMap Var Nat)
    (repRootCoarse : Std.HashMap Nat CoarseShape)
    (repChildCoarse : Std.HashMap (Nat × ChildKey) CoarseShape) :
    Option Code → Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool) →
      Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool)
  | none, acc => acc
  | some c, acc =>
    scanCallFingerprintsCode polluted fsh uf vars repRootCoarse repChildCoarse c acc

end

/-- Detect polymorphic function parameters `(g, idx)` (and functions whose return flows
polymorphically) that receive ≥ 2 incompatible element/root coarse shapes across call
sites, so Steensgaard skips merging callers through those polymorphic helpers. -/
private def detectPolyParams (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (cert0 : ShapeCert) (funs : List MutFunInfo) :
    Std.HashSet (FunId × Nat) × Std.HashSet FunId := Id.run do
  let mut slotMap : Std.HashMap (FunId × Nat × ParamSlot) (CoarseShape × Bool) := {}
  for fi in funs do
    let fsh := cert0.fn fi.f
    let lst := localFlowCode ctorOrigMap selfRecFields listOrig? .leaf fi.fd.body {}
    let mut uf := lst.uf
    let mut repRootCoarse : Std.HashMap Nat CoarseShape := {}
    for (v, id) in lst.vars.toList do
      let (r, uf') := uf.find id
      uf := uf'
      if let some cs := coarseBaseOfShape polluted (fsh.var v) then
        if !repRootCoarse.contains r then
          repRootCoarse := repRootCoarse.insert r cs
    let mut repChildCoarse : Std.HashMap (Nat × ChildKey) CoarseShape := {}
    for (v, id) in lst.vars.toList do
      let (r, uf') := uf.find id
      uf := uf'
      if let .arr e _ := fsh.var v then
        if let some ce := coarseBaseOfShape polluted e then
          repChildCoarse := repChildCoarse.insert (r, .arrElem) ce
    slotMap := scanCallFingerprintsCode polluted fsh uf lst.vars repRootCoarse repChildCoarse
      fi.fd.body slotMap
  let mut polyParams : Std.HashSet (FunId × Nat) := {}
  let mut polyRets : Std.HashSet FunId := {}
  for ((g, idx, _), (_, conflict)) in slotMap.toList do
    if conflict then
      polyParams := polyParams.insert (g, idx)
      -- If a function takes a polymorphic container/value and its `cert0` return is `.any`
      -- or a polluted container or an `arr`, quarantine its return merge too so callers
      -- don't cross-merge through the shared return slot.
      let gRet := (cert0.fn g).ret
      let retIsPoly := match gRet with
        | .any | .arr _ _ => true
        | .data d => polluted.contains d
        | _ => false
      if retIsPoly then
        polyRets := polyRets.insert g
  return (polyParams, polyRets)

/-! ## 8. Steensgaard Flow-Class Partitioning (Containers + Lists + Arrays) -/

private inductive SlotKey where
  | var (f : FunId) (x : Var)
  | param (f : FunId) (idx : Nat)
  | ret (f : FunId)
  | jpParam (f : FunId) (j : JoinId) (idx : Nat)
  | monoData (origD : Nat)
  | monoField (origD : Nat) (ci : Nat) (fi : Nat)
  deriving BEq, Hashable, DecidableEq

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

private def FlowState.unionChildVar (st : FlowState) (f : FunId) (ownerVar : Var)
    (ck : ChildKey) (valVar : Var) : Bool × FlowState :=
  let (oid, st1) := st.getOrAdd (.var f ownerVar)
  let (cid, uf1) := st1.uf.child oid ck
  let st2 : FlowState := { st1 with uf := uf1 }
  let (vid, st3) := st2.getOrAdd (.var f valVar)
  let (ch, uf2) := st3.uf.union cid vid
  (ch, { st3 with uf := uf2 })

private def FlowState.unionChildChild (st : FlowState) (f : FunId)
    (v1 : Var) (ck1 : ChildKey) (v2 : Var) (ck2 : ChildKey) : Bool × FlowState :=
  let (o1, st1) := st.getOrAdd (.var f v1)
  let (c1, uf1) := st1.uf.child o1 ck1
  let st2 : FlowState := { st1 with uf := uf1 }
  let (o2, st3) := st2.getOrAdd (.var f v2)
  let (c2, uf2) := st3.uf.child o2 ck2
  let (ch, uf3) := uf2.union c1 c2
  (ch, { st3 with uf := uf3 })

private def FlowState.unionChildKey (st : FlowState) (f : FunId) (ownerVar : Var)
    (ck : ChildKey) (k2 : SlotKey) : Bool × FlowState :=
  let (oid, st1) := st.getOrAdd (.var f ownerVar)
  let (cid, uf1) := st1.uf.child oid ck
  let st2 : FlowState := { st1 with uf := uf1 }
  let (id2, st3) := st2.getOrAdd k2
  let (ch, uf2) := st3.uf.union cid id2
  (ch, { st3 with uf := uf2 })

mutual

private def walkFlowCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (polyParams : Std.HashSet (FunId × Nat))
    (polyRets : Std.HashSet FunId)
    (f : FunId) : Code → FlowState → FlowState
  | .bind y r k, s0 =>
    let s := Id.run do
      let mut s := s0
      match r with
      | .arg (.var z) =>
        (_, s) := s.unionKeys (.var f y) (.var f z)
      | .call g as =>
        for (a, idx) in as.zipIdx do
          if !polyParams.contains (g, idx) then
            if let .var z := a then
              (_, s) := s.unionKeys (.var f z) (.param g idx)
        if !polyRets.contains g then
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
      | .prim (.arr op) as =>
        match op, as with
        | .set, .var a :: _
        | .push, .var a :: _
        | .pop, [.var a]
        | .extract, .var a :: _ =>
          (_, s) := s.unionKeys (.var f y) (.var f a)
        | .append, [.var a, .var b]
        | .copySlice, [.var a, _, .var b, _, _] =>
          (_, s) := s.unionKeys (.var f y) (.var f a)
          (_, s) := s.unionKeys (.var f y) (.var f b)
        | .toList, _ =>
          (_, s) := s.getOrAdd (.var f y)
        | _, _ => ()
      | _ => ()
      return s
    walkFlowCode ctorOrigMap polluted polyParams polyRets f k s
  | .jp j ps _ b k, s0 =>
    let s := Id.run do
      let mut s := s0
      for (p, idx) in ps.zipIdx do
        (_, s) := s.unionKeys (.var f p) (.jpParam f j idx)
      return s
    walkFlowCode ctorOrigMap polluted polyParams polyRets f k
      (walkFlowCode ctorOrigMap polluted polyParams polyRets f b s)
  | .jmp j as, s0 =>
    Id.run do
      let mut s := s0
      for (a, idx) in as.zipIdx do
        if let .var z := a then
          (_, s) := s.unionKeys (.var f z) (.jpParam f j idx)
      return s
  | .case _ alts dflt, s0 =>
    walkFlowOpt ctorOrigMap polluted polyParams polyRets f dflt
      (walkFlowAlts ctorOrigMap polluted polyParams polyRets f alts s0)
  | .ret (.var z), s0 =>
    (s0.unionKeys (.var f z) (.ret f)).2
  | .tcall g as, s0 =>
    Id.run do
      let mut s := s0
      for (a, idx) in as.zipIdx do
        if !polyParams.contains (g, idx) then
          if let .var z := a then
            (_, s) := s.unionKeys (.var f z) (.param g idx)
      if !polyRets.contains g then
        (_, s) := s.unionKeys (.ret f) (.ret g)
      return s
  | _, s0 => s0

private def walkFlowAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (polyParams : Std.HashSet (FunId × Nat))
    (polyRets : Std.HashSet FunId)
    (f : FunId) : List Alt → FlowState → FlowState
  | [], s => s
  | .mk _ b :: rest, s =>
    walkFlowAlts ctorOrigMap polluted polyParams polyRets f rest
      (walkFlowCode ctorOrigMap polluted polyParams polyRets f b s)

private def walkFlowOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (polyParams : Std.HashSet (FunId × Nat))
    (polyRets : Std.HashSet FunId)
    (f : FunId) : Option Code → FlowState → FlowState
  | none, s => s
  | some c, s => walkFlowCode ctorOrigMap polluted polyParams polyRets f c s

end

private def addFlowEdges (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (polyParams : Std.HashSet (FunId × Nat))
    (polyRets : Std.HashSet FunId)
    (f : FunId) (fd : IxCC.Fir.Fun) (st0 : FlowState) : FlowState := Id.run do
  let mut st := st0
  for ((p, _), idx) in fd.params.zipIdx do
    (_, st) := st.unionKeys (.var f p) (.param f idx)
  return walkFlowCode ctorOrigMap polluted polyParams polyRets f fd.body st

mutual

private def walkFieldCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (f : FunId) : Code → Bool × FlowState → Bool × FlowState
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
                  s.unionChildVar f y (.field origD ci fi) z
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
              s.unionChildVar f z (.field origD ci fi) y
            else
              s.unionKeys (.var f y) (.monoField origD ci fi)
          ch := ch || uCh
          s := s2
      | .prim (.arr op) as =>
        match op, as with
        | .replicate, [_, .var v] =>
          let (uCh, s2) := s.unionChildVar f y .arrElem v
          ch := ch || uCh; s := s2
        | .get, [.var a, _] =>
          let (uCh, s2) := s.unionChildVar f a .arrElem y
          ch := ch || uCh; s := s2
        | .set, [.var a, _, .var v] =>
          let (uCh, s2) := s.unionChildVar f a .arrElem v
          ch := ch || uCh; s := s2
        | .push, [.var a, .var v] =>
          let (uCh, s2) := s.unionChildVar f a .arrElem v
          ch := ch || uCh; s := s2
        | .ofList, [.var l] =>
          if let some (listD, _, consCi) := listOrig? then
            let (uCh, s2) :=
              if polluted.contains listD then
                s.unionChildChild f y .arrElem l (.field listD consCi 0)
              else
                s.unionChildKey f y .arrElem (.monoField listD consCi 0)
            ch := ch || uCh; s := s2
        | .toList, [.var a] =>
          if let some (listD, _, consCi) := listOrig? then
            let (uCh, s2) :=
              if polluted.contains listD then
                s.unionChildChild f a .arrElem y (.field listD consCi 0)
              else
                s.unionChildKey f a .arrElem (.monoField listD consCi 0)
            ch := ch || uCh; s := s2
        | _, _ => ()
      | _ => ()
      return (ch, s)
    walkFieldCode ctorOrigMap polluted selfRecFields listOrig? f k (ch, s)
  | .jp _ _ _ b k, acc =>
    walkFieldCode ctorOrigMap polluted selfRecFields listOrig? f k
      (walkFieldCode ctorOrigMap polluted selfRecFields listOrig? f b acc)
  | .case _ alts dflt, acc =>
    walkFieldOpt ctorOrigMap polluted selfRecFields listOrig? f dflt
      (walkFieldAlts ctorOrigMap polluted selfRecFields listOrig? f alts acc)
  | _, acc => acc

private def walkFieldAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (f : FunId) : List Alt → Bool × FlowState → Bool × FlowState
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    walkFieldAlts ctorOrigMap polluted selfRecFields listOrig? f rest
      (walkFieldCode ctorOrigMap polluted selfRecFields listOrig? f b acc)

private def walkFieldOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (f : FunId) : Option Code → Bool × FlowState → Bool × FlowState
  | none, acc => acc
  | some c, acc => walkFieldCode ctorOrigMap polluted selfRecFields listOrig? f c acc

end

private def addFieldEdges (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat)
    (selfRecFields : Std.HashSet (Nat × Nat × Nat))
    (listOrig? : Option (Nat × Nat × Nat))
    (f : FunId) (fd : IxCC.Fir.Fun) (st0 : FlowState) : Bool × FlowState :=
  walkFieldCode ctorOrigMap polluted selfRecFields listOrig? f fd.body (false, st0)

mutual

private def collectPollutedSitesCode (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (listOrig? : Option (Nat × Nat × Nat)) (f : FunId) :
    Code → Array (FunId × Var × Nat × Nat) → Array (FunId × Var × Nat × Nat)
  | .bind y (.ctor c _) k, acc =>
    let acc1 := match ctorOrigOf ctorOrigMap c.key with
      | some (origD, ci) => if polluted.contains origD then acc.push (f, y, origD, ci) else acc
      | none => acc
    collectPollutedSitesCode ctorOrigMap polluted listOrig? f k acc1
  | .bind y (.prim (.arr .toList) _) k, acc =>
    let acc1 := match listOrig? with
      | some (listD, _, consCi) =>
        if polluted.contains listD then acc.push (f, y, listD, consCi) else acc
      | none => acc
    collectPollutedSitesCode ctorOrigMap polluted listOrig? f k acc1
  | .bind _ _ k, acc => collectPollutedSitesCode ctorOrigMap polluted listOrig? f k acc
  | .jp _ _ _ b k, acc =>
    collectPollutedSitesCode ctorOrigMap polluted listOrig? f k
      (collectPollutedSitesCode ctorOrigMap polluted listOrig? f b acc)
  | .case _ alts dflt, acc =>
    collectPollutedSitesOpt ctorOrigMap polluted listOrig? f dflt
      (collectPollutedSitesAlts ctorOrigMap polluted listOrig? f alts acc)
  | _, acc => acc

private def collectPollutedSitesAlts (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (listOrig? : Option (Nat × Nat × Nat)) (f : FunId) :
    List Alt → Array (FunId × Var × Nat × Nat) → Array (FunId × Var × Nat × Nat)
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    collectPollutedSitesAlts ctorOrigMap polluted listOrig? f rest
      (collectPollutedSitesCode ctorOrigMap polluted listOrig? f b acc)

private def collectPollutedSitesOpt (ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat))
    (polluted : Std.HashSet Nat) (listOrig? : Option (Nat × Nat × Nat)) (f : FunId) :
    Option Code → Array (FunId × Var × Nat × Nat) → Array (FunId × Var × Nat × Nat)
  | none, acc => acc
  | some c, acc => collectPollutedSitesCode ctorOrigMap polluted listOrig? f c acc

end

/-! ## 9. Structural `DataDecl` Deduplication -/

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
    vars := IxCC.Src.NatMap.ofList (fs.vars.toList.map fun (v, s) => (v, remapShape f s))
    joins := IxCC.Src.NatMap.ofList (fs.joins.toList.map fun (j, ss) => (j, ss.map (remapShape f))) }

private def dedupDatasStep (cert : ShapeCert) : ShapeCert × Bool := Id.run do
  let n := cert.datas.length
  if n ≤ 1 then return (cert, false)
  let sentinel := n + 1000000
  let mut sigBuckets :
      Std.HashMap (IxCC.Src.CId × Nat × UInt64) (List (List (IxCC.Key.CtorKey × List Shape) × Nat)) := {}
  let mut newDatas : Array (DataDecl IxCC.Key.CtorKey) := #[]
  let mut oldToNew : Array Nat := Array.replicate n 0
  for (D, d) in cert.datas.zipIdx do
    let normCtors := D.ctors.map fun (k, fl) =>
      (k, fl.map (remapShape fun x => if x == d then sentinel else x))
    let bKey := (D.ind, D.ctors.length, ctorsHash normCtors)
    let bucket := sigBuckets[bKey]?.getD []
    match bucket.find? (fun p => p.1 == normCtors) with
    | some (_, idx) =>
      oldToNew := oldToNew.set! d idx
    | none =>
      let idx := newDatas.size
      sigBuckets := sigBuckets.insert bKey ((normCtors, idx) :: bucket)
      newDatas := newDatas.push D
      oldToNew := oldToNew.set! d idx
  if newDatas.size == n then return (cert, false)
  let mapFn (d : Nat) : Nat := oldToNew.getD d d
  let datas' := newDatas.toList.map fun D =>
    { D with ctors := D.ctors.map fun (k, fl) => (k, fl.map (remapShape mapFn)) }
  let funs' := IxCC.Src.NatMap.ofList
    (cert.funs.toList.map fun (fid, fs) => (fid, remapFunShapes mapFn fs))
  return ({ cert with funs := funs', datas := datas' }, true)

private def dedupDatas (cert : ShapeCert) : ShapeCert := Id.run do
  let mut cur := cert
  for _ in [0:8] do
    let (nxt, ch) := dedupDatasStep cur
    cur := nxt
    if !ch then break
  return cur

/-! ## 10. Minimal `Fir.Shape.check`-Only Settlement (Zero `flowsOkArr` Demotion) -/

private structure MutCheckWiden where
  vars : List (FunId × Var) := []
  rets : List FunId := []
  paramIdxs : List (FunId × Nat) := []
  joinIdxs : List (FunId × JoinId × Nat) := []

private def MutCheckWiden.add (a b : MutCheckWiden) : MutCheckWiden :=
  ⟨a.vars ++ b.vars, a.rets ++ b.rets, a.paramIdxs ++ b.paramIdxs, a.joinIdxs ++ b.joinIdxs⟩

private def MutCheckWiden.isEmpty (w : MutCheckWiden) : Bool :=
  w.vars.isEmpty && w.rets.isEmpty && w.paramIdxs.isEmpty && w.joinIdxs.isEmpty

private def widenBadArgIdxs (fs : FunShapes) : Nat → List Arg → List Shape → List Nat
  | _, [], _ | _, _, [] => []
  | i, a :: as, τ :: τs =>
    let rest := widenBadArgIdxs fs (i + 1) as τs
    if IxCC.Fir.Shape.argOk fs a τ then rest else i :: rest

mutual

private def widenCodeMut (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes) :
    Code → MutCheckWiden
  | .bind x (.prim op args) (.case b alts d) =>
    let dHere : MutCheckWiden :=
      if IxCC.Fir.Shape.rhsOk P cert fs (.prim op args) (fs.var x) || fs.var x == .any then {}
      else { vars := [(f, x)] }
    let dRest :=
      if b == x && P.known.boolTrue != P.known.boolFalse then
        match natBoundOfPrim op args with
        | some fact =>
          if fact.var != x then
            (widenAltsBoundMut P cert f fs fact alts).add (widenOptMut P cert f fs d)
          else (widenAltsMut P cert f fs alts).add (widenOptMut P cert f fs d)
        | none => (widenAltsMut P cert f fs alts).add (widenOptMut P cert f fs d)
      else (widenAltsMut P cert f fs alts).add (widenOptMut P cert f fs d)
    dHere.add dRest
  | .bind x r k =>
    let dHere : MutCheckWiden := match r with
      | .call g as =>
        let badPs := widenBadArgIdxs fs 0 as (cert.fn g).params
        if !badPs.isEmpty then { paramIdxs := badPs.map (g, ·) }
        else if IxCC.Fir.Shape.rhsOk P cert fs r (fs.var x) || fs.var x == .any then {}
        else { vars := [(f, x)] }
      | _ =>
        if IxCC.Fir.Shape.rhsOk P cert fs r (fs.var x) || fs.var x == .any then {}
        else { vars := [(f, x)] }
    dHere.add (widenCodeMut P cert f fs k)
  | .jp j ps _ b k =>
    let dHere : MutCheckWiden :=
      if IxCC.Fir.Shape.paramsOk fs ps (fs.join j) then {}
      else
        { vars := ps.map (f, ·)
          joinIdxs := (List.range ps.length).map fun i => (f, j, i) }
    dHere.add ((widenCodeMut P cert f fs b).add (widenCodeMut P cert f fs k))
  | .jmp j as =>
    { joinIdxs := (widenBadArgIdxs fs 0 as (fs.join j)).map fun i => (f, j, i) }
  | .case _ alts d =>
    (widenAltsMut P cert f fs alts).add (widenOptMut P cert f fs d)
  | .ret a =>
    if IxCC.Fir.Shape.argOk fs a fs.ret || fs.ret == .any then {} else { rets := [f] }
  | .tcall g as =>
    let dArgs : MutCheckWiden :=
      { paramIdxs := (widenBadArgIdxs fs 0 as (cert.fn g).params).map (g, ·) }
    if (cert.fn g).ret.le fs.ret || fs.ret == .any then dArgs
    else dArgs.add { rets := [f] }
  | .trap => {}

private def widenAltsMut (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes) :
    List Alt → MutCheckWiden
  | [] => {}
  | .mk _ b :: rest => (widenCodeMut P cert f fs b).add (widenAltsMut P cert f fs rest)

private def widenAltsBoundMut (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes)
    (fact : IxCC.Fir.Shape.NatBoundFact) : List Alt → MutCheckWiden
  | [] => {}
  | .mk key b :: rest =>
    let fs' := if fact.matchesKey P.known key then fs.refineVar fact.var fact.bound else fs
    (widenCodeMut P cert f fs' b).add (widenAltsBoundMut P cert f fs fact rest)

private def widenOptMut (P : Program) (cert : ShapeCert) (f : FunId) (fs : FunShapes) :
    Option Code → MutCheckWiden
  | none => {}
  | some c => widenCodeMut P cert f fs c

end

/-- Monotonic one-step lattice widening for `settleCheckOnly`: preserves `.arr` and `.nat`
one step before falling back to `.any`. -/
private def widenStepShape : Shape → Shape
  | .natLt _ => .nat
  | .word _ => .nat
  | .arr .any none => .any
  | .arr _ _ => .arr .any none
  | _ => .any

private def applyMutCheckWiden (funs : List MutFunInfo) (cert : ShapeCert)
    (w : MutCheckWiden) : ShapeCert :=
  let fiMap : IxCC.Src.NatMap MutFunInfo :=
    funs.foldl (init := .leaf) fun m fi => m.insert fi.f fi
  let widenVar (m : IxCC.Src.NatMap FunShapes) (f : FunId) (x : Var) : IxCC.Src.NatMap FunShapes :=
    let orig := (cert.fn f).var x
    let next := widenStepShape orig
    let fs := m.getD f {}
    if orig == .any || fs.var x == next then m
    else m.insert f { fs with vars := fs.vars.insert x next }
  let funs1 := w.vars.foldl (init := cert.funs) fun m (f, x) => widenVar m f x
  let funs2 := w.paramIdxs.foldl (init := funs1) fun m (g, i) =>
    match (fiMap.get? g).bind fun fi => fi.fd.params[i]? with
    | some p => widenVar m g p.1
    | none => m
  let funs3 := w.joinIdxs.foldl (init := funs2) fun m (f, j, i) =>
    match fiMap.get? f with
    | some fi =>
      match fi.jpOccs.find? (·.1 == j) with
      | some (_, occs) =>
        occs.foldl (init := m) fun m' ps =>
          match ps[i]? with
          | some p => widenVar m' f p
          | none => m'
      | none => m
    | none => m
  let funs4 := w.rets.foldl (init := funs3) fun m f =>
    let orig := (cert.fn f).ret
    let next := widenStepShape orig
    let fs := m.getD f {}
    if orig == .any || fs.ret == next then m else m.insert f { fs with ret := next }
  let funs5 := funs.foldl (init := funs4) fun m fi =>
    let fs0 := m.getD fi.f {}
    let (varsSync, _) := syncDupJpOccs true fi.jpOccs fs0.vars
    let fs := { fs0 with vars := varsSync }
    let params := (fi.fd.params.map (·.1)).map fun x => fs.var x
    let joins := fi.jpOccs.foldl (init := (.leaf : IxCC.Src.NatMap (List Shape))) fun jm (j, occs) =>
      match occs with
      | ps0 :: _ => jm.insert j (ps0.map fun p => fs.var p)
      | [] => jm
    m.insert fi.f { fs with params, joins }
  { cert with funs := funs5 }

private def settleCheckOnly (P : Program) (funs : List MutFunInfo) :
    Nat → ShapeCert → ShapeCert
  | 0, cert => cert
  | fuel + 1, cert =>
    if IxCC.Fir.Shape.check P cert then cert
    else
      let w := P.funs.toList.foldl (init := ({} : MutCheckWiden)) fun acc (f, fd) =>
        acc.add (widenCodeMut P cert f (cert.fn f) fd.body)
      if w.isEmpty then cert
      else settleCheckOnly P funs fuel (applyMutCheckWiden funs cert w)

/-! ## 11. Diagnostic Summary & Main Proposal Pipeline -/

private def formatMutDiag (P : Program) (cert : ShapeCert)
    (cert0Datas pollutedCnt polyParamCnt maxClass polyGroups : Nat)
    (outcome : String) (whyFail? : Option String) : String := Id.run do
  let mut totalVars := 0
  let mut anyVars := 0
  let mut arrTyped := 0
  let mut arrAny := 0
  let mut totalParams := 0
  let mut anyParams := 0
  for (f, fd) in P.funList do
    let fs := cert.fn f
    for s in fs.params do
      totalParams := totalParams + 1
      if s == .any then anyParams := anyParams + 1
    for v in [:fd.vars] do
      totalVars := totalVars + 1
      match fs.var v with
      | .any => anyVars := anyVars + 1
      | .arr .any _ => arrAny := arrAny + 1
      | .arr _ _ => arrTyped := arrTyped + 1
      | _ => pure ()
  let whyStr := match whyFail? with
    | some w => s!", whyFail={w}"
    | none => ""
  return s!"outcome={outcome}, cert0Datas={cert0Datas}, polluted={pollutedCnt}, \
    polyParams={polyParamCnt}, maxClass={maxClass}, polyGroups={polyGroups}, \
    finalDatas={cert.datas.length}, enums={cert.enums.length}, \
    anyVars={anyVars}/{totalVars}, anyParams={anyParams}/{totalParams}, \
    arrTyped={arrTyped}, arrAny={arrAny}{whyStr}"

private def dataIsPolyWith (cfg : Config) (isPolyInd : IxCC.Src.CId → Bool)
    (D : DataDecl IxCC.Key.CtorKey) : Bool :=
  D.ctors.any fun (k, _) =>
    match k with
    | .src cid =>
      match cfg.indOf cid with
      | some ind => isPolyInd ind
      | none => false
    | _ => false

/-- Untrusted proposal producer for `IxCCAiur.Mutable`: runs monovariant baseline with
first-class `List` and `Array`, partitions polymorphic containers + `List` + `Array`
elements via Steensgaard with polymorphic-parameter quarantine, runs polyvariant forward +
backprop + stabilization fixpoint, deduplicates `DataDecl`s, and settles any residual
`Fir.Shape.check` mismatch (without `flowsOkArr` demotion). -/
def proposeMutableShapeCert (P : Program)
    (cfg? : Option Config := none)
    (isPolyInd? : Option (IxCC.Src.CId → Bool) := none)
    (srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat) := none) :
    ShapeCert × String := Id.run do
  let cfg := cfg?.getD (mutShapeConfigFromFir P)
  let funs := mutFunInfos P
  let liveMap := reachableFunsMut P funs
  let liveFuns := funs.filter fun fi => liveMap.getD fi.f false
  let deadFuns := funs.filter fun fi => !(liveMap.getD fi.f false)
  let t0 := buildMutTables P cfg
  let mut listDecls0 : Std.HashMap Nat (Nat × Nat) := {}
  if let some (listD, nilCi, consCi) := t0.listOrig? then
    listDecls0 := listDecls0.insert listD (nilCi, consCi)
  let cx0 : PolyCxBase :=
    { P
      datasArr := t0.datas.toArray
      srcKindMap := buildSrcKindMapMut t0.enums t0.datas t0.datas.length
      boolEnum := boolEnumMut? P t0.enums
      siteData := {}
      listDecls := listDecls0
      narrow := cfg.narrow }
  let st0Init := polyInitialMut P cfg t0.datas funs
  let (cx0', st0Live) := polyInferLiveMut P cfg t0.enums cx0 liveFuns st0Init false
  let st0All := inferDeadFunsMut P cfg t0.enums cx0' liveFuns deadFuns st0Live
  let cert0 := polyCertOfMut t0.enums cx0'.datasArr.toList cx0'.listDecls funs st0All
  -- Map each `.src cid` to `(origD, ci)` in `t0.datas`.
  let mut ctorOrigMap : Std.HashMap IxCC.Src.CId (Nat × Nat) := {}
  for (g, d) in t0.datas.zipIdx do
    for ((k, _), ci) in g.ctors.zipIdx do
      if let .src cid := k then
        ctorOrigMap := ctorOrigMap.insert cid (d, ci)
  -- Identify self-recursive fields (from `cert0`, pinned `List.cons.1`, pure-FIR recursive
  -- projections, and optional `srcSelfRecFields?`).
  let mut selfRecFields := detectSelfRecFieldsFir ctorOrigMap liveFuns
  if let some (listD, _, consCi) := t0.listOrig? then
    selfRecFields := selfRecFields.insert (listD, consCi, 1)
  for (D, d) in cert0.datas.zipIdx do
    for ((k, fl), ci) in D.ctors.zipIdx do
      for (sh, fi) in fl.zipIdx do
        if sh == .data d then
          selfRecFields := selfRecFields.insert (d, ci, fi)
      if let (some srcSR, .src cid) := (srcSelfRecFields?, k) then
        for fi in srcSR cid fl.length do
          selfRecFields := selfRecFields.insert (d, ci, fi)
  -- Identify polluted polymorphic `DataDecl`s (either via caller `isPolyInd?` or pure-FIR).
  let mut polluted : Std.HashSet Nat :=
    match isPolyInd? with
    | some isPolyInd => Id.run do
      let mut p : Std.HashSet Nat := {}
      if let some (listD, _, _) := t0.listOrig? then
        if let some D := cert0.data? listD then
          if dataHasAnyField D then p := p.insert listD
      for (D, d) in cert0.datas.zipIdx do
        if dataIsPolyWith cfg isPolyInd D && dataHasAnyField D then
          p := p.insert d
      for _ in [0:12] do
        let mut added := false
        for (D, d) in cert0.datas.zipIdx do
          if !p.contains d && dataIsPolyWith cfg isPolyInd D && dataRefsAnyPolluted p D then
            p := p.insert d
            added := true
        if !added then break
      return p
    | none => inferPollutedDatasFir ctorOrigMap t0.listOrig? cert0 liveFuns
  if polluted.isEmpty then
    let cert0s := settleCheckOnly P funs 128 cert0
    let why? := if IxCC.Fir.Shape.check P cert0s then none
      else P.funList.findSome? fun (f, fd) => IxCC.Fir.ShapeInfer.whyFun P cert0s f fd
    return (cert0s, formatMutDiag P cert0s cert0.datas.length 0 0 0 cert0.datas.length "clean0" why?)
  -- Detect polymorphic helper parameters to quarantine from cross-caller merging.
  let (polyParams, polyRets) := detectPolyParams ctorOrigMap polluted selfRecFields t0.listOrig? cert0 liveFuns
  -- Steensgaard flow-class partitioning with array-element & List-element congruence closure.
  let mut fst : FlowState := {}
  for fi in liveFuns do
    fst := addFlowEdges ctorOrigMap polluted polyParams polyRets fi.f fi.fd fst
  for _ in [0:20] do
    let mut changed := false
    for fi in liveFuns do
      let (ch, fst') := addFieldEdges ctorOrigMap polluted selfRecFields t0.listOrig? fi.f fi.fd fst
      changed := changed || ch
      fst := fst'
    if !changed then break
  -- Collect all polluted constructor & `toList` sites (live functions) and assign fresh `DataDecl` IDs.
  let mut ctorSites : Array (FunId × Var × Nat × Nat) := #[]
  for fi in liveFuns do
    ctorSites := collectPollutedSitesCode ctorOrigMap polluted t0.listOrig? fi.f fi.fd.body ctorSites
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
  let mut newGroups : Array Group := #[]
  let mut listDeclsPoly : Std.HashMap Nat (Nat × Nat) := {}
  for (g, d) in t0.datas.zipIdx do
    if !polluted.contains d then
      let newD := newGroups.size
      newGroups := newGroups.push g
      if let some (listD, nilCi, consCi) := t0.listOrig? then
        if d == listD then
          listDeclsPoly := listDeclsPoly.insert newD (nilCi, consCi)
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
      let mut newD := 0
      if cnt > 4096 || newGroups.size ≥ 8192 then
        match mergedOrig[origD]? with
        | some d0 => newD := d0
        | none =>
          newD := newGroups.size
          newGroups := newGroups.push g
          mergedOrig := mergedOrig.insert origD newD
      else
        newD := newGroups.size
        newGroups := newGroups.push g
      repToNewD := repToNewD.insert (r, origD) newD
      if let some (listD, nilCi, consCi) := t0.listOrig? then
        if origD == listD then
          listDeclsPoly := listDeclsPoly.insert newD (nilCi, consCi)
  if newGroups.size ≤ t0.datas.length then
    let cert0s := settleCheckOnly P funs 128 cert0
    let why? := if IxCC.Fir.Shape.check P cert0s then none
      else P.funList.findSome? fun (f, fd) => IxCC.Fir.ShapeInfer.whyFun P cert0s f fd
    return (cert0s, formatMutDiag P cert0s cert0.datas.length polluted.size polyParams.size
      maxClass newGroups.size "nosplit" why?)
  let mut siteData : Std.HashMap (FunId × Var) (Nat × Nat) := {}
  for (f, y, origD, ci, repY) in siteReps do
    if let some newD := repToNewD[(repY, origD)]? then
      siteData := siteData.insert (f, y) (newD, ci)
  let cxPoly : PolyCxBase :=
    { P
      datasArr := newGroups
      srcKindMap := buildSrcKindMapMut t0.enums newGroups.toList nonPollutedCount
      boolEnum := boolEnumMut? P t0.enums
      siteData
      listDecls := listDeclsPoly
      narrow := cfg.narrow }
  let stPolyInit := polyInitialMut P cfg newGroups.toList funs
  let (cxPoly', stPolyLive) := polyInferLiveMut P cfg t0.enums cxPoly liveFuns stPolyInit
  let stPolyAll := inferDeadFunsMut P cfg t0.enums cxPoly' liveFuns deadFuns stPolyLive
  let certPoly := polyCertOfMut t0.enums cxPoly'.datasArr.toList cxPoly'.listDecls funs stPolyAll
  let certDedup := dedupDatas certPoly
  if IxCC.Fir.Shape.check P certDedup then
    return (certDedup, formatMutDiag P certDedup cert0.datas.length polluted.size polyParams.size
      maxClass newGroups.size "poly-dedup" none)
  let certDedupS := settleCheckOnly P funs 256 certDedup
  if IxCC.Fir.Shape.check P certDedupS then
    return (certDedupS, formatMutDiag P certDedupS cert0.datas.length polluted.size polyParams.size
      maxClass newGroups.size "poly-dedup-settled" none)
  if certPoly.datas.length ≤ 2048 then
    let certPolyS := settleCheckOnly P funs 256 certPoly
    if IxCC.Fir.Shape.check P certPolyS then
      return (certPolyS, formatMutDiag P certPolyS cert0.datas.length polluted.size polyParams.size
        maxClass newGroups.size "poly-settled" none)
  let cert0S := settleCheckOnly P funs 256 cert0
  let why? := P.funList.findSome? fun (f, fd) => IxCC.Fir.ShapeInfer.whyFun P certDedup f fd
  return (cert0S, formatMutDiag P cert0S cert0.datas.length polluted.size polyParams.size
    maxClass newGroups.size "fallback-mono0" why?)

/-! ## 12. Fail-Closed Certified Entry Points & Zero-TCB Soundness Theorems -/

/-- Fail-closed verification wrapper: checks `cand` with `IxCC.Fir.Shape.check`, falling
back to `Fir.ShapeInfer.runCells` and finally `Fir.ShapeInfer.trivial`. -/
def guardMutableShapeCert (F : Program) (cfg : Config) (cand : ShapeCert) (diag : String) :
    ShapeCert × Bool × String :=
  if IxCC.Fir.Shape.check F cand then (cand, true, diag)
  else
    let certCells := (IxCC.Fir.ShapeInfer.runCells F cfg).1
    if IxCC.Fir.Shape.check F certCells then
      (certCells, true, s!"{diag} (guard->runCells)")
    else
      let triv := IxCC.Fir.ShapeInfer.trivial F
      if IxCC.Fir.Shape.check F triv then
        (triv, true, s!"{diag} (guard->trivial)")
      else
        (triv, false, s!"{diag} (guard->fail)")

/-- Infer and fail-closed validate a polyvariant `ShapeCert` for `IxCCAiur.Mutable`,
returning `(cert, ok, diag)`. Works purely from `F : IxCC.Fir.Program` by default, or
accepts optional `Src.Program`-assisted `cfg?`, `isPolyInd?`, and `srcSelfRecFields?`. -/
def inferMutableShapeCertWithDiag (F : Program)
    (cfg? : Option Config := none)
    (isPolyInd? : Option (IxCC.Src.CId → Bool) := none)
    (srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat) := none) :
    ShapeCert × Bool × String :=
  let cfg := cfg?.getD (mutShapeConfigFromFir F)
  let res := proposeMutableShapeCert F cfg? isPolyInd? srcSelfRecFields?
  guardMutableShapeCert F cfg res.1 res.2

/-- Infer a fail-closed verified `Option ShapeCert` for `IxCCAiur.Mutable` (`some cert`
unconditionally guarantees `IxCC.Fir.Shape.check F cert = true`). -/
def inferMutableShapeCert? (F : Program)
    (cfg? : Option Config := none)
    (isPolyInd? : Option (IxCC.Src.CId → Bool) := none)
    (srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat) := none) :
    Option ShapeCert :=
  let res := inferMutableShapeCertWithDiag F cfg? isPolyInd? srcSelfRecFields?
  if res.2.1 then some res.1 else none

/-- Infer a `ShapeCert` for `IxCCAiur.Mutable` (falling back to `runCells` / `trivial`). -/
def inferMutableShapeCert (F : Program)
    (cfg? : Option Config := none)
    (isPolyInd? : Option (IxCC.Src.CId → Bool) := none)
    (srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat) := none) :
    ShapeCert :=
  (inferMutableShapeCertWithDiag F cfg? isPolyInd? srcSelfRecFields?).1

theorem guardMutableShapeCert_sound (F : Program) (cfg : Config) (cand : ShapeCert)
    (diag : String)
    (hok : (guardMutableShapeCert F cfg cand diag).2.1 = true) :
    IxCC.Fir.Shape.check F (guardMutableShapeCert F cfg cand diag).1 = true := by
  unfold guardMutableShapeCert at hok ⊢
  cases h1 : IxCC.Fir.Shape.check F cand
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases h2 : IxCC.Fir.Shape.check F (IxCC.Fir.ShapeInfer.runCells F cfg).1
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases h3 : IxCC.Fir.Shape.check F (IxCC.Fir.ShapeInfer.trivial F)
      · simp [h3] at hok
      · simp [h3]
    · simp [h2]
  · simp [h1]

theorem guardMutableShapeCert_check_of_trivial (F : Program) (cfg : Config)
    (cand : ShapeCert) (diag : String)
    (htriv : IxCC.Fir.Shape.check F (IxCC.Fir.ShapeInfer.trivial F) = true) :
    IxCC.Fir.Shape.check F (guardMutableShapeCert F cfg cand diag).1 = true := by
  unfold guardMutableShapeCert
  cases h1 : IxCC.Fir.Shape.check F cand
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : IxCC.Fir.Shape.check F (IxCC.Fir.ShapeInfer.runCells F cfg).1
    · simp [htriv]
    · simp [h2]
  · simp [h1]

/-- Whenever `inferMutableShapeCertWithDiag` reports `ok = true`, the returned certificate
passes `IxCC.Fir.Shape.check F`. -/
theorem inferMutableShapeCertWithDiag_sound (F : Program)
    (cfg? : Option Config := none)
    (isPolyInd? : Option (IxCC.Src.CId → Bool) := none)
    (srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat) := none)
    (hok : (inferMutableShapeCertWithDiag F cfg? isPolyInd? srcSelfRecFields?).2.1 = true) :
    IxCC.Fir.Shape.check F
      (inferMutableShapeCertWithDiag F cfg? isPolyInd? srcSelfRecFields?).1 = true := by
  unfold inferMutableShapeCertWithDiag at hok ⊢
  exact guardMutableShapeCert_sound F _ _ _ hok

/-- Unconditional soundness of `inferMutableShapeCert?`: `some cert` implies
`IxCC.Fir.Shape.check F cert = true`. -/
theorem inferMutableShapeCert?_check {F : Program}
    {cfg? : Option Config}
    {isPolyInd? : Option (IxCC.Src.CId → Bool)}
    {srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat)}
    {cert : ShapeCert}
    (h : inferMutableShapeCert? F cfg? isPolyInd? srcSelfRecFields? = some cert) :
    IxCC.Fir.Shape.check F cert = true := by
  unfold inferMutableShapeCert? at h
  dsimp only at h
  cases hok : (inferMutableShapeCertWithDiag F cfg? isPolyInd? srcSelfRecFields?).2.1
  · simp [hok] at h
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    exact inferMutableShapeCertWithDiag_sound F cfg? isPolyInd? srcSelfRecFields? hok

/-- Unconditional semantic `Checked` soundness of `inferMutableShapeCert?`. -/
theorem inferMutableShapeCert?_checked {F : Program}
    {cfg? : Option Config}
    {isPolyInd? : Option (IxCC.Src.CId → Bool)}
    {srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat)}
    {cert : ShapeCert}
    (h : inferMutableShapeCert? F cfg? isPolyInd? srcSelfRecFields? = some cert) :
    IxCC.Fir.Shape.Checked F cert :=
  IxCC.Fir.Proof.Shape.check_checked (inferMutableShapeCert?_check h)

/-- Soundness of `inferMutableShapeCert` for any FIR program on which the trivial
all-`any` certificate checks (every arity-consistent FIR program). -/
theorem inferMutableShapeCert_check (F : Program)
    (cfg? : Option Config := none)
    (isPolyInd? : Option (IxCC.Src.CId → Bool) := none)
    (srcSelfRecFields? : Option (IxCC.Src.CId → Nat → List Nat) := none)
    (htriv : IxCC.Fir.Shape.check F (IxCC.Fir.ShapeInfer.trivial F) = true) :
    IxCC.Fir.Shape.check F (inferMutableShapeCert F cfg? isPolyInd? srcSelfRecFields?) = true := by
  unfold inferMutableShapeCert inferMutableShapeCertWithDiag
  exact guardMutableShapeCert_check_of_trivial F _ _ _ htriv

/-! ## 13. Regression Self-Tests & Zero-TCB Axiom Checks -/

section RegressionTests

private def tFalseK : IxCC.Key.CtorKey := .src 10
private def tTrueK : IxCC.Key.CtorKey := .src 11
private def tNilK : IxCC.Key.CtorKey := .src 20
private def tConsK : IxCC.Key.CtorKey := .src 21
private def tWrapK : IxCC.Key.CtorKey := .src 30

private def tKnown : IxCC.Lam.Known :=
  { boolFalse := some tFalseK
    boolTrue := some tTrueK
    listNil := some tNilK
    listCons := some tConsK }

private def tCtors : List IxCC.Lam.CtorInfo :=
  [ { key := tFalseK, tag := 0, arity := 0 },
    { key := tTrueK, tag := 1, arity := 0 },
    { key := tNilK, tag := 0, arity := 0 },
    { key := tConsK, tag := 1, arity := 2 },
    { key := tWrapK, tag := 0, arity := 1 } ]

private def tNilInfo : CtorInfo := { key := tNilK, tag := 0, nobj := 0, fieldKinds := [] }
private def tConsInfo : CtorInfo := { key := tConsK, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
private def tWrapInfo : CtorInfo := { key := tWrapK, tag := 0, nobj := 1, fieldKinds := [.shared] }

/-- Small pure-FIR program combining polyvariant `List` (`List Nat` and `List Wrap`)
and `Array` (`empty`, `push`, `get`, `ofList`, `toList`) with NO `Src.Program`. -/
private def tProg : Program :=
  -- f0 (n : Nat) :
  --   v1 := Wrap.mk n
  --   v2 := List.nil ; v3 := List.cons v1 v2     (List Wrap)
  --   v4 := Array.ofList v3                      (Array Wrap)
  --   v5 := Array.push v4 v1                     (Array Wrap)
  --   v6 := Array.get v5 0                       (Wrap)
  --   v7 := List.nil ; v8 := List.cons n v7      (List Nat)
  --   v9 := Array.empty 0 ; v10 := Array.push v9 n  (Array Nat)
  --   v11 := Array.toList v10                    (List Nat)
  --   ret v6
  let body : Code :=
    .bind 1 (.ctor tWrapInfo [.var 0])
      (.bind 2 (.ctor tNilInfo [])
        (.bind 3 (.ctor tConsInfo [.var 1, .var 2])
          (.bind 4 (.prim (.arr .ofList) [.var 3])
            (.bind 5 (.prim (.arr .push) [.var 4, .var 1])
              (.bind 6 (.prim (.arr .get) [.var 5, .lit (.nat 0)])
                (.bind 7 (.ctor tNilInfo [])
                  (.bind 8 (.ctor tConsInfo [.var 0, .var 7])
                    (.bind 9 (.prim (.arr .empty) [.lit (.nat 0)])
                      (.bind 10 (.prim (.arr .push) [.var 9, .var 0])
                        (.bind 11 (.prim (.arr .toList) [.var 10])
                          (.ret (.var 6))))))))))))
  { funs := (IxCC.Src.NatMap.leaf).insert 0
      { key := .const 0 [], params := [(0, .obj)], body, vars := 12, joins := 0 }
    size := 1
    exports := [0]
    ctors := tCtors
    known := tKnown }

#guard
  let (cert, ok, _) := inferMutableShapeCertWithDiag tProg
  let fs := cert.fn 0
  let v4Ok := match fs.var 4 with | .arr (.data _) _ => true | _ => false
  let v6Ok := match fs.var 6 with | .data _ => true | _ => false
  let v10Ok := match fs.var 10 with | .arr (.natLt _) _ => true | _ => false
  let v11Ok := match fs.var 11 with | .data _ => true | _ => false
  ok && IxCC.Fir.Shape.check tProg cert && v4Ok && v6Ok && v10Ok && v11Ok

private def tSumAK : IxCC.Key.CtorKey := .src 40
private def tSumBK : IxCC.Key.CtorKey := .src 41
private def tSumAInfo : CtorInfo := { key := tSumAK, tag := 0, nobj := 1, fieldKinds := [.shared] }

/-- Regression: unconstructed constructor (`tSumBK`) in a live `case` arm + unreachable dead
function (`f2`) constructing `Wrap` with an unconstrained param must NOT poison `f1` or
`Wrap` to `.any`. -/
private def tProgUnseenAndDead : Program :=
  let ctors : List IxCC.Lam.CtorInfo :=
    tCtors ++ [ { key := tSumAK, tag := 0, arity := 1 }, { key := tSumBK, tag := 1, arity := 1 } ]
  -- f0 (n : Nat) : w := Wrap n; s := SumA w; case s | SumA => call f1 (proj s SumA 0) | SumB => call f1 (proj s SumB 0)
  let body0 : Code :=
    .bind 1 (.ctor tWrapInfo [.var 0])
      (.bind 2 (.ctor tSumAInfo [.var 1])
        (.case 2
          [ .mk tSumAK (.bind 3 (.proj 2 tSumAK 0) (.tcall 1 [.var 3])),
            .mk tSumBK (.bind 4 (.proj 2 tSumBK 0) (.tcall 1 [.var 4])) ]
          none))
  -- f1 (w : Wrap) : ret (proj w Wrap 0)
  let body1 : Code :=
    .bind 1 (.proj 0 tWrapK 0) (.ret (.var 1))
  -- f2 (dead, unreachable): constructs Wrap from unconstrained param x
  let body2 : Code :=
    .bind 1 (.ctor tWrapInfo [.var 0]) (.ret (.var 1))
  { funs := (((IxCC.Src.NatMap.leaf).insert 0
        { key := .const 0 [], params := [(0, .obj)], body := body0, vars := 5, joins := 0 }).insert 1
        { key := .const 1 [], params := [(0, .obj)], body := body1, vars := 2, joins := 0 }).insert 2
        { key := .const 2 [], params := [(0, .obj)], body := body2, vars := 2, joins := 0 }
    size := 3
    exports := [0]
    ctors
    known := tKnown }

#guard
  let (cert, ok, _) := inferMutableShapeCertWithDiag tProgUnseenAndDead
  let f1ParamOk := match (cert.fn 1).params with | [.data _] => true | _ => false
  let f1RetOk := match (cert.fn 1).ret with | .natLt _ => true | _ => false
  ok && IxCC.Fir.Shape.check tProgUnseenAndDead cert && f1ParamOk && f1RetOk

end RegressionTests

/-- info: 'IxCCAiur.Mutable.ShapeInfer.inferMutableShapeCertWithDiag_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inferMutableShapeCertWithDiag_sound

/-- info: 'IxCCAiur.Mutable.ShapeInfer.inferMutableShapeCert?_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inferMutableShapeCert?_check

/-- info: 'IxCCAiur.Mutable.ShapeInfer.inferMutableShapeCert?_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inferMutableShapeCert?_checked

/-- info: 'IxCCAiur.Mutable.ShapeInfer.inferMutableShapeCert_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inferMutableShapeCert_check

end IxCCAiur.Mutable.ShapeInfer
