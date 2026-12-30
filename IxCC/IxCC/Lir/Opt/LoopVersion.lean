import IxCC.Lir.Opt.GuardPeel

/-!
# Dynamic Loop Versioning for `.shared` Lean 4 Arrays (`IxCC.Lir.Opt.LoopVersion`)

Fallback optimization for unannotated `.shared` Lean 4 arrays when static `@unique` /
`@borrowed` ownership annotations are absent (`W2-I`).

Given a natural loop over a heap array `arr` (defined strictly above the loop header)
whose header tests `iv < lim` (or `iv ≤ lim`) with invariant `lim`, and whose body
repeatedly performs:
1. A uniqueness check `rc := load.32 [arr + 4]; br eq/ne.32 rc, 0` (per
   `IxCC.Cfg.Rc.ArrayInline` / `IxCC.Rt.Rc.Array.Ops`, `count == 0` encodes `refcount == 1`,
   unique ownership; static cells store negative counts and take the slow path; legacy
   `load.64 [arr + 0]; br eq/ne.64` is also recognized), and/or
2. A bounds check `sz := load.64 [arr + 8]; br ult/ule/uge/ugt idx, sz`,
where every store inside the loop writes strictly to element slots `[arr + idx·s + disp]`
with `disp ≥ 24` and the loop is call-free, `versionFunc` peels one iteration `P` (executing
the source program's own first-iteration loads `rc_P`, `sz_P` — zero speculative loads!)
and emits a validated fast/slow versioned diamond:

```
ph ──► P (one peeled iteration, executes rc_P := [arr+0], sz_P := [arr+8] itself)
         │ back edges
         ▼
         M(params): br eq rc_P, 0 ─► V0: br ult lim, 2^58 ─► V1: br ule lim, sz_P ─► Rf ─► F
                         │ else            │ else                  │ else
                         └─────────────────┴───────────────────────┴─────────► S (untouched)
```

- **Zero speculation:** `P` executes only the source program's own first-iteration loads.
- **Fast loop `F`:** drops the per-iteration `isUnique(arr)` load/branch and `idx < arr.size`
  load/branch, reusing `rc_P` and `sz_P`.
- **Slow loop `S`:** untouched fallback for shared (`rc != 0`), tagged-empty, or out-of-bounds
  arrays.
- **Untrusted producer, zero new TCB:** every candidate `(F, G)` is accepted only when
  `checkFuncWithPlan F G (inferFuncPlanAllDefs F G)` accepts it, inheriting
  `Lir.Opt.runLoopVersion_sim` / `checkProgramWithPlan_sim` automatically.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.DynLoopVersion

open IxCC.Lir (VReg Label Width Arg Addr Base Cond Rhs Stmt Edge Term Block Func Word)
open IxCC.Lir.Opt (naturalLoopNodes defBlockMap nextFreshVReg pruneUnreachable
  checkFuncWithPlan inferFuncPlanAllDefs FuncPlan)
open IxCC.Lir.Opt.TagUnswitch (rv rStmt rTerm rEdge maxLoopBlocks maxRegionBlocks
  maxFuncBlocks trivialStub)

/-- `2^58`: guarantees `elemAddr arr idx 8 = arr + 24 + 8 * idx` never wraps onto
header slots `[arr + 0]` or `[arr + 8]` (`symAddrDisjointEx`). -/
def lim58 : Word := UInt64.ofNat (2 ^ 58)

/-- A per-iteration uniqueness guard `rc := load.32 [arr + 4]; br eq/ne.32 rc, 0`
(or legacy `rc := load.64 [arr + 0]; br eq/ne.64 rc, 0`). -/
structure UniqueGuard where
  blk : Label
  arr : VReg
  rc : VReg
  width : Width
  fastEdge : Edge
  deriving Repr, Inhabited

/-- A per-iteration bounds guard `sz := load.64 [arr + 8]; br ult/ule/uge/ugt idx, sz`. -/
structure SizeGuard where
  blk : Label
  arr : VReg
  sz : VReg
  inEdge : Edge
  deriving Repr, Inhabited

/-- Match `rc := load.32 .zero [arr + 4]` (RC array count field) or legacy
`rc := load.64 .zero [arr + 0]`. Returns `(rc, arr, width)`. -/
def rcLoad? : Stmt → Option (VReg × VReg × Width)
  | .assign rc (.load .w32 .zero { base := some (.v arr), index := none, disp := 4 }) =>
      some (rc, arr, .w32)
  | .assign rc (.load .w64 .zero { base := some (.v arr), index := none, disp := 0 }) =>
      some (rc, arr, .w64)
  | _ => none

/-- Match `sz := load.64 .zero [arr + 8]`. -/
def sizeLoad? : Stmt → Option (VReg × VReg)
  | .assign sz (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
      some (sz, arr)
  | _ => none

/-- Whether every store in `blocksOf` writes strictly to element offsets (`disp ≥ 24`) of `arr`. -/
def storesOnlyArrElems (arr : VReg) (blocksOf : List Block) : Bool :=
  blocksOf.all fun blk =>
    blk.body.all fun
      | .store _ m _ =>
          m.base == some (.v arr) && decide (m.disp ≥ 24)
      | _ => true

/-- Match a uniqueness check block `br eq/ne (.w32/.w64) rc, 0`. Returns the edge taken when `rc == 0`. -/
def matchUniqueGuard (inLoop : Label → Bool) (above : VReg → Bool) (loopBody : List Stmt)
    (b : Label) (blk : Block) : Option UniqueGuard :=
  match blk.term with
  | .br .eq w (.v rc) (.imm 0) t f
  | .br .eq w (.imm 0) (.v rc) t f =>
      if (w != .w32 && w != .w64) || !inLoop t.target then none
      else loopBody.findSome? fun s =>
        match rcLoad? s with
        | some (r, arr, rw) =>
            if r == rc && rw == w && above arr && f.target != t.target then
              some { blk := b, arr, rc, width := rw, fastEdge := t }
            else none
        | none => none
  | .br .ne w (.v rc) (.imm 0) t f
  | .br .ne w (.imm 0) (.v rc) t f =>
      if (w != .w32 && w != .w64) || !inLoop f.target then none
      else loopBody.findSome? fun s =>
        match rcLoad? s with
        | some (r, arr, rw) =>
            if r == rc && rw == w && above arr && f.target != t.target then
              some { blk := b, arr, rc, width := rw, fastEdge := f }
            else none
        | none => none
  | _ => none

/-- Match a bounds check block comparing `iv` (or `iv >>> 1`) against `sz := load.64 [arr + 8]`. -/
def matchSizeGuard (iv : VReg) (rawIdxs : List VReg) (arr : VReg)
    (inLoop : Label → Bool) (loopBody : List Stmt) (b : Label) (blk : Block) :
    Option SizeGuard :=
  let isIv (x : VReg) : Bool := x == iv || rawIdxs.contains x
  let findSz (sz : VReg) : Bool :=
    loopBody.any fun s => sizeLoad? s == some (sz, arr)
  match blk.term with
  | .br .ult .w64 (.v x) (.v sz) t _ =>
      if isIv x && findSz sz && inLoop t.target then some { blk := b, arr, sz, inEdge := t }
      else none
  | .br .uge .w64 (.v x) (.v sz) _ f =>
      if isIv x && findSz sz && inLoop f.target then some { blk := b, arr, sz, inEdge := f }
      else none
  | .br .ugt .w64 (.v sz) (.v x) t _ =>
      if isIv x && findSz sz && inLoop t.target then some { blk := b, arr, sz, inEdge := t }
      else none
  | .br .ule .w64 (.v sz) (.v x) _ f =>
      if isIv x && findSz sz && inLoop f.target then some { blk := b, arr, sz, inEdge := f }
      else none
  | _ => none

/-- Peel one iteration `P` and version the loop at header `h` of `G` so `F` drops the
per-iteration `isUnique(arr)` check and optional `idx < arr.size` check, guarded strictly by
`P`'s own loaded `rc_P`, `sz_P`, and `lim < 2^58` (zero speculation). -/
def versionAt (G : Func) (h : Label) : Option Func := do
  let n := G.blocks.size
  if h == 0 || h ≥ n then none
  let doms := G.dominators
  let preds := G.preds
  let backSrcs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
  if backSrcs.isEmpty then none
  let loopNodes := naturalLoopNodes n preds h backSrcs
  let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
  if loopList.length > maxLoopBlocks then none
  let hdr ← G.blocks[h]?
  if hdr.cold then none
  let blocksOf : List Block := loopList.filterMap fun b => G.blocks[b]?
  if blocksOf.length != loopList.length then none
  if blocksOf.any (fun blk => blk.body.any fun | .call .. => true | _ => false) then none
  let defMap := defBlockMap G
  let above (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => db != h && Lir.Func.dominates doms db h
    | none => false
  -- Match header test `br ult/ule .w64 iv, lim -> body, exit`
  let (iv, lim, isStrict) ← match hdr.term with
    | .br .ult .w64 (.v iv) lim t f =>
        if hdr.params.contains iv && loopNodes.contains t.target && !loopNodes.contains f.target &&
           (match lim with | .imm _ => true | .v x => above x) then
          some (iv, lim, true)
        else none
    | .br .ule .w64 (.v iv) lim t f =>
        if hdr.params.contains iv && loopNodes.contains t.target && !loopNodes.contains f.target &&
           (match lim with | .imm _ => true | .v x => above x) then
          some (iv, lim, false)
        else none
    | _ => none
  let loopBody : List Stmt := blocksOf.flatMap fun blk => blk.body.toList
  let rawIdxs : List VReg := loopBody.filterMap fun
    | .assign x (.bin .shr .w64 (.v y) (.imm 1)) => if y == iv then some x else none
    | _ => none
  -- Must find a per-iteration uniqueness guard on an invariant array `arr`
  let ug ← loopList.findSome? fun b =>
    G.blocks[b]?.bind (matchUniqueGuard loopNodes.contains above loopBody b)
  let arr := ug.arr
  if !storesOnlyArrElems arr blocksOf then none
  let sg? : Option SizeGuard := loopList.findSome? fun b =>
    G.blocks[b]?.bind (matchSizeGuard iv rawIdxs arr loopNodes.contains loopBody b)
  -- Every iteration that comes back has executed the guard(s) we eliminate
  if !backSrcs.all (fun b => Lir.Func.dominates doms ug.blk b) then none
  if let some sg := sg? then
    if !backSrcs.all (fun b => Lir.Func.dominates doms sg.blk b) then none
  -- Region dominated by `h` must contain no inner loop
  let region := (List.range n).filter fun b => Lir.Func.dominates doms h b
  if region.length > maxRegionBlocks then none
  if region.any (fun b => b != h && (preds[b]?.getD []).any fun p => Lir.Func.dominates doms b p) then
    none
  -- Dedicated preheader `ph` ending in `jump h`
  let outside := ((preds[h]?.getD []).filter fun p => !loopNodes.contains p).eraseDups
  let ph ← match outside with | [ph] => some ph | _ => none
  let phBlk ← G.blocks[ph]?
  let eToH ← match phBlk.term with
    | .jump e => if e.target == h then some e else none
    | _ => none
  -- Peel-and-version layout matching `GuardPeel.peelAt`:
  --   `ph -> P(h) -> ... back edges -> M(params) -> V_i -> Rf -> F` (and `S_i -> S` fallback).
  let r := region.length
  let gN := 2 + (if sg?.isSome then 1 else 0)
  let mL := n
  let rfL := n + 2 * gN
  let sBase := rfL + 1
  let fBase := sBase + r
  let pBase := fBase + r
  let idx : Src.NatMap Nat := region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b i
  let labS (l : Label) : Label := match idx.get? l with | some i => sBase + i | none => l
  let labF (l : Label) : Label := match idx.get? l with | some i => fBase + i | none => l
  let labP (l : Label) : Label :=
    if l == h then mL else match idx.get? l with | some i => pBase + i | none => l
  let defs := (region.flatMap fun b => match G.blocks[b]? with
    | some blk => blk.defs
    | none => []).eraseDups
  let mkFresh (base : VReg) : Src.NatMap VReg × VReg :=
    defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), base)) fun (m, fr) v =>
      (m.insert v fr, fr + 1)
  let (renS, fr1) := mkFresh (nextFreshVReg G)
  let (renP, fr2) := mkFresh fr1
  let (renF0, fr3) := mkFresh fr2
  let rcP := rv renP ug.rc
  let renF1 := renF0.insert ug.rc rcP
  let renF := match sg? with
    | some sg => renF1.insert sg.sz (rv renP sg.sz)
    | none => renF1
  let mParams := (List.range hdr.params.length).map (fr3 + ·)
  let copy (ren : Src.NatMap VReg) (lab : Label → Label) (blk : Block) : Block :=
    { params := blk.params.map (rv ren)
      body := blk.body.map (rStmt ren)
      term := rTerm ren lab blk.term
      cold := blk.cold }
  let sBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renS labS)
  let pBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renP labP)
  let dropInF (s : Stmt) : Bool :=
    rcLoad? s != some (ug.rc, arr, ug.width) &&
    match sg? with
    | some sg => sizeLoad? s != some (sg.sz, arr)
    | none => true
  let fBlocks := region.filterMap fun b => G.blocks[b]?.map fun blk =>
    let body := (blk.body.filter dropInF).map (rStmt renF)
    let term :=
      if b == ug.blk then .jump (rEdge renF labF ug.fastEdge)
      else match sg? with
        | some sg => if b == sg.blk then .jump (rEdge renF labF sg.inEdge) else rTerm renF labF blk.term
        | none => rTerm renF labF blk.term
    { params := blk.params.map (rv renF), body, term, cold := blk.cold }
  let toArgs := mParams.map Arg.v
  let szCond : Cond := if isStrict then .ule else .ult
  let conds : List (Cond × Width × Arg × Arg) :=
    [(.ult, .w64, lim, .imm lim58), (.eq, ug.width, .v rcP, .imm 0)] ++
    match sg? with
    | some sg => [(szCond, .w64, lim, .v (rv renP sg.sz))]
    | none => []
  let toS : Block :=
    { params := [], body := #[], cold := true
      term := .jump { target := labS h, args := toArgs } }
  let guardBlocks : List Block := conds.zipIdx.map fun ((c, w, a, b), i) =>
    { params := if i == 0 then mParams else []
      cold := hdr.cold
      body := #[]
      term := .br c w a b
        { target := if i + 1 < gN then n + i + 1 else rfL }
        { target := n + gN + i } }
  let relays : List Block :=
    guardBlocks ++ List.replicate gN toS ++
    [{ params := [], body := #[], cold := hdr.cold,
       term := .jump { target := labF h, args := toArgs } }]
  let hP := pBase + (idx.get? h).getD 0
  let G1 := G.blocks.set! ph { phBlk with term := .jump { eToH with target := hP } }
  let out := pruneUnreachable { G with blocks := G1 ++ (relays ++ sBlocks ++ fBlocks ++ pBlocks).toArray }
  if out.blocks.size > maxFuncBlocks then none else some out

/-- Dynamic loop versioning producer for one function: tries qualifying loops innermost-first,
returning the transformed function and its inferred plan **only** if `checkFuncWithPlan` accepts
the plan. -/
def versionFunc (F : Func) : Option (Func × FuncPlan) :=
  if trivialStub F || F.blocks.size > maxFuncBlocks then none
  else
    let headers := (TagUnswitch.loopHeaders F).reverse
    let rec go : List Label → Option (Func × FuncPlan)
      | [] => none
      | h :: hs =>
          match versionAt F h with
          | none => go hs
          | some G =>
              if G == F then go hs
              else
                let pl := inferFuncPlanAllDefs F G
                if checkFuncWithPlan F G pl then some (G, pl) else go hs
    go headers

end IxCC.Lir.Opt.DynLoopVersion
