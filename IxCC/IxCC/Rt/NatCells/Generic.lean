import IxCC.Rt.NatCells.LowerRaw
import IxCC.Rt.NatCells.Live

/-! # Generic copies with mid-block entries (`IxCC.Rt.NatCells.Generic`)

The generic copy of a two-copy function for the big-`Nat` switch `natCells` (design
`plans/onerc/design.md` §10.2.4, "raw representation with deopt edges"): a separate Lir function
entered with a selector and up to `width` arguments. Selector `0` enters at the Cfg entry with the
function's parameters (generic callers pass the rest as padding); selector `Live.selOf fd b k`
enters at point `(b, k)` with the registers live there (`Live.pointLive`), in the generic
representation.

Construction, over the Cfg function `fd`:
* **closed form**: every block takes, after its own parameters, the registers it reads from
  dominating blocks (`Live.blockLive`), and every edge passes them, so no block depends on where
  it was entered from;
* **split blocks**: for each entry point `(b, k)`, a block whose parameters are the live registers,
  whose body is `b`'s from instruction `k` on and whose terminator is `b`'s (edges marked back:
  every target precedes the split blocks);
* the blocks lower with the generic tables like any function (`blockRaw`), one chunk each; each
  chunk's Cfg registers are renamed apart (a Cfg register is defined once per chunk), and a
  dispatch on the selector jumps to the chunk of each entry.

Nothing certified reads this module. -/

set_option autoImplicit false

namespace IxCC.Rt.NatCells.Generic

open IxCC.Fir (FunId)
open IxCC.Lir (VReg)
open IxCC.Rt.Lower

/-! ## Closed form and split blocks -/

/-- An edge passing, after its own arguments, what its target reads from dominating blocks. -/
def closeEdge (L : Src.NatMap Src.NatSet) (back? : Option Bool) (e : Cfg.Edge) : Cfg.Edge :=
  { e with
    args := e.args ++ (Live.members (L.getD e.target .leaf)).map Fir.Arg.var
    back := back?.getD e.back }

def closeTerm (L : Src.NatMap Src.NatSet) (back? : Option Bool) : Cfg.Term → Cfg.Term
  | .jump e => .jump (closeEdge L back? e)
  | .switch x alts d =>
    .switch x (alts.map fun (k, e) => (k, closeEdge L back? e)) (d.map (closeEdge L back?))
  | t => t

def closeBlock (L : Src.NatMap Src.NatSet) (b : Cfg.Block) (i : Nat) : Cfg.Block :=
  { params := b.params ++ (Live.members (L.getD i .leaf)).map (·, default)
    body := b.body
    term := closeTerm L none b.term }

/-- The entry at instruction `k` of `b`, given the registers live there. -/
def splitBlock (L : Src.NatMap Src.NatSet) (live : List VReg) (b : Cfg.Block) (k : Nat) :
    Cfg.Block :=
  { params := live.map (·, default)
    body := b.body.drop k
    term := closeTerm L (some true) b.term }

/-! ## Renaming a chunk's registers apart -/

def renameArg (ρ : VReg → VReg) : Lir.Arg → Lir.Arg
  | .v x => .v (ρ x)
  | .imm w => .imm w

def renameAddr (ρ : VReg → VReg) (ad : Lir.Addr) : Lir.Addr :=
  { ad with
    base := match ad.base with
      | some (.v x) => some (.v (ρ x))
      | b => b
    index := ad.index.map fun (x, s) => (ρ x, s) }

def renameRhs (ρ : VReg → VReg) : Lir.Rhs → Lir.Rhs
  | .arg a => .arg (renameArg ρ a)
  | .bin o w a b => .bin o w (renameArg ρ a) (renameArg ρ b)
  | .load w e ad => .load w e (renameAddr ρ ad)
  | .addr ad => .addr (renameAddr ρ ad)
  | .select c w a b t f =>
    .select c w (renameArg ρ a) (renameArg ρ b) (renameArg ρ t) (renameArg ρ f)
  | .test c w a b => .test c w (renameArg ρ a) (renameArg ρ b)
  | .bsr64 a => .bsr64 (renameArg ρ a)

def renameLimb (ρ : VReg → VReg) : Lir.LimbOp → Lir.LimbOp
  | .mulWide64 a b => .mulWide64 (renameArg ρ a) (renameArg ρ b)
  | .divWide64 hi lo d => .divWide64 (renameArg ρ hi) (renameArg ρ lo) (renameArg ρ d)
  | .addCarry64 a b c => .addCarry64 (renameArg ρ a) (renameArg ρ b) (renameArg ρ c)
  | .subBorrow64 a b c => .subBorrow64 (renameArg ρ a) (renameArg ρ b) (renameArg ρ c)
  | .mulAddCarry64 a b acc c =>
    .mulAddCarry64 (renameArg ρ a) (renameArg ρ b) (renameArg ρ acc) (renameArg ρ c)

def renameStmt (ρ : VReg → VReg) : Lir.Stmt → Lir.Stmt
  | .assign x r => .assign (ρ x) (renameRhs ρ r)
  | .limb r1 r2 op => .limb (ρ r1) (ρ r2) (renameLimb ρ op)
  | .store w ad a => .store w (renameAddr ρ ad) (renameArg ρ a)
  | .call rs g as => .call (rs.map ρ) g (as.map (renameArg ρ))

def renameEdge (ρ : VReg → VReg) (e : Lir.Edge) : Lir.Edge :=
  { e with args := e.args.map (renameArg ρ) }

def renameTerm (ρ : VReg → VReg) : Lir.Term → Lir.Term
  | .jump e => .jump (renameEdge ρ e)
  | .br c w a b t f => .br c w (renameArg ρ a) (renameArg ρ b) (renameEdge ρ t) (renameEdge ρ f)
  | .brOvf o x a b ok ovf =>
    .brOvf o (ρ x) (renameArg ρ a) (renameArg ρ b) (renameEdge ρ ok) (renameEdge ρ ovf)
  | .ret as => .ret (as.map (renameArg ρ))
  | .tail g as => .tail g (as.map (renameArg ρ))
  | .fail r => .fail r
  | .trap => .trap

def renameBlock (ρ : VReg → VReg) (b : Lir.Block) : Lir.Block :=
  { b with
    params := b.params.map ρ
    body := b.body.map (renameStmt ρ)
    term := renameTerm ρ b.term }

/-! ## The generic function -/

/-- One chunk per block, threading the register supply; the closed-form blocks (`i < n`) count
uses over `closed`, a split block over itself. -/
def genChunks (f : FunId) (R : CellTables) (closed : Cfg.Fun) (n : Nat) :
    List (Cfg.Block × Nat) → VReg → Except Error (List (List PBlock) × VReg)
  | [], fresh => pure ([], fresh)
  | (b, i) :: bs, fresh => do
    let uses := if i < n then useCounts closed else useCounts { closed with blocks := [b] }
    let ((), st) ← (blockRaw f R uses i false b).run { fresh }
    let blocks ← chunkBlocks f st
    let (rest, fresh) ← genChunks f R closed n bs st.fresh
    pure (blocks :: rest, fresh)

/-- The generic copy of `fd` under the generic tables `R`, entered at the Cfg entry and at the
points `sels`, with a selector and `width` arguments. -/
def genericFunction (R : CellTables) (f : FunId) (fd : Cfg.Fun) (sels : List Nat) (width : Nat) :
    Except Error Lir.Func := do
  let some L := Live.blockLive fd | throw (.internal f "liveness did not converge")
  unless (Live.members (L.getD 0 .leaf)).isEmpty do
    throw (.internal f "the entry block reads a register it does not define")
  let live := Live.pointLive fd L
  let some b0 := fd.blocks.head? | throw (.missingBlock f 0)
  let n := fd.blocks.length
  let splits ← sels.mapM fun sel => do
    let some (b, k) := Live.pointOf fd sel | throw (.internal f s!"no program point {sel}")
    let some blk := fd.blocks[b]? | throw (.missingBlock f b)
    pure (splitBlock L (live.getD sel []) blk k)
  let closedBlocks := fd.blocks.zipIdx.map fun (b, i) => closeBlock L b i
  let blocks := closedBlocks ++ splits
  let RG : CellTables :=
    { R with
      paramWidths := fun g b =>
        if g == f then ((blocks[b]?).map fun blk => blk.params.map fun p => R.varWidth f p.1).getD []
        else R.paramWidths g b }
  let supply := max fd.vars (maxVar fd + 1)
  let (cs, fresh) ← genChunks f RG { fd with blocks := closedBlocks } n blocks.zipIdx supply
  let entries : List (Nat × Nat × Nat) :=
    (0, 0, b0.params.length) :: sels.zipIdx.map fun (sel, j) => (sel, n + j, (live.getD sel []).length)
  unless entries.all (·.2.2 ≤ width) do
    throw (.internal f "an entry passes more registers than the generic copy takes")
  let d := entries.length
  let (starts, _) := chunkStarts d cs
  let body := (← cs.zipIdx.mapM fun (c, i) => do
    let ρ := fun (v : VReg) => if v < supply then fresh + i * supply + v else v
    let bs ← c.mapM (resolveBlock f (starts.getD i 0) starts)
    pure (bs.map (renameBlock ρ))).flatten
  let sel := fresh + blocks.length * supply
  let args := (List.range width).map (sel + 1 + ·)
  let edgeTo (blk m : Nat) : Lir.Edge := { target := starts.getD blk 0, args := (args.take m).map .v }
  let dispatch : List Lir.Block := entries.zipIdx.map fun ((s, blk, m), j) =>
    if j + 1 == d then { term := .jump (edgeTo blk m) }
    else { term := .br .eq .w64 (.v sel) (.imm (UInt64.ofNat s)) (edgeTo blk m) { target := j + 1 } }
  let raw := dispatch ++ body
  let seen := reachable raw
  unless reachClosed raw seen do throw (.internal f "a reached block has an unreached successor")
  pure (Lir.Func.splitCriticalEdges
    { name := s!"f{f}g", params := sel :: args, results := 1, blocks := (pruneWith seen raw).toArray
      conv := .internal })

/-! ## Two copies -/

/-- The functions `fd` calls or tail-calls. -/
def callees (fd : Cfg.Fun) : List FunId :=
  fd.blocks.flatMap fun b =>
    (b.body.filterMap fun
      | .bind _ (.fir (.call g _)) => some g
      | _ => none) ++
    (match b.term with
     | .tcall g _ => [g]
     | _ => [])

/-- Whether `f` gets two copies: one of its registers has a raw width under the fast tables `RF`
that the generic tables `RG` do not give it, or a callee's parameters differ between them. -/
def twoCopy (RF RG : CellTables) (f : FunId) (fd : Cfg.Fun) : Bool :=
  (fd.blocks.flatMap Cfg.Check.blockDefs).any (fun v => RF.varWidth f v != RG.varWidth f v) ||
    (callees fd).any fun g => RF.paramWidths g 0 != RG.paramWidths g 0

/-- The points a fast copy's stubs enter its generic copy `gen` at. -/
def stubSels (gen : FunId) (F : Lir.Func) : List Nat :=
  (F.blocks.toList.filterMap fun b =>
    match b.term with
    | .tail g (.imm s :: _) => if g == gen then some s.toNat else none
    | _ => none).eraseDups

/-- Pad every stub's tail call to `gen` to `width` arguments after the selector. -/
def padStubs (gen width : Nat) (F : Lir.Func) : Lir.Func :=
  { F with
    blocks := F.blocks.map fun b =>
      match b.term with
      | .tail g (s :: as) =>
        if g == gen then { b with term := .tail g (s :: as ++ List.replicate (width - as.length) (.imm 1)) }
        else b
      | _ => b }

/-- The blocks of a fast copy's stubs: cold blocks other than the entry from which every path ends
in a tail call to `gen` (a stub's retag blocks and its final tail call). -/
def stubBlocks (gen : FunId) (F : Lir.Func) : Src.NatSet :=
  let step (s : Src.NatSet) : Src.NatSet :=
    F.blocks.toList.zipIdx.foldl (init := s) fun s (b, l) =>
      let isStub := l != 0 && b.cold &&
        match b.term with
        | .tail g _ => g == gen
        | t => !t.edges.isEmpty && t.edges.all (s.contains ·.target)
      if isStub then s.insert l else s
  (List.range (F.blocks.size + 1)).foldl (fun s _ => step s) .leaf

/-- `F` with its stub blocks (`stubBlocks`) moved after all other blocks, each group in its
original order. Block order is the order the x86 layout gives blocks of the same temperature,
so the hot successor of a failing edge then directly follows its branch. -/
def stubsLast (gen : FunId) (F : Lir.Func) : Lir.Func :=
  let stubs := stubBlocks gen F
  let ls := List.range F.blocks.size
  let order := ls.filter (!stubs.contains ·) ++ ls.filter stubs.contains
  let pos : Src.NatMap Nat := Src.NatMap.ofList (order.zipIdx.map fun (l, i) => (l, i))
  let move (b : Lir.Block) : Lir.Block :=
    { b with term := b.term.setEdges (b.term.edges.map fun e => { e with target := pos.getD e.target e.target }) }
  { F with blocks := (order.filterMap fun l => (F.blocks[l]?).map move).toArray }

/-- The two-copy lowering of the functions `fs` of `P`: a fast copy of every function, under `RF`
(at its own index), and for each two-copy function (`twoCopy`) a generic copy under `RG` (at
`genBase + j`, in order). A fast copy's failing edges enter its generic copy (`Deopt`); fast copies
call fast copies, generic copies call generic copies (`genCall`). -/
def functionsTwo (RF RG : CellTables) (P : Cfg.Program) (roots : List (FunId × String))
    (fs : List Nat) (genBase : Nat) : Except Error (List Lir.Func × List Lir.Func) := do
  let funs ← fs.mapM fun f => do
    let some fd := P.fun? f | throw (.missingFun f)
    pure (f, fd)
  let two := funs.filter fun (f, fd) => twoCopy RF RG f fd
  let genOf : Src.NatMap FunId := Src.NatMap.ofList (two.zipIdx.map fun ((f, _), j) => (f, genBase + j))
  let fast ← funs.mapM fun (f, fd) => do
    let conv := match roots.lookup f with
      | some s => .sysvExport s
      | none => .internal
    match genOf.get? f with
    | none => pure (f, (← function RF f fd conv), 0)
    | some gen =>
      let some L := Live.blockLive fd | throw (.internal f "liveness did not converge")
      let live := Live.pointLive fd L
      let base := Src.NatMap.ofList ((List.range fd.blocks.length).map fun b => (b, Live.selBase fd b))
      let R := { RF with deopt := some { gen, live, base, genWidth := RG.varWidth f } }
      let F ← function R f fd conv
      let arity := ((fd.blocks.head?.map (·.params.length)).getD 0)
      let width := (stubSels gen F).foldl (fun m s => max m (live.getD s []).length) arity
      pure (f, stubsLast gen (padStubs gen width F), width)
  let widthOf : Src.NatMap Nat := Src.NatMap.ofList (fast.map fun (f, _, w) => (f, w))
  let RG' := { RG with genCall := fun g => (genOf.get? g).map fun g' => (g', widthOf.getD g 0) }
  let gens ← two.mapM fun (f, fd) => do
    let gen := genOf.getD f 0
    let some (_, F, width) := fast.find? (·.1 == f) | throw (.missingFun f)
    genericFunction RG' f fd (stubSels gen F) width
  pure (fast.map (·.2.1), gens)

end IxCC.Rt.NatCells.Generic
