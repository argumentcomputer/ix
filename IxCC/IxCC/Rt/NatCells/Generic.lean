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

/-! ## Registers the fast copy keeps tagged

Under the fast tables `RF` a `Nat` register the certificate does not bound is raw (overflow
checked, deopting); under the generic tables it is tagged. When such a register only carries a
tagged natural from one tagged place to another, the raw form costs an untag on the way in and a
retag on the way out and gains nothing. `keptTagged` selects, for every function, the registers
its fast copy keeps tagged instead: the greatest family `K` of candidate sets (`keptCandidates`)
such that, with the registers of `K` tagged in every fast copy,
* every definition of a member is tagged at its source (`taggedDef`: a call of a function whose
  return is tagged, a field or `natSucc` peel of a tagged value, a copy of a tagged operand or
  literal, or a tag-cheap primitive on tagged operands, `tagCheap`); a member
  that is a block parameter receives a tagged operand on every edge into its block, and one that
  is an entry parameter also at every call and tail call of its function (`paramTagged`);
* every read of a member is at a tagged position (`untaggedUses` lists the others): a return when
  the function's return is tagged, a constructor field, a call, tail-call or edge argument whose
  parameter is tagged, a copy into a tagged register, or an operand of a tag-cheap primitive
  whose result is tagged.
Both conditions are monotone in `K`, so iterating `keptStep` down from the candidates reaches
the greatest such family. Invariant: in the fast copies lowered with `K` tagged no member is ever
untagged or retagged, and its arithmetic is the tagged checked form the generic copy also uses.
Tag-cheap are addition, subtraction, predecessor and product: on tagged words each is one checked
operation and at most one shift, about the raw form plus its untags and retags; a quotient,
remainder, shift or bitwise operation untags both operands and retags its result, so a chain
through one stays raw.
The entry parameters of the `fixed` functions (the exported roots, whose parameters the export
wrapper fixes) are never candidates. -/

/-- Whether operand `a` of `f` is tagged in the fast copy when the registers in `C` are kept
tagged (a natural literal lowers to an immediate or a static cell). -/
def taggedIn (R : CellTables) (f : FunId) (C : Src.NatSet) : Fir.Arg → Bool
  | .var y => (R.varWidth f y).isNone || C.contains y
  | .lit (.nat _) => true
  | _ => false

/-- Whether parameter position `i` of the widths `ws` is tagged; a position past `ws` is, as in
the lowering's argument coercion (`coerceArgs`). -/
def taggedAt (ws : List (Option Src.Width)) (i : Nat) : Bool :=
  match ws[i]? with
  | some (some _) => false
  | _ => true

/-- The registers among `as` at a position of `ws` that is not tagged. -/
def rawAt (ws : List (Option Src.Width)) (as : List Fir.Arg) : List VReg :=
  as.zipIdx.filterMap fun (a, i) =>
    match a with
    | .var y => if taggedAt ws i then none else some y
    | _ => none

/-- The primitives whose tagged form costs no more than the raw one (see the section above). -/
def tagCheap : Lam.Prim → Bool
  | .natAdd | .natSub | .natPred | .natMul => true
  | _ => false

/-- Whether `rhs` gives its register a tagged natural with no untag, the registers in `C` being
tagged. -/
def taggedDef (R : CellTables) (f : FunId) (C : Src.NatSet) : Own.Rhs → Bool
  | .fir (.call g _) => (R.retWidth g).isNone
  | .proj y _ _ => taggedIn R f C (.var y)
  | .fir (.arg a) => taggedIn R f C a
  | .fir (.prim op as) => tagCheap op && as.all (taggedIn R f C)
  | _ => false

/-- The widths of block `b`'s parameters of `g` in the fast copies with `K` tagged. -/
def keptWidths (R : CellTables) (P : Cfg.Program) (K : Src.NatMap Src.NatSet) (g b : Nat) :
    List (Option Src.Width) :=
  match P.fun? g with
  | some fd =>
    ((fd.blocks[b]?).map fun blk =>
      blk.params.map fun p => if (K.getD g .leaf).contains p.1 then none else R.varWidth g p.1).getD []
  | none => R.paramWidths g b

/-- The calls and tail calls of `fd` as `(callee, arguments)`. -/
def callSites (fd : Cfg.Fun) : List (FunId × List Fir.Arg) :=
  fd.blocks.flatMap fun b =>
    (b.body.filterMap fun
      | .bind _ (.fir (.call g as)) => some (g, as)
      | _ => none) ++
    (match b.term with
     | .tcall g as => [(g, as)]
     | _ => [])

/-- Whether parameter `i` of block `b` of `f` receives a tagged operand everywhere it is passed:
on every edge into `b`, and for the entry block at every call and tail call of `f` in `fs`
(never for a `fixed` function). -/
def paramTagged (R : CellTables) (P : Cfg.Program) (fs : List FunId) (fixed : FunId → Bool)
    (K : Src.NatMap Src.NatSet) (f : FunId) (fd : Cfg.Fun) (b i : Nat) : Bool :=
  let argOk (h : FunId) (as : List Fir.Arg) : Bool :=
    match as[i]? with
    | some a => taggedIn R h (K.getD h .leaf) a
    | none => false
  (fd.blocks.all fun blk => blk.term.edges.all fun e => e.target != b || argOk f e.args) &&
    (b != 0 || (!fixed f && fs.all fun h =>
      match P.fun? h with
      | some hd => (callSites hd).all fun (g, as) => g != f || argOk h as
      | none => true))

/-- The registers of `fd` read somewhere other than a tagged position, with `K` tagged. -/
def untaggedUses (R : CellTables) (P : Cfg.Program) (K : Src.NatMap Src.NatSet) (f : FunId)
    (fd : Cfg.Fun) : List VReg :=
  let C := K.getD f .leaf
  fd.blocks.flatMap fun b =>
    (b.body.flatMap fun
      | .bind z (.fir (.arg a)) => if taggedIn R f C (.var z) then [] else Cfg.Check.argVars [a]
      | .bind z (.fir (.prim op as)) =>
        if taggedIn R f C (.var z) && tagCheap op then []
        else Cfg.Check.argVars as
      | .bind _ (.fir (.call g as)) => rawAt (keptWidths R P K g 0) as
      | .bind _ (.alloc _ _ _) => []
      | .bind _ rhs => Cfg.Check.rhsVars rhs) ++
    (match b.term with
     | .ret a => if (R.retWidth f).isNone then [] else Cfg.Check.argVars [a]
     | .tcall g as => rawAt (keptWidths R P K g 0) as
     | .switch y _ _ => [y]
     | .jump _ | .trap => []) ++
    b.term.edges.flatMap fun e => rawAt (keptWidths R P K f e.target) e.args

/-- The members of `K`'s set for `f` that still satisfy both conditions with `K` tagged. -/
def keptStep (R : CellTables) (P : Cfg.Program) (fs : List FunId) (fixed : FunId → Bool)
    (K : Src.NatMap Src.NatSet) (f : FunId) (fd : Cfg.Fun) : Src.NatSet :=
  let C := K.getD f .leaf
  let bad := Live.addAll .leaf (untaggedUses R P K f fd)
  let ok := fd.blocks.zipIdx.flatMap fun (blk, bi) =>
    (blk.params.zipIdx.filterMap fun (p, i) =>
      if C.contains p.1 && paramTagged R P fs fixed K f fd bi i then some p.1 else none) ++
    blk.body.filterMap fun
      | .bind x rhs => if C.contains x && taggedDef R f C rhs then some x else none
  Live.addAll .leaf (ok.filter (!bad.contains ·))

/-- The number of registers `K` keeps. -/
def keptSize (K : Src.NatMap Src.NatSet) : Nat :=
  (K.toList.map fun (_, s) => (Live.members s).length).sum

/-- Iterate `keptStep` over every function until nothing is removed (each other round removes a
register). -/
def keptIter (R : CellTables) (P : Cfg.Program) (fs : List FunId) (fixed : FunId → Bool) :
    Nat → Src.NatMap Src.NatSet → Src.NatMap Src.NatSet
  | 0, K => K
  | n + 1, K =>
    let K' := Src.NatMap.ofList (fs.filterMap fun f => (P.fun? f).map fun fd =>
      (f, keptStep R P fs fixed K f fd))
    if keptSize K' == keptSize K then K else keptIter R P fs fixed n K'

/-- The candidates of `f`: registers raw under `RF` and tagged under `RG`, entry parameters only
when `f` is not `fixed`. -/
def keptCandidates (RF RG : CellTables) (fixed : FunId → Bool) (f : FunId) (fd : Cfg.Fun) :
    Src.NatSet :=
  Live.addAll .leaf ((fd.blocks.zipIdx.flatMap fun (blk, bi) =>
    if bi == 0 && fixed f then Cfg.Check.instrDefs blk else Cfg.Check.blockDefs blk).filter fun x =>
      (RF.varWidth f x).isSome && (RG.varWidth f x).isNone)

/-- The registers each function of `fs` keeps tagged in its fast copy (see the section above). -/
def keptTagged (RF RG : CellTables) (P : Cfg.Program) (fs : List FunId) (fixed : FunId → Bool) :
    Src.NatMap Src.NatSet :=
  let K := Src.NatMap.ofList (fs.filterMap fun f => (P.fun? f).map fun fd =>
    (f, keptCandidates RF RG fixed f fd))
  keptIter RF P fs fixed (keptSize K + 1) K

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
