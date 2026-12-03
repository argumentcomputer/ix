import IxCC.Lir.Opt.Inline
import IxCC.Lir.Graph
import IxCC.Lir.WellFormed
import IxCC.Src.NatMap

/-!
# Directly-verified bounded loop unrolling and odd-fixnum loop versioning (`Lir.Opt.Unroll`)

Provides two composable, formally verified CFG loop transformations:
1. **`unrollLoopSite`**: unrolls a natural loop `(h, nodes)` by factor `U ≥ 2`,
   duplicating `nodes` and any leaf exit blocks (`ret`/`tail`/`fail`/`trap`) per
   unrolled copy with disjoint shifted registers and adding 0-stmt trampolines
   for non-leaf exits so zero critical edges are created.
   Proved directly via `PotentialForward` (`Sem.Sim Eq (fun k => U * k + (U - 1))`).
2. **`versionOddLoopSite`**: specializes a natural loop `(h, nodes)` on a header
   parameter `p = h.params[testParamIdx]` via a pre-loop `br .tnz p, 1` guard
   dispatching to a cloned fast loop copy (where `p` is provably odd on entry so
   subsequent `Lir.Opt.runLocal` eliminates `--bignat` tag checks and `brOvf`) or
   the original slow fallback loop.
   Proved directly via `Sem.Forward` (`Sem.Sim Eq id`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word)

/-! ## Loop register shifting -/

/-- Shift register `x` for loop copy `c`: copy `0` is identity; copies `c ≥ 1` shift
every register in `clonedDefs` to `c * off + x` and leave outer dominating registers fixed. -/
def loopMapReg (clonedDefs : Src.NatSet) (off c : Nat) (x : VReg) : VReg :=
  if c == 0 || !clonedDefs.contains x then x else c * off + x

def loopMapArg (clonedDefs : Src.NatSet) (off c : Nat) : Arg → Arg
  | .v x => .v (loopMapReg clonedDefs off c x)
  | .imm w => .imm w

def loopMapBase (clonedDefs : Src.NatSet) (off c : Nat) : Base → Base
  | .v x => .v (loopMapReg clonedDefs off c x)
  | .ctx => .ctx

def loopMapAddr (clonedDefs : Src.NatSet) (off c : Nat) (m : Addr) : Addr :=
  { m with
    base := m.base.map (loopMapBase clonedDefs off c)
    index := m.index.map fun (x, s) => (loopMapReg clonedDefs off c x, s) }

def loopMapRhs (clonedDefs : Src.NatSet) (off c : Nat) : Rhs → Rhs
  | .arg a => .arg (loopMapArg clonedDefs off c a)
  | .bin o w a b => .bin o w (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
  | .load w e m => .load w e (loopMapAddr clonedDefs off c m)
  | .addr m => .addr (loopMapAddr clonedDefs off c m)
  | .select cond w a b t f =>
      .select cond w (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
        (loopMapArg clonedDefs off c t) (loopMapArg clonedDefs off c f)
  | .test cond w a b =>
      .test cond w (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
  | .bsr64 a => .bsr64 (loopMapArg clonedDefs off c a)

def loopMapLimb (clonedDefs : Src.NatSet) (off c : Nat) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
  | .divWide64 hi lo d =>
      .divWide64 (loopMapArg clonedDefs off c hi) (loopMapArg clonedDefs off c lo)
        (loopMapArg clonedDefs off c d)
  | .addCarry64 a b cin =>
      .addCarry64 (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
        (loopMapArg clonedDefs off c cin)
  | .subBorrow64 a b bin =>
      .subBorrow64 (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
        (loopMapArg clonedDefs off c bin)
  | .mulAddCarry64 a b acc carry =>
      .mulAddCarry64 (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
        (loopMapArg clonedDefs off c acc) (loopMapArg clonedDefs off c carry)

def loopMapStmt (clonedDefs : Src.NatSet) (off c : Nat) : Stmt → Stmt
  | .assign x r => .assign (loopMapReg clonedDefs off c x) (loopMapRhs clonedDefs off c r)
  | .limb r1 r2 op =>
      .limb (loopMapReg clonedDefs off c r1) (loopMapReg clonedDefs off c r2)
        (loopMapLimb clonedDefs off c op)
  | .store w m a =>
      .store w (loopMapAddr clonedDefs off c m) (loopMapArg clonedDefs off c a)
  | .call rs f as =>
      .call (rs.map (loopMapReg clonedDefs off c)) f (as.map (loopMapArg clonedDefs off c))

/-! ## Loop structure helpers and decidable preconditions -/

/-- Whether a list of `Nat`s is strictly increasing. -/
def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

/-- Find the index of `target` in a `List Nat`. -/
def listIndexOf (xs : List Nat) (target : Nat) : Option Nat :=
  let rec go (i : Nat) : List Nat → Option Nat
    | [] => none
    | x :: rest => if x == target then some i else go (i + 1) rest
  go 0 xs

/-- Collect all virtual registers defined anywhere in a block list `lbls` of `F`. -/
def collectBlocksDefs (F : Func) (lbls : List Label) : Src.NatSet :=
  lbls.foldl (init := .leaf) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk =>
        let acc := blk.params.foldl (fun s x => s.insert x) acc
        let acc := blk.body.foldl (fun s st => st.defs.foldl (fun a x => a.insert x) s) acc
        blk.term.defs.foldl (fun s x => s.insert x) acc

/-- Step an available-register set across a list of statements, checking that every used
register in `clonedDefs` is already in `av`. -/
def checkStmtsAvail (clonedDefs : Src.NatSet) (av : Src.NatSet) :
    List Stmt → Option Src.NatSet
  | [] => some av
  | s :: rest =>
      if s.uses.all (fun x => !clonedDefs.contains x || av.contains x) then
        checkStmtsAvail clonedDefs (s.defs.foldl (fun a x => a.insert x) av) rest
      else none

/-- Check that a witness `availMap : Array Src.NatSet` certifies that every use of a
register in `clonedDefs` inside `nodes ++ leafExits` is guaranteed defined within the
current loop iteration (making the simulation proof 100% independent of SSA). -/
def checkLoopAvail (F : Func) (h : Label) (nodes leafExits : List Label)
    (clonedDefs : Src.NatSet) (availMap : Array Src.NatSet) : Bool :=
  let nodeSet := Src.NatSet.ofList nodes
  let leafSet := Src.NatSet.ofList leafExits
  availMap.size == F.blocks.size &&
  (match F.blocks[h]?, availMap[h]? with
   | some hBlk, some avH => avH.toList.all fun (x, _) => hBlk.params.contains x
   | _, _ => false) &&
  (nodes ++ leafExits).all fun b =>
    match F.blocks[b]?, availMap[b]? with
    | some blk, some av0 =>
        match checkStmtsAvail clonedDefs av0 blk.body.toList with
        | none => false
        | some av1 =>
            blk.term.uses.all (fun x => !clonedDefs.contains x || av1.contains x) &&
            let av2 := blk.term.defs.foldl (fun a x => a.insert x) av1
            blk.term.edgeUses.all (fun x => !clonedDefs.contains x || av2.contains x) &&
            blk.term.edges.all fun e =>
              if (nodeSet.contains e.target && e.target != h) || leafSet.contains e.target then
                match F.blocks[e.target]?, availMap[e.target]? with
                | some tBlk, some avT =>
                    avT.toList.all fun (x, _) => av2.contains x || tBlk.params.contains x
                | _, _ => false
              else true
    | _, _ => false

/-- Untrusted helper to compute a valid `availMap` for `(nodes, leafExits)` in one forward pass. -/
def computeLoopAvail (F : Func) (h : Label) (nodes leafExits : List Label) : Array Src.NatSet :=
  let n := F.blocks.size
  let init : Array (Option Src.NatSet) := (Array.replicate n none).set! h
    (some (Src.NatSet.ofList ((F.blocks[h]?.map (·.params)).getD [])))
  let meetSet (a b : Src.NatSet) : Src.NatSet :=
    a.toList.foldl (init := .leaf) fun acc (x, _) => if b.contains x then acc.insert x else acc
  let addEdge (acc : Array (Option Src.NatSet)) (avSrc : Src.NatSet) (tgt : Label) :
      Array (Option Src.NatSet) :=
    if tgt < acc.size then
      let params := (F.blocks[tgt]?.map (·.params)).getD []
      let avIn := params.foldl (fun s x => s.insert x) avSrc
      match acc[tgt]! with
      | none => acc.set! tgt (some avIn)
      | some old => acc.set! tgt (some (meetSet old avIn))
    else acc
  let propagated := nodes.foldl (init := init) fun acc b =>
    match acc[b]?, F.blocks[b]? with
    | some (some av0), some blk =>
        let av1 := blk.body.foldl (init := av0) fun a s => s.defs.foldl (fun m x => m.insert x) a
        let av2 := blk.term.defs.foldl (fun m x => m.insert x) av1
        blk.term.edges.foldl (init := acc) fun a e =>
          if e.target == h then a else addEdge a av2 e.target
    | _, _ => acc
  let nodeSet := Src.NatSet.ofList nodes
  let outsideTargetsLeaf (b : Label) : Bool :=
    (List.range n).any fun u =>
      !nodeSet.contains u &&
      match F.blocks[u]? with
      | some blk => blk.term.edges.any fun e => e.target == b
      | none => false
  (List.range n).toArray.map fun b =>
    if leafExits.contains b && outsideTargetsLeaf b then
      Src.NatSet.ofList ((F.blocks[b]?.map (·.params)).getD [])
    else match propagated[b]? with
    | some (some s) => s
    | _ =>
        if leafExits.contains b then
          Src.NatSet.ofList ((F.blocks[b]?.map (·.params)).getD [])
        else .leaf

/-- Core decidable loop-cloning precondition shared by `unrollLoopSite` and `versionOddLoopSite`. -/
def loopCloneOk (F : Func) (h : Label) (nodes leafExits nonLeafExits : List Label)
    (off : VReg) (availMap : Array Src.NatSet) : Bool :=
  let n := F.blocks.size
  let maxNode := nodes.getLastD h
  let cut := maxNode + 1
  let nodeSet := Src.NatSet.ofList nodes
  let leafSet := Src.NatSet.ofList leafExits
  let nonLeafSet := Src.NatSet.ofList nonLeafExits
  let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
  0 < h &&
  !nodes.isEmpty &&
  nodes.head? == some h &&
  isStrictlySorted nodes &&
  isStrictlySorted leafExits &&
  isStrictlySorted nonLeafExits &&
  nodes.all (fun b => decide (b < n)) &&
  leafExits.all (fun b => decide (0 < b) && decide (b < n) && !nodeSet.contains b) &&
  nonLeafExits.all (fun b => decide (cut ≤ b) && decide (b < n) && !nodeSet.contains b && !leafSet.contains b) &&
  funcRegsLt F off &&
  -- Every leaf exit truly has no outgoing CFG edges
  leafExits.all (fun b => match F.blocks[b]? with | some blk => blk.term.edges.isEmpty | none => false) &&
  -- All edges from `nodes` are either back-edges to `h`, strictly forward inside `nodes`,
  -- to `leafExits`, or to `nonLeafExits`
  nodes.all (fun b =>
    match F.blocks[b]? with
    | none => false
    | some blk =>
        blk.term.edges.all fun e =>
          e.target == h ||
          (nodeSet.contains e.target && decide (b < e.target)) ||
          (leafSet.contains e.target && decide (b < e.target)) ||
          nonLeafSet.contains e.target) &&
  -- Outside blocks: only enter `nodes` at `h`, and non-leaf outside blocks never use `clonedDefs`
  (List.range n).all (fun u =>
    if nodeSet.contains u then true
    else match F.blocks[u]? with
    | none => false
    | some blk =>
        blk.term.edges.all (fun e =>
          (!nodeSet.contains e.target || e.target == h) &&
          (!leafSet.contains e.target ||
            match F.blocks[e.target]?, availMap[e.target]? with
            | some tBlk, some avT => avT.toList.all fun (x, _) => tBlk.params.contains x
            | _, _ => false)) &&
        (leafSet.contains u ||
          (blk.body.toList.all (fun s => s.uses.all fun x => !clonedDefs.contains x) &&
           blk.term.uses.all (fun x => !clonedDefs.contains x) &&
           blk.term.edgeUses.all (fun x => !clonedDefs.contains x)))) &&
  -- Available-register witness passes
  checkLoopAvail F h nodes leafExits clonedDefs availMap

/-! ## Helper: building trampoline blocks for non-leaf exits -/

/-- Build `nonLeafExits.length` 0-stmt trampoline blocks forwarding to `x + delta` using
disjoint fresh parameter registers starting at `trampRegBase`. -/
def buildTrampBlocks (F : Func) (nonLeafExits : List Label) (delta : Nat)
    (trampRegBase : VReg) (stride : Nat) : List Block :=
  nonLeafExits.zipIdx.map fun (x, idx) =>
    let nParams := (F.blocks[x]?.map (·.params.length)).getD 0
    let regStart := trampRegBase + idx * stride
    let ps := (List.range nParams).map (regStart + ·)
    { params := ps
      body := #[]
      term := .jump { target := x + delta, args := ps.map .v }
      cold := (F.blocks[x]?.map (·.cold)).getD false }

/-- Shift a `Term`'s arguments/defs for copy `c` and remap every outgoing edge via `remapEdge`. -/
def mapLoopTerm (clonedDefs : Src.NatSet) (off c : Nat) (remapTarget : Label → Label) : Term → Term
  | .jump e =>
      .jump { target := remapTarget e.target, args := e.args.map (loopMapArg clonedDefs off c) }
  | .br cond w a b t f =>
      .br cond w (loopMapArg clonedDefs off c a) (loopMapArg clonedDefs off c b)
        { target := remapTarget t.target, args := t.args.map (loopMapArg clonedDefs off c) }
        { target := remapTarget f.target, args := f.args.map (loopMapArg clonedDefs off c) }
  | .brOvf o x a b ok ovf =>
      .brOvf o (loopMapReg clonedDefs off c x) (loopMapArg clonedDefs off c a)
        (loopMapArg clonedDefs off c b)
        { target := remapTarget ok.target, args := ok.args.map (loopMapArg clonedDefs off c) }
        { target := remapTarget ovf.target, args := ovf.args.map (loopMapArg clonedDefs off c) }
  | .ret as => .ret (as.map (loopMapArg clonedDefs off c))
  | .tail f as => .tail f (as.map (loopMapArg clonedDefs off c))
  | .fail r => .fail r
  | .trap => .trap

/-! ## 1. `U`-way bounded loop unrolling (`unrollLoopSite`) -/

/-- Build the `U`-way unrolled (when `peel? = none`) or 1-iteration peel+split (when
`peel? = some (fastBacks, guard?)` with `U = 3`) function for validated loop
`(h, nodes, leafExits, nonLeafExits)`.
Layout:
- `[0 .. maxNode]`: original prefix/copy-0 blocks (`nodes` back-edges redirected to copy 1
  for unrolling, or for peel+split: `fastBacks` to `disp` / copy 2 and others to copy 1;
  non-leaf exits redirected to copy-0 trampolines at `cut .. cut + T - 1`).
- `[cut .. cut + T - 1]`: copy-0 trampolines for `nonLeafExits`.
- For each `c ∈ {1, ..., U - 1}` (block stride `S = K + E + T`):
  - `K` cloned loop blocks (`nodes`; for peel+split, copy 1 is cold slow loop looping to
    copy 1, and copy 2 is hot fast loop looping to copy 2),
  - `E` cloned leaf exit blocks (`leafExits`),
  - `T` trampolines for `nonLeafExits`.
- `[cut + delta .. n + delta - 1]`: shifted suffix blocks (original `cut .. n - 1`).
- `[n + delta .. n + delta + 2]` (only when `peel? = some (_, some (gReg, bound))`):
  optional pure-register dispatch `[disp, slowHop, fastHop]` guarding `gReg < bound`. -/
def buildUnrolledFunc (F : Func) (h : Label) (nodes leafExits nonLeafExits : List Label)
    (U : Nat) (off : VReg) (peel? : Option (List Label × Option (VReg × Word)) := none) : Func :=
  let maxNode := nodes.getLastD h
  let cut := maxNode + 1
  let K := nodes.length
  let E := leafExits.length
  let T := nonLeafExits.length
  let copyStride := K + E + T
  let delta := T + (U - 1) * copyStride
  let tailDispBase := F.blocks.size + delta
  let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
  let nodeSet := Src.NatSet.ofList nodes
  let copyNodeBase (c : Nat) : Label := cut + T + (c - 1) * copyStride
  let copyExitBase (c : Nat) : Label := copyNodeBase c + K
  let copyTrampBase (c : Nat) : Label :=
    if c == 0 then cut else copyNodeBase c + K + E
  let remapOrig (L : Label) : Label := if L < cut then L else L + delta
  let remapCopyTarget (c : Nat) (srcBlk tgt : Label) : Label :=
    if tgt == h then
      match peel? with
      | none => if c + 1 < U then copyNodeBase (c + 1) else h
      | some (fastBacks, guard?) =>
          if c == 0 then
            if fastBacks.contains srcBlk then
              if guard?.isSome then tailDispBase else copyNodeBase 2
            else copyNodeBase 1
          else copyNodeBase c
    else if nodeSet.contains tgt then
      if c == 0 then tgt
      else match listIndexOf nodes tgt with
      | some idx => copyNodeBase c + idx
      | none => tgt
    else
      match listIndexOf leafExits tgt with
      | some eidx => if c == 0 then remapOrig tgt else copyExitBase c + eidx
      | none =>
          match listIndexOf nonLeafExits tgt with
          | some tidx => copyTrampBase c + tidx
          | none => remapOrig tgt
  let prefixBlks : List Block :=
    (List.range cut).map fun b =>
      let blk := F.blocks[b]!
      if nodeSet.contains b then
        { blk with term := mapLoopTerm clonedDefs off 0 (remapCopyTarget 0 b) blk.term }
      else
        { blk with term := blk.term.setEdges (blk.term.edges.map fun e => { e with target := remapOrig e.target }) }
  let trampRegBase (c : Nat) : VReg := U * off + c * (T * off)
  let copy0Tramps : List Block := buildTrampBlocks F nonLeafExits delta (trampRegBase 0) off
  let copiesBlks : List Block :=
    (List.range (U - 1)).flatMap fun ci =>
      let c := ci + 1
      let cNodes : List Block := nodes.map fun b =>
        let blk := F.blocks[b]!
        let coldFlag := match peel? with
          | some _ => if c == 1 then true else blk.cold
          | none => blk.cold
        { params := blk.params.map (loopMapReg clonedDefs off c)
          body := blk.body.map (loopMapStmt clonedDefs off c)
          term := mapLoopTerm clonedDefs off c (remapCopyTarget c b) blk.term
          cold := coldFlag }
      let cExits : List Block := leafExits.map fun b =>
        let blk := F.blocks[b]!
        { params := blk.params.map (loopMapReg clonedDefs off c)
          body := blk.body.map (loopMapStmt clonedDefs off c)
          term := mapLoopTerm clonedDefs off c (fun l => l) blk.term
          cold := blk.cold }
      let cTramps : List Block := buildTrampBlocks F nonLeafExits delta (trampRegBase c) off
      cNodes ++ cExits ++ cTramps
  let suffixBlks : List Block :=
    (List.range (F.blocks.size - cut)).map fun d =>
      let blk := F.blocks[cut + d]!
      { blk with term := blk.term.setEdges (blk.term.edges.map fun e => { e with target := remapOrig e.target }) }
  let dispBlks : List Block :=
    match peel? with
    | some (_, some (gReg, bound)) =>
        let hBlk := F.blocks[h]!
        let dispRegBase := U * off + U * (T * off)
        let dispParams := (List.range hBlk.params.length).map (dispRegBase + ·)
        let slowHopLbl := tailDispBase + 1
        let fastHopLbl := tailDispBase + 2
        [ { params := dispParams
            body := #[]
            term := .br .ult .w64 (.v gReg) (.imm bound)
              { target := fastHopLbl, args := [] } { target := slowHopLbl, args := [] }
            cold := hBlk.cold },
          { params := []
            body := #[]
            term := .jump { target := copyNodeBase 1, args := dispParams.map .v }
            cold := true },
          { params := []
            body := #[]
            term := .jump { target := copyNodeBase 2, args := dispParams.map .v }
            cold := hBlk.cold } ]
    | _ => []
  { F with blocks := (prefixBlks ++ copy0Tramps ++ copiesBlks ++ suffixBlks ++ dispBlks).toArray }

/-- Collect `(nodes, leafExits, nonLeafExits)` for natural loop header `h` in `F`. -/
def classifyLoopExits (F : Func) (h : Label) :
    Option (List Label × List Label × List Label) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then none
  else
    let doms := F.dominators
    let preds := F.preds
    let backSrcs := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
    if backSrcs.isEmpty then none
    else
      let nodeSet0 := naturalLoopNodes n preds h backSrcs
      let nodes0 := (List.range n).filter nodeSet0.contains
      let maxNode0 := nodes0.getLastD h
      let cut0 := maxNode0 + 1
      -- Absorb internal forward-only exit DAG blocks `t ∈ (h, cut0)` (e.g. `brOvf -> ret, fail`)
      -- whose predecessors are all inside `nodeSet` and whose outgoing edges are strictly forward
      -- (`t < e.target`), so their terminal leaves (`ret`/`fail`/`trap`) classify cleanly as `leafExits`.
      let absorbOnce (ns : Src.NatSet) : Src.NatSet :=
        (List.range cut0).foldl (init := ns) fun s t =>
          if t ≤ h || s.contains t then s
          else match F.blocks[t]? with
          | none => s
          | some blk =>
              let ps := preds[t]!
              if !blk.term.edges.isEmpty && !ps.isEmpty &&
                 ps.all (fun p => s.contains p) &&
                 blk.term.edges.all (fun e => decide (t < e.target)) then
                s.insert t
              else s
      let rec absorbLoop : Nat → Src.NatSet → Src.NatSet
        | 0, s => s
        | fuel + 1, s =>
            let s' := absorbOnce s
            if s'.toList == s.toList then s else absorbLoop fuel s'
      let nodeSet := absorbLoop 8 nodeSet0
      let nodes := (List.range n).filter nodeSet.contains
      let maxNode := nodes.getLastD h
      let cut := maxNode + 1
      let exitTargets : List Label :=
        ((nodes.flatMap fun b =>
            match F.blocks[b]? with
            | some blk => blk.term.edges.map (·.target)
            | none => []).filter fun t => !nodeSet.contains t).eraseDups.mergeSort (· ≤ ·)
      let leafExits := exitTargets.filter fun t =>
        match F.blocks[t]? with
        | some blk => blk.term.edges.isEmpty
        | none => false
      let nonLeafExits := exitTargets.filter fun t =>
        match F.blocks[t]? with
        | some blk => !blk.term.edges.isEmpty && decide (cut ≤ t)
        | none => false
      some (nodes, leafExits, nonLeafExits)

/-- Unroll the natural loop at `(fi, h)` by factor `U ≥ 2` if all soundness preconditions hold. -/
def unrollLoopSite (p : Program) (fi : FunId) (h : Label) (U : Nat) : Option Program :=
  if U < 2 then none
  else match p.funcs[fi]? with
  | none => none
  | some F =>
      match classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let off := nextFreshVReg F
          let availMap := computeLoopAvail F h nodes leafExits
          if loopCloneOk F h nodes leafExits nonLeafExits off availMap then
            let F' := buildUnrolledFunc F h nodes leafExits nonLeafExits U off
            some { p with funcs := p.funcs.set! fi F' }
          else none

/-- Checked single-site loop unrolling preserving `WellFormed`. -/
def unrollLoopSiteChecked (p : Program) (fi : FunId) (h : Label) (U : Nat) : Program × Bool :=
  match unrollLoopSite p fi h U with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-- Check that an optional pure-register guard `(gReg, _)` for `peelSplitLoopSite` is guaranteed
defined in Copy 0 at the end of every block in `fastBacks` (via `availMap`). -/
def peelSplitGuardOk (F : Func) (nodes leafExits : List Label) (fastBacks : List Label)
    (guard? : Option (VReg × Word)) (off : VReg) (availMap : Array Src.NatSet) : Bool :=
  match guard? with
  | none => true
  | some (gReg, _) =>
      let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
      let nodeSet := Src.NatSet.ofList nodes
      decide (gReg < off) &&
      clonedDefs.contains gReg &&
      fastBacks.all fun b =>
        nodeSet.contains b &&
        match F.blocks[b]?, availMap[b]? with
        | some blk, some av0 =>
            match checkStmtsAvail clonedDefs av0 blk.body.toList with
            | none => false
            | some av1 =>
                let av2 := blk.term.defs.foldl (fun a x => a.insert x) av1
                av2.contains gReg
        | _, _ => false

/-- Peel 1 iteration of natural loop `(fi, h)` and split into a cold slow loop (Copy 1) and
hot fast loop (Copy 2) entered exclusively from `fastBacks` (optionally gated on a pure
register upper-bound guard `gReg < bound` with zero speculative loads). -/
def peelSplitLoopSite (p : Program) (fi : FunId) (h : Label)
    (fastBacks : List Label) (guard? : Option (VReg × Word) := none) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let off := nextFreshVReg F
          let availMap := computeLoopAvail F h nodes leafExits
          if loopCloneOk F h nodes leafExits nonLeafExits off availMap &&
             peelSplitGuardOk F nodes leafExits fastBacks guard? off availMap then
            let F' := buildUnrolledFunc F h nodes leafExits nonLeafExits 3 off (some (fastBacks, guard?))
            some { p with funcs := p.funcs.set! fi F' }
          else none

/-- Checked single-site peel+split loop transform preserving `WellFormed`. -/
def peelSplitLoopSiteChecked (p : Program) (fi : FunId) (h : Label)
    (fastBacks : List Label) (guard? : Option (VReg × Word) := none) : Program × Bool :=
  match peelSplitLoopSite p fi h fastBacks guard? with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-! ## 2. Odd-fixnum loop versioning (`versionOddLoopSite`) -/

/-- Build a pure left-folded bitwise-AND chain over `regs` using fresh registers starting at
`nextReg`, returning `(stmts, finalTestReg)`. -/
def buildDispAndChainAux (accReg nextReg : VReg) : List VReg → List Stmt × VReg
  | [] => ([], accReg)
  | r :: rest =>
      let (ss, finalReg) := buildDispAndChainAux nextReg (nextReg + 1) rest
      (.assign nextReg (.bin .and .w64 (.v accReg) (.v r)) :: ss, finalReg)

/-- Build the dispatch-block bitwise-AND body and final test register for a non-empty list `regs`. -/
def buildDispAndChain (regs : List VReg) (andBase : VReg) : List Stmt × VReg :=
  match regs with
  | [] => ([], andBase)
  | [r] => ([], r)
  | r0 :: rest => buildDispAndChainAux r0 andBase rest

/-- Additional decidable check for `versionOddLoopSite`:
- at least one tested register in `testParamIdxs` or `outerTestRegs`,
- every `idx ∈ testParamIdxs` satisfies `idx < h.params.length`,
- every `r ∈ outerTestRegs` is a function parameter `< off` not redefined in `clonedDefs`,
- every outside predecessor `u ∉ nodes` of `h` satisfies `u < h` or `cut ≤ u` (so redirecting
  `u → h` to `disp = cut` preserves the forward/backward clock direction of `u → disp`!). -/
def versionOddLoopOk (F : Func) (h : Label) (nodes leafExits nonLeafExits : List Label)
    (testParamIdxs : List Nat) (outerTestRegs : List VReg) (off : VReg)
    (availMap : Array Src.NatSet) : Bool :=
  let maxNode := nodes.getLastD h
  let cut := maxNode + 1
  let nodeSet := Src.NatSet.ofList nodes
  let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
  loopCloneOk F h nodes leafExits nonLeafExits off availMap &&
  !(testParamIdxs.isEmpty && outerTestRegs.isEmpty) &&
  (match F.blocks[h]? with
   | some hBlk => testParamIdxs.all fun i => decide (i < hBlk.params.length)
   | none => false) &&
  outerTestRegs.all (fun r => F.params.contains r && decide (r < off) && !clonedDefs.contains r) &&
  (List.range F.blocks.size).all fun u =>
    if nodeSet.contains u then true
    else match F.blocks[u]? with
    | none => false
    | some blk =>
        blk.term.edges.all fun e =>
          e.target != h || decide (u < h) || decide (cut ≤ u)

/-- Build the odd-fixnum versioned function for loop `(h, nodes)`.
Layout:
- `[0 .. maxNode]`: original prefix & slow loop (outside edges `u → h` redirected to `disp = cut`;
  slow loop non-leaf exits redirected to `slowTramps`).
- `cut`: `disp` (computes bitwise-AND of all `outerTestRegs` and `dispParams[testParamIdxs]`,
  then `br .tnz testReg, 1 -> fastHop, slowHop`).
- `cut + 1`: `slowHop` (`jump h(dispParams)`).
- `cut + 2`: `fastHop` (`jump fastBase(dispParams)`).
- `cut + 3 .. cut + 3 + T - 1`: `slowTramps`.
- `fastBase = cut + 3 + T`: `K` fast loop blocks (whose back-edges to `h` re-enter `disp = cut`
  so an overflowed BigNat return automatically deoptimizes to the slow loop while keeping every
  fast-header variable provably odd!) + `E` fast leaf exits + `T` fast trampolines.
- `[cut + delta .. n + delta - 1]`: shifted suffix blocks. -/
def buildVersionedOddFunc (F : Func) (h : Label) (nodes leafExits nonLeafExits : List Label)
    (testParamIdxs : List Nat) (outerTestRegs : List VReg) (off : VReg) : Func :=
  let maxNode := nodes.getLastD h
  let cut := maxNode + 1
  let K := nodes.length
  let E := leafExits.length
  let T := nonLeafExits.length
  let dispLbl := cut
  let slowHopLbl := cut + 1
  let fastHopLbl := cut + 2
  let slowTrampBase := cut + 3
  let fastNodeBase := cut + 3 + T
  let fastExitBase := fastNodeBase + K
  let fastTrampBase := fastExitBase + E
  let delta := 3 + T + K + E + T
  let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
  let nodeSet := Src.NatSet.ofList nodes
  let hBlk := F.blocks[h]!
  let dispParams := (List.range hBlk.params.length).map (2 * off + ·)
  let andBase := max (2 * off + hBlk.params.length) (3 * off + 2 * T * off)
  let testRegs := outerTestRegs ++ testParamIdxs.map (fun i => dispParams[i]?.getD (2 * off))
  let (dispBody, testReg) := buildDispAndChain testRegs andBase
  let dispBlk : Block :=
    { params := dispParams
      body := dispBody.toArray
      term := .br .tnz .w64 (.v testReg) (.imm 1)
        { target := fastHopLbl, args := [] } { target := slowHopLbl, args := [] }
      cold := hBlk.cold }
  let slowHopBlk : Block :=
    { params := []
      body := #[]
      term := .jump { target := h, args := dispParams.map .v }
      cold := true }
  let fastHopBlk : Block :=
    { params := []
      body := #[]
      term := .jump { target := fastNodeBase, args := dispParams.map .v }
      cold := hBlk.cold }
  let remapOrig (L : Label) : Label := if L < cut then L else L + delta
  let remapOutside (tgt : Label) : Label :=
    if tgt == h then dispLbl else remapOrig tgt
  let remapSlowTarget (tgt : Label) : Label :=
    if tgt == h || nodeSet.contains tgt then tgt
    else match listIndexOf nonLeafExits tgt with
    | some tidx => slowTrampBase + tidx
    | none => remapOrig tgt
  let remapFastTarget (tgt : Label) : Label :=
    if tgt == h then dispLbl
    else if nodeSet.contains tgt then
      match listIndexOf nodes tgt with
      | some idx => fastNodeBase + idx
      | none => tgt
    else match listIndexOf leafExits tgt with
    | some eidx => fastExitBase + eidx
    | none =>
        match listIndexOf nonLeafExits tgt with
        | some tidx => fastTrampBase + tidx
        | none => remapOrig tgt
  let prefixBlks : List Block :=
    (List.range cut).map fun b =>
      let blk := F.blocks[b]!
      if nodeSet.contains b then
        { blk with term := mapLoopTerm clonedDefs off 0 remapSlowTarget blk.term, cold := true }
      else
        { blk with term := blk.term.setEdges (blk.term.edges.map fun e => { e with target := remapOutside e.target }) }
  let slowTramps := buildTrampBlocks F nonLeafExits delta (3 * off) off
  let fastTramps := buildTrampBlocks F nonLeafExits delta (3 * off + T * off) off
  let fastNodes : List Block := nodes.map fun b =>
    let blk := F.blocks[b]!
    { params := blk.params.map (loopMapReg clonedDefs off 1)
      body := blk.body.map (loopMapStmt clonedDefs off 1)
      term := mapLoopTerm clonedDefs off 1 remapFastTarget blk.term
      cold := blk.cold }
  let fastExits : List Block := leafExits.map fun b =>
    let blk := F.blocks[b]!
    { params := blk.params.map (loopMapReg clonedDefs off 1)
      body := blk.body.map (loopMapStmt clonedDefs off 1)
      term := mapLoopTerm clonedDefs off 1 (fun l => l) blk.term
      cold := blk.cold }
  let suffixBlks : List Block :=
    (List.range (F.blocks.size - cut)).map fun d =>
      let blk := F.blocks[cut + d]!
      { blk with term := blk.term.setEdges (blk.term.edges.map fun e => { e with target := remapOutside e.target }) }
  { F with
    blocks := (prefixBlks ++ [dispBlk, slowHopBlk, fastHopBlk] ++ slowTramps ++
      fastNodes ++ fastExits ++ fastTramps ++ suffixBlks).toArray }

/-- Specialize natural loop `(fi, h)` on `outerTestRegs` and `h.params[testParamIdxs]` being odd. -/
def versionOddLoopSite (p : Program) (fi : FunId) (h : Label)
    (testParamIdxs : List Nat) (outerTestRegs : List VReg := []) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let off := nextFreshVReg F
          let availMap := computeLoopAvail F h nodes leafExits
          if versionOddLoopOk F h nodes leafExits nonLeafExits testParamIdxs outerTestRegs off availMap then
            let F' := buildVersionedOddFunc F h nodes leafExits nonLeafExits testParamIdxs outerTestRegs off
            some { p with funcs := p.funcs.set! fi F' }
          else none

/-- Checked single-site odd-loop versioning preserving `WellFormed`. -/
def versionOddLoopSiteChecked (p : Program) (fi : FunId) (h : Label)
    (testParamIdxs : List Nat) (outerTestRegs : List VReg := []) : Program × Bool :=
  match versionOddLoopSite p fi h testParamIdxs outerTestRegs with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-! ## 3. Odd-fixnum entry function versioning (`versionOddFuncSite`) -/

/-- Shift non-parameter registers `< off` to `off + x`, keeping function parameters fixed. -/
def fastMapReg (paramSet : Src.NatSet) (off : Nat) (x : VReg) : VReg :=
  if paramSet.contains x then x else off + x

def fastMapArg (paramSet : Src.NatSet) (off : Nat) : Arg → Arg
  | .v x => .v (fastMapReg paramSet off x)
  | .imm w => .imm w

def fastMapBase (paramSet : Src.NatSet) (off : Nat) : Base → Base
  | .v x => .v (fastMapReg paramSet off x)
  | .ctx => .ctx

def fastMapAddr (paramSet : Src.NatSet) (off : Nat) (m : Addr) : Addr :=
  { m with
    base := m.base.map (fastMapBase paramSet off)
    index := m.index.map fun (x, s) => (fastMapReg paramSet off x, s) }

def fastMapRhs (paramSet : Src.NatSet) (off : Nat) : Rhs → Rhs
  | .arg a => .arg (fastMapArg paramSet off a)
  | .bin o w a b => .bin o w (fastMapArg paramSet off a) (fastMapArg paramSet off b)
  | .load w e m => .load w e (fastMapAddr paramSet off m)
  | .addr m => .addr (fastMapAddr paramSet off m)
  | .select cond w a b t f =>
      .select cond w (fastMapArg paramSet off a) (fastMapArg paramSet off b)
        (fastMapArg paramSet off t) (fastMapArg paramSet off f)
  | .test cond w a b =>
      .test cond w (fastMapArg paramSet off a) (fastMapArg paramSet off b)
  | .bsr64 a => .bsr64 (fastMapArg paramSet off a)

def fastMapLimb (paramSet : Src.NatSet) (off : Nat) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (fastMapArg paramSet off a) (fastMapArg paramSet off b)
  | .divWide64 hi lo d =>
      .divWide64 (fastMapArg paramSet off hi) (fastMapArg paramSet off lo)
        (fastMapArg paramSet off d)
  | .addCarry64 a b cin =>
      .addCarry64 (fastMapArg paramSet off a) (fastMapArg paramSet off b)
        (fastMapArg paramSet off cin)
  | .subBorrow64 a b bin =>
      .subBorrow64 (fastMapArg paramSet off a) (fastMapArg paramSet off b)
        (fastMapArg paramSet off bin)
  | .mulAddCarry64 a b acc carry =>
      .mulAddCarry64 (fastMapArg paramSet off a) (fastMapArg paramSet off b)
        (fastMapArg paramSet off acc) (fastMapArg paramSet off carry)

def fastMapStmt (paramSet : Src.NatSet) (off : Nat) : Stmt → Stmt
  | .assign x r => .assign (fastMapReg paramSet off x) (fastMapRhs paramSet off r)
  | .limb r1 r2 op =>
      .limb (fastMapReg paramSet off r1) (fastMapReg paramSet off r2)
        (fastMapLimb paramSet off op)
  | .store w m a =>
      .store w (fastMapAddr paramSet off m) (fastMapArg paramSet off a)
  | .call rs f as =>
      .call (rs.map (fastMapReg paramSet off)) f (as.map (fastMapArg paramSet off))

def fastMapTerm (paramSet : Src.NatSet) (off lblShift : Nat) : Term → Term
  | .jump e =>
      .jump { target := e.target + lblShift, args := e.args.map (fastMapArg paramSet off) }
  | .br cond w a b t f =>
      .br cond w (fastMapArg paramSet off a) (fastMapArg paramSet off b)
        { target := t.target + lblShift, args := t.args.map (fastMapArg paramSet off) }
        { target := f.target + lblShift, args := f.args.map (fastMapArg paramSet off) }
  | .brOvf o x a b ok ovf =>
      .brOvf o (fastMapReg paramSet off x) (fastMapArg paramSet off a) (fastMapArg paramSet off b)
        { target := ok.target + lblShift, args := ok.args.map (fastMapArg paramSet off) }
        { target := ovf.target + lblShift, args := ovf.args.map (fastMapArg paramSet off) }
  | .ret as => .ret (as.map (fastMapArg paramSet off))
  | .tail f as => .tail f (as.map (fastMapArg paramSet off))
  | .fail r => .fail r
  | .trap => .trap

/-- Decidable soundness check for odd-entry function versioning (`versionOddFuncSite`). -/
def versionOddFuncOk (F : Func) (oddParams : List VReg) (off : VReg) : Bool :=
  let M := F.blocks.size
  let paramSet := Src.NatSet.ofList F.params
  0 < M &&
  !oddParams.isEmpty &&
  (match F.blocks[0]? with | some b0 => b0.params.isEmpty | none => false) &&
  funcRegsLt F off &&
  oddParams.all (fun r => F.params.contains r) &&
  F.blocks.toList.all (fun b =>
    b.params.all (fun x => !paramSet.contains x) &&
    b.body.toList.all (fun s => s.defs.all (fun x => !paramSet.contains x)) &&
    b.term.defs.all (fun x => !paramSet.contains x) &&
    b.term.edges.all (fun e => decide (0 < e.target) && decide (e.target < M)))

/-- Build the odd-entry versioned function for `F`:
- Block `0`: entry dispatch computing bitwise-AND of `oddParams` (in fresh regs `≥ 2 * off`)
  and branching `br .tnz testReg, 1 -> M + 1 (fast), 1 (slow)`.
- Blocks `[1 .. M]`: cold original body (`target ↦ target + 1`).
- Blocks `[M + 1 .. 2 * M]`: cloned hot body (`fastMapReg`, `target ↦ target + M + 1`) where
  every parameter in `oddParams` is provably odd on entry so `runLocalAt` eliminates all RC
  scalar tag checks and dead heap/drop branches! -/
def buildVersionedOddFuncEntry (F : Func) (oddParams : List VReg) (off : VReg) : Func :=
  let M := F.blocks.size
  let paramSet := Src.NatSet.ofList F.params
  let (dispBody, testReg) := buildDispAndChain oddParams (2 * off)
  let dispBlk : Block :=
    { params := []
      body := dispBody.toArray
      term := .br .tnz .w64 (.v testReg) (.imm 1)
        { target := M + 1, args := [] } { target := 1, args := [] }
      cold := false }
  let slowBlks : List Block :=
    F.blocks.toList.map fun blk =>
      { blk with
        term := blk.term.setEdges (blk.term.edges.map fun e => { e with target := e.target + 1 })
        cold := true }
  let fastBlks : List Block :=
    F.blocks.toList.map fun blk =>
      { params := blk.params.map (fastMapReg paramSet off)
        body := blk.body.map (fastMapStmt paramSet off)
        term := fastMapTerm paramSet off (M + 1) blk.term
        cold := blk.cold }
  { F with blocks := (dispBlk :: slowBlks ++ fastBlks).toArray }

/-- Specialize function `fi` on `oddParams` being odd at function entry. -/
def versionOddFuncSite (p : Program) (fi : FunId) (oddParams : List VReg) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      let off := nextFreshVReg F
      if versionOddFuncOk F oddParams off then
        let F' := buildVersionedOddFuncEntry F oddParams off
        some { p with funcs := p.funcs.set! fi F' }
      else none

/-- Checked single-site odd-entry function versioning preserving `WellFormed`. -/
def versionOddFuncSiteChecked (p : Program) (fi : FunId) (oddParams : List VReg) : Program × Bool :=
  match versionOddFuncSite p fi oddParams with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-! ## Heuristic site pickers -/

/-- Compute the set of registers whose parity flows from `p` through copies, even/constant
shifts (`add`/`sub`/`xor`/`addr`), and block-parameter edges inside blocks `lbls`. -/
private def parityFlowSet (F : Func) (lbls : List Label) (p : VReg) : Src.NatSet :=
  let stepOnce (s0 : Src.NatSet) : Src.NatSet :=
    lbls.foldl (init := s0) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          let acc1 := blk.body.foldl (init := acc) fun s st =>
            match st with
            | .assign x (.arg (.v a)) =>
                if s.contains a then s.insert x else s
            | .assign x (.bin .add .w64 (.v a) (.imm _))
            | .assign x (.bin .add .w64 (.imm _) (.v a))
            | .assign x (.bin .sub .w64 (.v a) (.imm _))
            | .assign x (.bin .xor .w64 (.v a) (.imm _))
            | .assign x (.bin .xor .w64 (.imm _) (.v a)) =>
                if s.contains a then s.insert x else s
            | .assign x (.addr m) =>
                match m.base, m.index with
                | some (.v a), none => if s.contains a then s.insert x else s
                | _, _ => s
            | _ => s
          let acc2 := match blk.term with
            | .brOvf .addC x (.v a) (.imm _) _ _
            | .brOvf .addC x (.imm _) (.v a) _ _
            | .brOvf .subB x (.v a) (.imm _) _ _ =>
                if acc1.contains a then acc1.insert x else acc1
            | _ => acc1
          blk.term.edges.foldl (init := acc2) fun s e =>
            match F.blocks[e.target]? with
            | none => s
            | some tBlk =>
                (tBlk.params.zip e.args).foldl (init := s) fun s' (tp, arg) =>
                  match arg with
                  | .v a => if s'.contains a then s'.insert tp else s'
                  | .imm _ => s'
  let rec loop : Nat → Src.NatSet → Src.NatSet
    | 0, s => s
    | fuel + 1, s =>
        let s' := stepOnce s
        if s'.toList == s.toList then s else loop fuel s'
  loop 4 (Src.NatSet.ofList [p])

/-- Whether any register in `flowSet` is used as the base of a non-RC heap load/store
(displacement `≠ 4`), distinguishing heap-cell pointers (`List`/`Tree`) from tagged scalars (`Nat`). -/
private def flowHasNonRcDeref (F : Func) (lbls : List Label) (flowSet : Src.NatSet) : Bool :=
  lbls.any fun b =>
    match F.blocks[b]? with
    | none => false
    | some blk =>
        blk.body.any fun st =>
          match st with
          | .assign _ (.load _ _ m) | .store _ m _ =>
              match m.base with
              | some (.v r) => flowSet.contains r && m.disp != 4
              | _ => false
          | _ => false

/-- Whether a function parameter `p` is a tagged scalar (`Nat`) tested by RC/tag checks
(`br .tz/.tnz _ 1`), used in scalar arithmetic/ordering, and never dereferenced as a heap cell. -/
private def funcParamNeedsOddVersion (F : Func) (p : VReg) : Bool :=
  let allLbls := List.range F.blocks.size
  let flowSet := parityFlowSet F allLbls p
  if flowHasNonRcDeref F allLbls flowSet then false
  else
    let andOfFlow : Src.NatSet := allLbls.foldl (init := flowSet) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          blk.body.foldl (init := acc) fun s st =>
            match st with
            | .assign x (.bin .and .w64 (.v a) (.v b')) =>
                if s.contains a || s.contains b' then s.insert x else s
            | _ => s
    let hasTagTest := allLbls.any fun b =>
      match F.blocks[b]? with
      | none => false
      | some blk =>
          !blk.cold &&
          match blk.term with
          | .br .tz .w64 (.v r) (.imm 1) _ _ | .br .tnz .w64 (.v r) (.imm 1) _ _
          | .br .tz .w64 (.imm 1) (.v r) _ _ | .br .tnz .w64 (.imm 1) (.v r) _ _ =>
              andOfFlow.contains r
          | _ => false
    let argInFlow : Arg → Bool
      | .v r => flowSet.contains r
      | .imm _ => false
    let hasScalarArith := allLbls.any fun b =>
      match F.blocks[b]? with
      | none => false
      | some blk =>
          !blk.cold &&
          (blk.body.any (fun st =>
            match st with
            | .assign _ (.bin o .w64 a b') =>
                (o == .add || o == .sub || o == .mul || o == .shr || o == .udiv || o == .urem) &&
                (argInFlow a || argInFlow b')
            | .assign _ (.addr m) =>
                m.disp != 0 &&
                match m.base with
                | some (.v r) => flowSet.contains r
                | _ => false
            | _ => false) ||
          match blk.term with
          | .brOvf _ _ a b' _ _ => argInFlow a || argInFlow b'
          | .br c .w64 a b' _ _ =>
              (c == .ult || c == .ule || c == .ugt || c == .uge) &&
              (argInFlow a || argInFlow b')
          | _ => false)
    let hasTaggedIdxUse := allLbls.any fun b =>
      match F.blocks[b]? with
      | none => false
      | some blk =>
          !blk.cold &&
          blk.body.any fun st =>
            match st with
            | .assign _ (.bin .shr .w64 (.v r) (.imm 1))
            | .assign _ (.bin .sub .w64 (.v r) (.imm 1)) => flowSet.contains r
            | _ => false
    (hasTagTest || hasTaggedIdxUse) && hasScalarArith

/-- Find an eligible function `F` and its odd-scalar parameters for entry-level odd versioning. -/
def findVersionOddFuncSite (F : Func) : Option (List VReg) :=
  let n := F.blocks.size
  if n ≤ 1 || n > 100 || F.params.isEmpty || F.params.length > 6 then none
  else
    let oddParams := (F.params.filter (funcParamNeedsOddVersion F)).eraseDups
    if oddParams.isEmpty then none
    else
      let off := nextFreshVReg F
      if versionOddFuncOk F oddParams off then some oddParams else none

/-- Whether a loop body contains a tag test (`br .tz/.tnz _ 1`) on parameter `p` (or a parity-derived
or `&&&`-combined register), and `p` is not dereferenced as a heap cell (`disp ≠ 4`). -/
private def loopTestsTagOnParam (F : Func) (nodes : List Label) (p : VReg) : Bool :=
  let flowSet := parityFlowSet F nodes p
  if flowHasNonRcDeref F nodes flowSet then false
  else
    let andOfP : Src.NatSet := nodes.foldl (init := flowSet) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          blk.body.foldl (init := acc) fun s st =>
            match st with
            | .assign x (.bin .and .w64 (.v a) (.v b')) =>
                if s.contains a || s.contains b' then s.insert x else s
            | _ => s
    nodes.any fun b =>
      match F.blocks[b]? with
      | none => false
      | some blk =>
          !blk.cold &&
          match blk.term with
          | .br .tz .w64 (.v r) (.imm 1) _ _ | .br .tnz .w64 (.v r) (.imm 1) _ _
          | .br .tz .w64 (.imm 1) (.v r) _ _ | .br .tnz .w64 (.imm 1) (.v r) _ _ =>
              andOfP.contains r
          | _ => false

/-- Find an eligible natural loop `(h, testParamIdxs, outerTestRegs)` in `F` for odd-fixnum versioning.
Tests ALL header parameters and function parameters involved in `--bignat` or RC scalar tag checks
inside the loop! -/
def findVersionOddLoopSite (F : Func) : Option (Label × List Nat × List VReg) :=
  let n := F.blocks.size
  if n ≤ 1 || n > 180 then none
  else
    -- Prefer innermost hot loops first (including tight array/limb loops with stores)
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let loopStmts := nodes.foldl (fun acc b => acc + (F.blocks[b]?.map (·.body.size)).getD 0) 0
          if nodes.length > 48 || loopStmts > 128 then none
          else
            let off := nextFreshVReg F
            let availMap := computeLoopAvail F h nodes leafExits
            let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
            match F.blocks[h]? with
            | none => none
            | some hBlk =>
                if hBlk.cold then none
                else
                  let paramIdxs := hBlk.params.zipIdx.filterMap fun (p, idx) =>
                    if loopTestsTagOnParam F nodes p then some idx else none
                  let outerRegs := (F.params.filter fun r =>
                    !clonedDefs.contains r && loopTestsTagOnParam F nodes r).eraseDups
                  if !(paramIdxs.isEmpty && outerRegs.isEmpty) &&
                     versionOddLoopOk F h nodes leafExits nonLeafExits paramIdxs outerRegs off availMap then
                    some (h, paramIdxs, outerRegs)
                  else none

/-- Find an eligible hot array/header natural loop `(h, fastBacks, guard?)` in `F` for
1-iteration peeling + fast/slow loop splitting so invariant header/uniqueness checks
(`[base+2]`, `[base+4]`, `[base+8]`) hoist out of the fast loop and cold fallback calls
become unreachable inside it. -/
def findPeelSplitLoopSite (F : Func) : Option (Label × List Label × Option (VReg × Word)) :=
  let n := F.blocks.size
  if n ≤ 1 || n > 320 then none
  else
    let doms := F.dominators
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          match F.blocks[h]? with
          | none => none
          | some hBlk =>
              if hBlk.cold then none
              else
                let loopStmts := nodes.foldl (fun acc b => acc + (F.blocks[b]?.map (·.body.size)).getD 0) 0
                let extra := nonLeafExits.length + 2 * (nodes.length + leafExits.length + nonLeafExits.length) + 3
                if nodes.length > 36 || loopStmts > 120 || n + extra > 520 then none
                else
                  -- Check if the loop has at least one cold call fallback OR repeated header checks
                  -- (`[p+2]` / `[p+4]` / `[p+8]`) with a non-cold call-free back-edge!
                  let hasColdCall := nodes.any fun b =>
                    match F.blocks[b]? with
                    | some blk => blk.cold && blk.body.any (fun | .call .. => true | _ => false)
                    | none => false
                  let hasHdrLoad (p : VReg) : Bool :=
                    nodes.any fun b =>
                      match F.blocks[b]? with
                      | some blk =>
                          !blk.cold && blk.body.any fun
                            | .assign _ (.load .w16 .zero { base := some (.v r), index := none, disp := 2 }) => r == p
                            | .assign _ (.load .w32 .zero { base := some (.v r), index := none, disp := 4 }) => r == p
                            | .assign _ (.load .w64 .zero { base := some (.v r), index := none, disp := 8 }) => r == p
                            | _ => false
                      | none => false
                  let hasIndexedStore (p : VReg) : Bool :=
                    nodes.any fun b =>
                      match F.blocks[b]? with
                      | some blk =>
                          !blk.cold && blk.body.any fun
                            | .store _ { base := some (.v r), index := some _, disp := d } _ => r == p && d ≥ 24
                            | _ => false
                      | none => false
                  let needsLenGuard (p : VReg) : Bool :=
                    nodes.any fun b =>
                      match F.blocks[b]? with
                      | some blk =>
                          !blk.cold && blk.body.any fun
                            | .store _ { base := some (.v r), index := some (_, sc), disp := d } _ =>
                                r == p && d ≥ 24 && sc != .one
                            | _ => false
                      | none => false
                  let candParam? : Option (VReg × Option Nat) :=
                    (hBlk.params.zipIdx.findSome? fun (p, idx) =>
                      if hasHdrLoad p && (hasColdCall || hasIndexedStore p) then some (p, some idx) else none).orElse
                    fun _ =>
                      F.params.findSome? fun p =>
                        if hasHdrLoad p && (hasColdCall || hasIndexedStore p) then some (p, none) else none
                  match candParam? with
                  | none => none
                  | some (p, pIdx?) =>
                      let hdrCheckBlks := nodes.filter fun b =>
                        match F.blocks[b]? with
                        | some blk =>
                            !blk.cold && blk.body.any fun
                              | .assign _ (.load .w16 .zero { base := some (.v r), index := none, disp := 2 }) => r == p
                              | .assign _ (.load .w32 .zero { base := some (.v r), index := none, disp := 4 }) => r == p
                              | _ => false
                        | none => false
                      let hotBacks := nodes.filter fun b =>
                        match F.blocks[b]? with
                        | none => false
                        | some blk =>
                            !blk.cold &&
                            blk.term.edges.any (fun e => e.target == h)
                      let allGoodBacks := hotBacks.filter fun b =>
                        match F.blocks[b]? with
                        | none => false
                        | some blk =>
                            !blk.body.any (fun | .call .. => true | _ => false) &&
                            blk.term.edges.any fun e =>
                              e.target == h &&
                              match pIdx? with
                              | some idx => e.args[idx]? == some (.v p)
                              | none => true
                      let checkedBacks := allGoodBacks.filter fun b =>
                        hdrCheckBlks.any fun hb => Lir.Func.dominates doms hb b
                      -- Never split if a hot back-edge would be routed into the cold slow copy
                      -- (e.g. when a hot store and cold fallback join before the back-edge).
                      if checkedBacks.isEmpty || !hotBacks.all (fun b => allGoodBacks.contains b) then none
                      else
                        let fastBacks := checkedBacks
                        let off := nextFreshVReg F
                        let availMap := computeLoopAvail F h nodes leafExits
                        if !loopCloneOk F h nodes leafExits nonLeafExits off availMap then none
                        else
                          -- Find a dominating `len := load64 [p + 8]` available at every `fastBacks` block
                          let lenCand? : Option VReg :=
                            nodes.findSome? fun b =>
                              if !fastBacks.all (fun fb => Lir.Func.dominates doms b fb) then none
                              else match F.blocks[b]? with
                              | none => none
                              | some blk =>
                                  blk.body.toList.findSome? fun
                                    | .assign x (.load .w64 .zero { base := some (.v r), index := none, disp := 8 }) =>
                                        if r == p then some x else none
                                    | _ => none
                          let guard? : Option (VReg × Word) :=
                            match lenCand? with
                            | some lr =>
                                if peelSplitGuardOk F nodes leafExits fastBacks (some (lr, 0x0400000000000000)) off availMap then
                                  some (lr, 0x0400000000000000)
                                else none
                            | none => none
                          if needsLenGuard p && guard?.isNone then none
                          else if peelSplitGuardOk F nodes leafExits fastBacks guard? off availMap then
                            some (h, fastBacks, guard?)
                          else none

/-- Find an eligible tight call-free natural loop `(h, U)` in `F` for bounded `U`-way unrolling
(including tight array and BigNat limb loops containing `.store`). -/
def findUnrollLoopSite (F : Func) : Option (Label × Nat) :=
  let n := F.blocks.size
  if n ≤ 1 || n > 180 then none
  else
    -- Prefer innermost hot loops (descending header index)
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          match F.blocks[h]? with
          | none => none
          | some hBlk =>
              if hBlk.cold then none
              else
                let loopStmts := nodes.foldl (fun acc b => acc + (F.blocks[b]?.map (·.body.size)).getD 0) 0
                let hasCall := nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk => blk.body.any fun | .call .. => true | _ => false
                  | none => false
                if hasCall || nodes.length > 6 || loopStmts > 18 then none
                else
                  let U := if nodes.length ≤ 5 && loopStmts ≤ 12 then 4 else 2
                  let extra := nonLeafExits.length + (U - 1) * (nodes.length + leafExits.length + nonLeafExits.length)
                  if n + extra > 200 then none
                  else
                    let off := nextFreshVReg F
                    let availMap := computeLoopAvail F h nodes leafExits
                    if loopCloneOk F h nodes leafExits nonLeafExits off availMap then
                      some (h, U)
                    else none

end IxCC.Lir.Opt
