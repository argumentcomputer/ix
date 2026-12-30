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
   subsequent `Lir.Opt.runLocal` eliminates tag checks and `brOvf`) or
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

/-- Untrusted helper to compute a valid `availMap` for `(nodes, leafExits)` via bounded fixed-point
iteration (supporting both forward and backward non-header intra-loop edges). -/
def computeLoopAvail (F : Func) (h : Label) (nodes leafExits : List Label) : Array Src.NatSet :=
  let n := F.blocks.size
  let init : Array (Option Src.NatSet) := (Array.replicate n none).set! h
    (some (Src.NatSet.ofList ((F.blocks[h]?.map (·.params)).getD [])))
  let meetSet (a b : Src.NatSet) : Src.NatSet :=
    a.toList.foldl (init := .leaf) fun acc (x, _) => if b.contains x then acc.insert x else acc
  let addEdge (acc : Array (Option Src.NatSet)) (changed : Bool) (avSrc : Src.NatSet) (tgt : Label) :
      Array (Option Src.NatSet) × Bool :=
    if tgt < acc.size then
      let params := (F.blocks[tgt]?.map (·.params)).getD []
      let avIn := params.foldl (fun s x => s.insert x) avSrc
      match acc[tgt]! with
      | none => (acc.set! tgt (some avIn), true)
      | some old =>
          let m := meetSet old avIn
          if m.toList == old.toList then (acc, changed)
          else (acc.set! tgt (some m), true)
    else (acc, changed)
  let stepPass (acc0 : Array (Option Src.NatSet)) : Array (Option Src.NatSet) × Bool :=
    nodes.foldl (init := (acc0, false)) fun (acc, ch) b =>
      match acc[b]?, F.blocks[b]? with
      | some (some av0), some blk =>
          let av1 := blk.body.foldl (init := av0) fun a s => s.defs.foldl (fun m x => m.insert x) a
          let av2 := blk.term.defs.foldl (fun m x => m.insert x) av1
          blk.term.edges.foldl (init := (acc, ch)) fun (a, c) e =>
            if e.target == h then (a, c) else addEdge a c av2 e.target
      | _, _ => (acc, ch)
  let rec go : Nat → Array (Option Src.NatSet) → Array (Option Src.NatSet)
    | 0, acc => acc
    | fuel + 1, acc =>
        let (acc', ch) := stepPass acc
        if ch then go fuel acc' else acc'
  let propagated := go (nodes.length + 1) init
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
  nonLeafExits.all (fun b =>
    decide (0 < b) && decide (b < n) && !nodeSet.contains b && !leafSet.contains b) &&
  funcRegsLt F off &&
  -- Every leaf exit truly has no outgoing CFG edges
  leafExits.all (fun b =>
    match F.blocks[b]? with | some blk => blk.term.edges.isEmpty | none => false) &&
  -- All edges from `nodes` are either back-edges to `h`, intra-loop edges within `nodes`,
  -- strictly forward edges to `leafExits`, or edges to `nonLeafExits` (shifted `cut ≤ target`
  -- or backward `target ≤ b` so trampoline forwarding preserves clock direction)
  nodes.all (fun b =>
    match F.blocks[b]? with
    | none => false
    | some blk =>
        blk.term.edges.all fun e =>
          e.target == h ||
          nodeSet.contains e.target ||
          (leafSet.contains e.target && decide (b < e.target)) ||
          (nonLeafSet.contains e.target && (decide (cut ≤ e.target) || decide (e.target ≤ b)))) &&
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

/-- Build `nonLeafExits.length` 0-stmt trampoline blocks forwarding to `if x < cut then x else x + delta`
using disjoint fresh parameter registers starting at `trampRegBase`. -/
def buildTrampBlocks (F : Func) (nonLeafExits : List Label) (cut delta : Nat)
    (trampRegBase : VReg) (stride : Nat) : List Block :=
  nonLeafExits.zipIdx.map fun (x, idx) =>
    let nParams := (F.blocks[x]?.map (·.params.length)).getD 0
    let regStart := trampRegBase + idx * stride
    let ps := (List.range nParams).map (regStart + ·)
    { params := ps
      body := #[]
      term := .jump { target := if x < cut then x else x + delta, args := ps.map .v }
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

/-- Build the `U`-way unrolled function for validated loop `(h, nodes, leafExits, nonLeafExits)`.
Layout:
- `[0 .. maxNode]`: original prefix/copy-0 blocks (`nodes` back-edges redirected to copy 1;
  non-leaf exits redirected to copy-0 trampolines at `cut .. cut + T - 1`).
- `[cut .. cut + T - 1]`: copy-0 trampolines for `nonLeafExits`.
- For each `c ∈ {1, ..., U - 1}` (block stride `S = K + E + T`):
  - `K` cloned loop blocks (`nodes`),
  - `E` cloned leaf exit blocks (`leafExits`),
  - `T` trampolines for `nonLeafExits`.
- `[cut + delta .. n + delta - 1]`: shifted suffix blocks (original `cut .. n - 1`). -/
def buildUnrolledFunc (F : Func) (h : Label) (nodes leafExits nonLeafExits : List Label)
    (U : Nat) (off : VReg) : Func :=
  let maxNode := nodes.getLastD h
  let cut := maxNode + 1
  let K := nodes.length
  let E := leafExits.length
  let T := nonLeafExits.length
  let copyStride := K + E + T
  let delta := T + (U - 1) * copyStride
  let clonedDefs := collectBlocksDefs F (nodes ++ leafExits)
  let nodeSet := Src.NatSet.ofList nodes
  let copyNodeBase (c : Nat) : Label := cut + T + (c - 1) * copyStride
  let copyExitBase (c : Nat) : Label := copyNodeBase c + K
  let copyTrampBase (c : Nat) : Label :=
    if c == 0 then cut else copyNodeBase c + K + E
  let remapOrig (L : Label) : Label := if L < cut then L else L + delta
  let remapCopyTarget (c : Nat) (tgt : Label) : Label :=
    if tgt == h then
      if c + 1 < U then copyNodeBase (c + 1) else h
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
        { blk with term := mapLoopTerm clonedDefs off 0 (remapCopyTarget 0) blk.term }
      else
        { blk with
          term := blk.term.setEdges
            (blk.term.edges.map fun e => { e with target := remapOrig e.target }) }
  let trampRegBase (c : Nat) : VReg := U * off + c * (T * off)
  let copy0Tramps : List Block := buildTrampBlocks F nonLeafExits cut delta (trampRegBase 0) off
  let copiesBlks : List Block :=
    (List.range (U - 1)).flatMap fun ci =>
      let c := ci + 1
      let cNodes : List Block := nodes.map fun b =>
        let blk := F.blocks[b]!
        { params := blk.params.map (loopMapReg clonedDefs off c)
          body := blk.body.map (loopMapStmt clonedDefs off c)
          term := mapLoopTerm clonedDefs off c (remapCopyTarget c) blk.term
          cold := blk.cold }
      let cExits : List Block := leafExits.map fun b =>
        let blk := F.blocks[b]!
        { params := blk.params.map (loopMapReg clonedDefs off c)
          body := blk.body.map (loopMapStmt clonedDefs off c)
          term := mapLoopTerm clonedDefs off c (fun l => l) blk.term
          cold := blk.cold }
      let cTramps : List Block := buildTrampBlocks F nonLeafExits cut delta (trampRegBase c) off
      cNodes ++ cExits ++ cTramps
  let suffixBlks : List Block :=
    (List.range (F.blocks.size - cut)).map fun d =>
      let blk := F.blocks[cut + d]!
      { blk with
        term := blk.term.setEdges
          (blk.term.edges.map fun e => { e with target := remapOrig e.target }) }
  { F with blocks := (prefixBlks ++ copy0Tramps ++ copiesBlks ++ suffixBlks).toArray }

/-- Core loop-exit classification parameterized by `domH b` (whether `h` dominates `b`)
and precomputed `preds = F.preds`. -/
private def classifyLoopExitsCore (domH : Label → Bool) (preds : Array (List Label))
    (F : Func) (h : Label) :
    Option (List Label × List Label × List Label) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then none
  else
    let backSrcs := (preds[h]!).filter domH
    if backSrcs.isEmpty then none
    else
      let nodeSet0 := naturalLoopNodes n preds h backSrcs
      let nodes0 := (List.range n).filter nodeSet0.contains
      let maxNode0 := nodes0.getLastD h
      let cut0 := maxNode0 + 1
      -- Absorb internal exit DAG blocks `t ∈ (h, cut0)` whose predecessors are all inside
      -- `nodeSet`: forward-only blocks, 0-stmt backward jump relays staying above `h`,
      -- backward-targeted terminal leaves (so clock direction is preserved within `nodes`),
      -- and cold exit sub-DAGs whose edges stay internal, go forward, or exit backward to a
      -- non-zero non-leaf block (e.g. a slow-loop header `< h`).
      let isNonZeroNonLeaf (tgt : Label) : Bool :=
        decide (0 < tgt) &&
          match F.blocks[tgt]? with
          | some tBlk => !tBlk.term.edges.isEmpty
          | none => false
      let absorbOnce (ns : Src.NatSet) : Src.NatSet :=
        (List.range cut0).foldl (init := ns) fun s t =>
          if t ≤ h || s.contains t then s
          else match F.blocks[t]? with
          | none => s
          | some blk =>
              let ps := preds[t]!
              if !ps.isEmpty && ps.all (fun p => s.contains p) then
                if blk.term.edges.isEmpty then
                  if ps.any (fun p => decide (t ≤ p)) then s.insert t else s
                else if blk.term.edges.all (fun e => decide (t < e.target)) ||
                    (blk.body.isEmpty &&
                      match blk.term with
                      | .jump e => decide (e.target < t) && decide (h < e.target)
                      | _ => false) ||
                    (blk.cold &&
                      blk.term.edges.all (fun e =>
                        s.contains e.target || decide (t < e.target) ||
                          (decide (e.target < t) && isNonZeroNonLeaf e.target))) then
                  s.insert t
                else s
              else s
      let rec absorbLoop : Nat → Src.NatSet → Src.NatSet
        | 0, s => s
        | fuel + 1, s =>
            let s' := absorbOnce s
            if s'.toList == s.toList then s else absorbLoop fuel s'
      let nodeSet := absorbLoop 32 nodeSet0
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
        | some blk =>
            !blk.term.edges.isEmpty && decide (0 < t) &&
            (decide (cut ≤ t) ||
              nodes.all fun b =>
                match F.blocks[b]? with
                | some bBlk => bBlk.term.edges.all fun e => e.target != t || decide (t ≤ b)
                | none => true)
        | none => false
      some (nodes, leafExits, nonLeafExits)

/-- Collect `(nodes, leafExits, nonLeafExits)` for natural loop header `h` in `F` using
precomputed `doms = F.dominators` and `preds = F.preds` (avoiding `O(B^3)` repeated
dominator recomputation across candidate headers). -/
def classifyLoopExitsWith (doms : Array Nat) (preds : Array (List Label))
    (F : Func) (h : Label) :
    Option (List Label × List Label × List Label) :=
  classifyLoopExitsCore (Lir.Func.dominates doms h) preds F h

/-- Collect `(nodes, leafExits, nonLeafExits)` for natural loop header `h` in `F`. -/
def classifyLoopExits (F : Func) (h : Label) :
    Option (List Label × List Label × List Label) :=
  let n := F.blocks.size
  if h == 0 || h ≥ n then none
  else classifyLoopExitsWith F.dominators F.preds F h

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

/-! ## 2. Odd-fixnum loop versioning (`versionOddLoopSite`) -/

/-- Build a pure left-folded bitwise-AND chain over `regs` using fresh registers starting at
`nextReg`, returning `(stmts, finalTestReg)`. -/
def buildDispAndChainAux (accReg nextReg : VReg) : List VReg → List Stmt × VReg
  | [] => ([], accReg)
  | r :: rest =>
      let (ss, finalReg) := buildDispAndChainAux nextReg (nextReg + 1) rest
      (.assign nextReg (.bin .and .w64 (.v accReg) (.v r)) :: ss, finalReg)

/-- Build the dispatch-block bitwise-AND body and final test register for non-empty `regs`. -/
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

private inductive LoopParity where
  | odd
  | even
  | unknown
  deriving DecidableEq, BEq, Inhabited

private def LoopParity.join : LoopParity → LoopParity → LoopParity
  | .odd, .odd => .odd
  | .even, .even => .even
  | _, _ => .unknown

private def LoopParity.meet : LoopParity → LoopParity → LoopParity
  | .unknown, p => p
  | p, .unknown => p
  | .odd, .odd => .odd
  | .even, .even => .even
  | _, _ => .unknown

private def LoopParity.xor : LoopParity → LoopParity → LoopParity
  | .odd, .odd => .even
  | .even, .even => .even
  | .odd, .even => .odd
  | .even, .odd => .odd
  | _, _ => .unknown

private def LoopParity.mul : LoopParity → LoopParity → LoopParity
  | .even, _ => .even
  | _, .even => .even
  | .odd, .odd => .odd
  | _, _ => .unknown

private def LoopParity.or : LoopParity → LoopParity → LoopParity
  | .odd, _ => .odd
  | _, .odd => .odd
  | .even, .even => .even
  | _, _ => .unknown

private def LoopParity.and : LoopParity → LoopParity → LoopParity
  | .even, _ => .even
  | _, .even => .even
  | .odd, .odd => .odd
  | _, _ => .unknown

private def loopArgParity (pm : Src.NatMap LoopParity) : Arg → LoopParity
  | .imm k => if k &&& 1 == 0 then .even else .odd
  | .v x => pm.getD x .unknown

private def stepLoopStmtParity (pm : Src.NatMap LoopParity) : Stmt → Src.NatMap LoopParity
  | .assign x r =>
      let p : LoopParity := match r with
        | .arg a => loopArgParity pm a
        | .bin .add .w64 a b | .bin .sub .w64 a b | .bin .xor .w64 a b =>
            (loopArgParity pm a).xor (loopArgParity pm b)
        | .bin .mul .w64 a b => (loopArgParity pm a).mul (loopArgParity pm b)
        | .bin .or .w64 a b => (loopArgParity pm a).or (loopArgParity pm b)
        | .bin .and .w64 a b => (loopArgParity pm a).and (loopArgParity pm b)
        | .bin .shl .w64 a (.imm k) =>
            if (k &&& 63) != 0 then .even else loopArgParity pm a
        | .select _ _ _ _ t f => (loopArgParity pm t).join (loopArgParity pm f)
        | .addr m =>
            let pb := match m.base with
              | none => LoopParity.even
              | some (.v v) => pm.getD v .unknown
              | some .ctx => .unknown
            let pi := match m.index with
              | none => LoopParity.even
              | some (v, .one) => pm.getD v .unknown
              | some (_, _) => .even
            let pbi := match m.base, m.index with
              | some (.v b), some (i, .one) =>
                  if b == i then LoopParity.even else pb.xor pi
              | _, _ => pb.xor pi
            let pd := if m.disp % 2 == 0 then LoopParity.even else .odd
            pbi.xor pd
        | _ => .unknown
      pm.insert x p
  | .limb r1 r2 _ => (pm.insert r1 .unknown).insert r2 .unknown
  | .call rs _ _ => rs.foldl (fun m r => m.insert r .unknown) pm
  | .store .. => pm

private def loopMarkAndOdd :
    Nat → Src.NatMap LoopParity → Src.NatMap (VReg × VReg) → VReg → Src.NatMap LoopParity
  | 0, pm, _, _ => pm
  | fuel + 1, pm, ap, x =>
      match ap.get? x with
      | some (x1, x2) =>
          let pm1 := (pm.insert x1 ((pm.getD x1 .unknown).meet .odd)).insert x2
            ((pm.getD x2 .unknown).meet .odd)
          loopMarkAndOdd fuel (loopMarkAndOdd fuel pm1 ap x1) ap x2
      | none => pm

private def loopParityFromCondImm (w : Width) (c : Cond) (k : Word) (res : Bool) : LoopParity :=
  if w != .w64 then .unknown
  else
    match c, res with
    | .eq, true => if k &&& 1 == 0 then .even else .odd
    | .tnz, true => if k == 1 then .odd else .unknown
    | .tnz, false => if k &&& 1 == 1 then .even else .unknown
    | .tz, true => if k &&& 1 == 1 then .even else .unknown
    | .tz, false => if k == 1 then .odd else .unknown
    | _, _ => .unknown

private def loopRefineBr (pm : Src.NatMap LoopParity) (ap : Src.NatMap (VReg × VReg))
    (c : Cond) (w : Width) (a b : Arg) (res : Bool) : Src.NatMap LoopParity :=
  let applySide (x : VReg) (k : Word) : Src.NatMap LoopParity :=
    let p := loopParityFromCondImm w c k res
    let pm1 := if p == .unknown then pm else pm.insert x ((pm.getD x .unknown).meet p)
    let isTnzOdd := w == .w64 && k == 1 && ((c == .tnz && res) || (c == .tz && !res))
    if isTnzOdd then loopMarkAndOdd 8 pm1 ap x else pm1
  match a, b with
  | .v x, .imm k => applySide x k
  | .imm k, .v x => applySide x k
  | _, _ => pm

private def loopEvalBrParity (pm : Src.NatMap LoopParity)
    (c : Cond) (w : Width) (a b : Arg) : Option Bool :=
  let checkSide (p : LoopParity) (k : Word) : Option Bool :=
    if w == .w64 && k == 1 then
      match c, p with
      | .tnz, .odd => some true
      | .tnz, .even => some false
      | .tz, .even => some true
      | .tz, .odd => some false
      | _, _ => none
    else none
  match a, b with
  | .v x, .imm k => checkSide (pm.getD x .unknown) k
  | .imm k, .v x => checkSide (pm.getD x .unknown) k
  | _, _ => none

/-- Compute the loop blocks `u ∈ nodes` whose unconditional `.jump h(args)` back-edge
preserves oddness of every tested header parameter `testParamIdxs` when
`h.params[testParamIdxs]` and `outerTestRegs` are odd on entry to `h`.
Fast-copy back-edges from blocks in this set target `fastNodeBase` directly instead of
re-dispatching through `dispLbl`. -/
def fastBackStaySet (F : Func) (h : Label) (nodes : List Label)
    (testParamIdxs : List Nat) (outerTestRegs : List VReg) : Src.NatSet :=
  let nodeSet := Src.NatSet.ofList nodes
  let hParams := (F.blocks[h]?.map (·.params)).getD []
  let pmH0 := outerTestRegs.foldl (init := (Src.NatMap.leaf : Src.NatMap LoopParity))
    fun m r => m.insert r .odd
  let pmH := testParamIdxs.foldl (init := pmH0) fun m idx =>
    match hParams[idx]? with
    | some p => m.insert p .odd
    | none => m
  let meetMap (a b : Src.NatMap LoopParity) : Src.NatMap LoopParity :=
    a.toList.foldl (init := .leaf) fun acc (x, pa) =>
      let p := pa.join (b.getD x .unknown)
      if p == .unknown then acc else acc.insert x p
  let propEdge (inMaps : Src.NatMap (Src.NatMap LoopParity)) (inSeen : Src.NatSet) (changed : Bool)
      (e : Edge) (pmEdge : Src.NatMap LoopParity) :
      Src.NatMap (Src.NatMap LoopParity) × Src.NatSet × Bool :=
    if e.target != h && nodeSet.contains e.target then
      match F.blocks[e.target]? with
      | none => (inMaps, inSeen, changed)
      | some tBlk =>
          let pVals := e.args.map (loopArgParity pmEdge)
          let pmTgt := (tBlk.params.zip pVals).foldl (init := pmEdge) fun m (p, pv) =>
            m.insert p pv
          if inSeen.contains e.target then
            let old := inMaps.getD e.target .leaf
            let m := meetMap old pmTgt
            if m.toList == old.toList then (inMaps, inSeen, changed)
            else (inMaps.insert e.target m, inSeen, true)
          else
            (inMaps.insert e.target pmTgt, inSeen.insert e.target, true)
    else (inMaps, inSeen, changed)
  let initMaps : Src.NatMap (Src.NatMap LoopParity) := (Src.NatMap.leaf).insert h pmH
  let initSeen : Src.NatSet := Src.NatSet.insert .leaf h
  let stepPass (inMaps0 : Src.NatMap (Src.NatMap LoopParity)) (inSeen0 : Src.NatSet) :
      Src.NatMap (Src.NatMap LoopParity) × Src.NatSet × Bool :=
    nodes.foldl (init := (inMaps0, inSeen0, false))
      fun (inMaps, inSeen, ch) u =>
        if !inSeen.contains u then (inMaps, inSeen, ch)
        else match F.blocks[u]? with
        | none => (inMaps, inSeen, ch)
        | some blk =>
            let pm0 := inMaps.getD u .leaf
            let (pm1, ap) := blk.body.toList.foldl
              (init := (pm0, (Src.NatMap.leaf : Src.NatMap (VReg × VReg))))
              fun (pm, apAcc) s =>
                let ap' := match s with
                  | .assign x (.bin .and .w64 (.v r1) (.v r2)) => apAcc.insert x (r1, r2)
                  | _ => apAcc
                (stepLoopStmtParity pm s, ap')
            match blk.term with
            | .jump e =>
                if e.target == h then (inMaps, inSeen, ch)
                else propEdge inMaps inSeen ch e pm1
            | .br c w a b t f =>
                let outs : List (Edge × Src.NatMap LoopParity) :=
                  match loopEvalBrParity pm1 c w a b with
                  | some true => [(t, loopRefineBr pm1 ap c w a b true)]
                  | some false => [(f, loopRefineBr pm1 ap c w a b false)]
                  | none =>
                      [(t, loopRefineBr pm1 ap c w a b true),
                       (f, loopRefineBr pm1 ap c w a b false)]
                outs.foldl (init := (inMaps, inSeen, ch))
                  fun (mAcc, sAcc, cAcc) (e, pmE) => propEdge mAcc sAcc cAcc e pmE
            | .brOvf o x a b ok ovf =>
                let px := match o with
                  | .addC | .subB => (loopArgParity pm1 a).xor (loopArgParity pm1 b)
                  | .mulOvf => (loopArgParity pm1 a).mul (loopArgParity pm1 b)
                let pm2 := pm1.insert x px
                let (m1, s1, c1) := propEdge inMaps inSeen ch ok pm2
                propEdge m1 s1 c1 ovf pm2
            | _ => (inMaps, inSeen, ch)
  let rec fixPass : Nat → Src.NatMap (Src.NatMap LoopParity) → Src.NatSet →
      Src.NatMap (Src.NatMap LoopParity) × Src.NatSet
    | 0, m, s => (m, s)
    | fuel + 1, m, s =>
        let (m', s', ch) := stepPass m s
        if ch then fixPass fuel m' s' else (m', s')
  let (finalMaps, finalSeen) := fixPass (nodes.length + 1) initMaps initSeen
  nodes.foldl (init := (.leaf : Src.NatSet)) fun stay u =>
    if !finalSeen.contains u then stay
    else match F.blocks[u]? with
    | none => stay
    | some blk =>
        match blk.term with
        | .jump e =>
            if e.target == h then
              let pm0 := finalMaps.getD u .leaf
              let pm1 := blk.body.toList.foldl stepLoopStmtParity pm0
              let allOdd := testParamIdxs.all fun idx =>
                match e.args[idx]? with
                | some a => loopArgParity pm1 a == .odd
                | none => false
              if allOdd then Src.NatSet.insert stay u else stay
            else stay
        | _ => stay

/-- Whether an original non-loop block `b` in `buildVersionedOddFunc` is cold: either already
cold, or a `leafExit` whose CFG predecessors all lie inside `nodes` (so after versioning the
original block is only reachable from the cold slow copy, while the fast copy uses `fastExits`). -/
def verOutsideCold (F : Func) (nodes leafExits : List Label) (b : Label) (blk : Block) : Bool :=
  blk.cold ||
    (leafExits.contains b &&
      let nodeSet := Src.NatSet.ofList nodes
      (List.range F.blocks.size).all fun u =>
        nodeSet.contains u ||
          match F.blocks[u]? with
          | some uBlk => uBlk.term.edges.all fun e => e.target != b
          | none => true)

/-- Build the odd-fixnum versioned function for loop `(h, nodes)`.
Layout:
- `[0 .. maxNode]`: original prefix & slow loop (outside edges `u → h` redirected to `disp = cut`;
  slow loop non-leaf exits redirected to `slowTramps`).
- `cut`: `disp` (computes bitwise-AND of all `outerTestRegs` and `dispParams[testParamIdxs]`,
  then `br .tnz testReg, 1 -> fastHop, slowHop`).
- `cut + 1`: `slowHop` (`jump h(dispParams)`).
- `cut + 2`: `fastHop` (`jump fastBase(dispParams)`).
- `cut + 3 .. cut + 3 + T - 1`: `slowTramps`.
- `fastBase = cut + 3 + T`: `K` fast loop blocks (odd-preserving `.jump h` back-edges jump
  directly to `fastBase`, bypassing `disp`; other back-edges re-enter `disp = cut` so an even
  value falls back to the slow loop) + `E` fast leaf exits + `T` fast trampolines.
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
  let staySet := fastBackStaySet F h nodes testParamIdxs outerTestRegs
  let remapFastTarget (stayFast isCold : Bool) (tgt : Label) : Label :=
    if tgt == h then (if stayFast then fastNodeBase else if isCold then h else dispLbl)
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
        { blk with
          term := blk.term.setEdges
            (blk.term.edges.map fun e => { e with target := remapOutside e.target })
          cold := verOutsideCold F nodes leafExits b blk }
  let slowTramps := buildTrampBlocks F nonLeafExits cut delta (3 * off) off
  let fastTramps := buildTrampBlocks F nonLeafExits cut delta (3 * off + T * off) off
  let fastNodes : List Block := nodes.map fun b =>
    let blk := F.blocks[b]!
    { params := blk.params.map (loopMapReg clonedDefs off 1)
      body := blk.body.map (loopMapStmt clonedDefs off 1)
      term := mapLoopTerm clonedDefs off 1 (remapFastTarget (staySet.contains b) blk.cold) blk.term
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
      { blk with
        term := blk.term.setEdges
          (blk.term.edges.map fun e => { e with target := remapOutside e.target })
        cold := verOutsideCold F nodes leafExits (cut + d) blk }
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
          if versionOddLoopOk F h nodes leafExits nonLeafExits
              testParamIdxs outerTestRegs off availMap then
            let F' := buildVersionedOddFunc F h nodes leafExits nonLeafExits
              testParamIdxs outerTestRegs off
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
(displacement `≠ 4`), separating heap-cell pointers (`List`/`Tree`) from tagged scalars (`Nat`). -/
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

/-- Registers holding `p` plus an even offset inside blocks `lbls`: `p`, copies, `add`/`sub`/`xor`
with an even immediate, and block parameters receiving one of them. Unlike `parityFlowSet`, an odd
shift (the untagging `sub _, 1`) leaves the set. -/
private def sameParitySet (F : Func) (lbls : List Label) (p : VReg) : Src.NatSet :=
  let evenImm (w : Word) : Bool := w % 2 == 0
  let stepOnce (s0 : Src.NatSet) : Src.NatSet :=
    lbls.foldl (init := s0) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          let acc1 := blk.body.foldl (init := acc) fun s st =>
            match st with
            | .assign x (.arg (.v a)) =>
                if s.contains a then s.insert x else s
            | .assign x (.bin .add .w64 (.v a) (.imm w))
            | .assign x (.bin .add .w64 (.imm w) (.v a))
            | .assign x (.bin .sub .w64 (.v a) (.imm w))
            | .assign x (.bin .xor .w64 (.v a) (.imm w))
            | .assign x (.bin .xor .w64 (.imm w) (.v a)) =>
                if s.contains a && evenImm w then s.insert x else s
            | _ => s
          blk.term.edges.foldl (init := acc1) fun s e =>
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

/-- Whether a register of `same` is used as an untagged machine integer in a hot block: compared
(other than by a `tz`/`tnz` bit test) against an even immediate, or masked by `and _, 1`. A tagged
scalar is odd, so tagged code compares it only against odd (tagged) constants and reads its tag
with `tz`/`tnz`; a raw counter is compared against `0` and a raw parity test masks bit 0. -/
private def flowHasRawUse (F : Func) (lbls : List Label) (same : Src.NatSet) : Bool :=
  let inSame : Arg → Bool
    | .v r => same.contains r
    | .imm _ => false
  let evenImm : Arg → Bool
    | .imm w => w % 2 == 0
    | .v _ => false
  let cmpRaw (c : Cond) (a b : Arg) : Bool :=
    c != .tz && c != .tnz && ((inSame a && evenImm b) || (evenImm a && inSame b))
  lbls.any fun b =>
    match F.blocks[b]? with
    | none => false
    | some blk =>
        !blk.cold &&
        (blk.body.any (fun st =>
          match st with
          | .assign _ (.bin .and _ a b') =>
              (inSame a && b' == .imm 1) || (a == .imm 1 && inSame b')
          | .assign _ (.select c _ a b' _ _) | .assign _ (.test c _ a b') => cmpRaw c a b'
          | _ => false) ||
        match blk.term with
        | .br c _ a b' _ _ => cmpRaw c a b'
        | _ => false)

/-- Whether a function parameter `p` is a tagged scalar (`Nat`) tested by RC/tag checks
(`br .tz/.tnz _ 1`) or untagged as an index (`shr _, 1` / `sub _, 1`), used in scalar
arithmetic/ordering, never dereferenced as a heap cell, and never used as a raw machine integer
(`flowHasRawUse`). Without the last condition a raw counter's decrement `sub _, 1` and halving
`shr _, 1` read as tagged-index uses, and the version's dispatch sends every odd raw value to a copy
specialised for tagged ones. -/
private def funcParamNeedsOddVersion (F : Func) (p : VReg) : Bool :=
  let allLbls := List.range F.blocks.size
  let flowSet := parityFlowSet F allLbls p
  if flowHasNonRcDeref F allLbls flowSet then false
  else if flowHasRawUse F allLbls (sameParitySet F allLbls p) then false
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
  if n ≤ 1 || funcHotBlockCount F > 100 || 2 * n + 1 > 2400 ||
     F.params.isEmpty || F.params.length > 6 then none
  else
    let oddParams := (F.params.filter (funcParamNeedsOddVersion F)).eraseDups
    if oddParams.isEmpty then none
    else
      let off := nextFreshVReg F
      if versionOddFuncOk F oddParams off then some oddParams else none

/-- Whether some call or tail call in `p` passes an even immediate as argument `idx` of `fi`. -/
def callPassesEvenImm (p : Program) (fi : FunId) (idx : Nat) : Bool :=
  let evenAt (as : List Arg) : Bool :=
    match as[idx]? with
    | some (.imm w) => w % 2 == 0
    | _ => false
  p.funcs.any fun G => G.blocks.any fun blk =>
    blk.body.any (fun st =>
      match st with
      | .call _ f as => f == fi && evenAt as
      | _ => false) ||
    match blk.term with
    | .tail f as => f == fi && evenAt as
    | _ => false

/-- `findVersionOddFuncSite` for function `fi = F` of `p`, without the parameters some call site
passes as an even immediate: there the version's parity dispatch folds to the cold original copy,
so versioning on that parameter would only move the executed body into the cold section. -/
def findVersionOddFuncSiteIn (p : Program) (fi : FunId) (F : Func) : Option (List VReg) :=
  match findVersionOddFuncSite F with
  | none => none
  | some ps =>
      let ps' := ps.filter fun r =>
        match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
        | some i => !callPassesEvenImm p fi i
        | none => true
      if ps'.length == ps.length then some ps
      else if ps'.isEmpty then none
      else if versionOddFuncOk F ps' (nextFreshVReg F) then some ps'
      else none

/-- Whether a loop body contains a tag test (`br .tz/.tnz _ 1`) on `p` (or a parity-derived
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

/-- All `(callee, argIdx)` pairs where `G` passes an even immediate argument in a call or tail call. -/
def funcEvenImmCalls (G : Func) : List (FunId × Nat) :=
  let argPairs (f : FunId) (as : List Arg) : List (FunId × Nat) :=
    as.zipIdx.filterMap fun (a, idx) =>
      match a with
      | .imm w => if w % 2 == 0 then some (f, idx) else none
      | .v _ => none
  G.blocks.foldl (init := []) fun acc blk =>
    let acc1 := blk.body.foldl (init := acc) fun a st =>
      match st with
      | .call _ f as => argPairs f as ++ a
      | _ => a
    match blk.term with
    | .tail f as => argPairs f as ++ acc1
    | _ => acc1

/-- Whether `G` contains a call or tail call passing an even immediate as argument `idx` of `fi`. -/
def funcPassesEvenImm (G : Func) (fi : FunId) (idx : Nat) : Bool :=
  let evenAt (as : List Arg) : Bool :=
    match as[idx]? with
    | some (.imm w) => w % 2 == 0
    | _ => false
  G.blocks.any fun blk =>
    blk.body.any (fun st =>
      match st with
      | .call _ f as => f == fi && evenAt as
      | _ => false) ||
    match blk.term with
    | .tail f as => f == fi && evenAt as
    | _ => false

/-- Precomputed table mapping each `fi` to the set of argument indices passed an even immediate
somewhere in `funcs`, eliminating `O(F^2 * B * S)` scans in `versionOddFuncLoop`. -/
def evenImmArgsMap (funcs : Array Func) : Src.NatMap Src.NatSet :=
  funcs.foldl (init := .leaf) fun m G =>
    (funcEvenImmCalls G).foldl (init := m) fun acc (f, idx) =>
      acc.insert f ((acc.getD f .leaf).insert idx)

/-- Lookup in `evenImmArgsMap`. -/
def evenImmMapHas (m : Src.NatMap Src.NatSet) (fi : FunId) (idx : Nat) : Bool :=
  match m.get? fi with
  | some s => s.contains idx
  | none => false

/-- `findVersionOddFuncSiteIn` using precomputed `evenMap = evenImmArgsMap p.funcs` (`O(log F)`
per parameter instead of scanning the whole program). -/
def findVersionOddFuncSiteWithMap (evenMap : Src.NatMap Src.NatSet) (fi : FunId) (F : Func) :
    Option (List VReg) :=
  match findVersionOddFuncSite F with
  | none => none
  | some ps =>
      let ps' := ps.filter fun r =>
        match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
        | some i => !evenImmMapHas evenMap fi i
        | none => true
      if ps'.length == ps.length then some ps
      else if ps'.isEmpty then none
      else if versionOddFuncOk F ps' (nextFreshVReg F) then some ps'
      else none

/-- Find an eligible natural loop `(h, testParamIdxs, outerTestRegs)` in `F` for odd versioning.
Tests ALL header parameters and function parameters involved in scalar tag checks
inside the loop! -/
def findVersionOddLoopSite (F : Func) : Option (Label × List Nat × List VReg) :=
  let n := F.blocks.size
  if n ≤ 1 || funcHotBlockCount F > 180 || n > 2000 then none
  else
    let doms := OptDom.compute F
    let preds := doms.preds
    -- Prefer innermost hot loops first (including tight array/limb loops with stores)
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExitsCore (doms.dominates h) preds F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          let hotNodes :=
            nodes.foldl (fun acc b =>
              if (F.blocks[b]?.map (·.cold)).getD true then acc else acc + 1) 0
          let hotStmts :=
            nodes.foldl (fun acc b =>
              match F.blocks[b]? with
              | some blk => if blk.cold then acc else acc + blk.body.size
              | none => acc) 0
          let extra := 3 + nodes.length + leafExits.length + 2 * nonLeafExits.length
          if hotNodes > 48 || hotStmts > 128 || n + extra > 2400 then none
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
                     versionOddLoopOk F h nodes leafExits nonLeafExits
                       paramIdxs outerRegs off availMap then
                    some (h, paramIdxs, outerRegs)
                  else none

/-- Find an eligible tight call-free natural loop `(h, U)` in `F` for bounded `U`-way unrolling
(including tight array and limb loops containing `.store`). -/
def findUnrollLoopSite (F : Func) : Option (Label × Nat) :=
  let n := F.blocks.size
  let w := funcWeightedBlockCount F
  if n ≤ 1 || n > 1200 || w > 400 then none
  else
    let doms := OptDom.compute F
    let preds := doms.preds
    -- Prefer innermost hot loops (descending header index)
    (List.range n).reverse.findSome? fun h =>
      match classifyLoopExitsCore (doms.dominates h) preds F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
          match F.blocks[h]? with
          | none => none
          | some hBlk =>
              if hBlk.cold then none
              else
                let hotNodes := nodes.foldl (init := 0) fun acc b =>
                  match F.blocks[b]? with
                  | some blk => if blk.cold then acc else acc + 1
                  | none => acc
                let loopStmts := nodes.foldl (init := 0) fun acc b =>
                  match F.blocks[b]? with
                  | some blk => if blk.cold then acc else acc + blk.body.size
                  | none => acc
                let hasCall := nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk => !blk.cold && blk.body.any fun | .call .. => true | _ => false
                  | none => false
                let hasIndexedStore := nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk => !blk.cold && blk.body.any fun
                      | .store _ m _ => m.index.isSome
                      | _ => false
                  | none => false
                -- Defer unrolling indexed-store loops that still contain un-unswitched tag tests
                -- or bounds-check traps so `loopStages` (`TagUnswitch` + BCE + `stripMine4`)
                -- specializes them cleanly before `postLoopStages` unrolls or strip-mines them.
                let hasUnswitchedStoreGuard := hasIndexedStore && nodes.any fun b =>
                  match F.blocks[b]? with
                  | some blk =>
                      match blk.term with
                      | .trap => true
                      | .br .tz .w64 _ (.imm 1) _ _ | .br .tnz .w64 _ (.imm 1) _ _
                      | .br .tz .w64 (.imm 1) _ _ _ | .br .tnz .w64 (.imm 1) _ _ _ => !blk.cold
                      | _ => false
                  | none => false
                let activeNodes := nodes.foldl (init := 0) fun acc b =>
                  match F.blocks[b]? with
                  | some blk =>
                      if blk.cold || (blk.body.isEmpty && (match blk.term with | .jump _ => true | _ => false)) then acc
                      else acc + 1
                  | none => acc
                let isTight :=
                  activeNodes ≤ 4 && hotNodes ≤ 12 &&
                    (loopStmts ≤ 14 || (hasIndexedStore && loopStmts ≤ 20))
                let maxStmts := if hasIndexedStore then 20 else 18
                if hasCall || hasUnswitchedStoreGuard || activeNodes > 6 || hotNodes > 12 ||
                   loopStmts > maxStmts || (!isTight && w > 180) then none
                else
                  let U := if isTight || (activeNodes ≤ 5 && loopStmts ≤ 12) then 4 else 2
                  let hotLeaf := leafExits.foldl (init := 0) fun acc b =>
                    match F.blocks[b]? with | some blk => if blk.cold then acc else acc + 1 | none => acc
                  let hotNonLeaf := nonLeafExits.foldl (init := 0) fun acc b =>
                    match F.blocks[b]? with | some blk => if blk.cold then acc else acc + 1 | none => acc
                  let extra := nonLeafExits.length +
                    (U - 1) * (nodes.length + leafExits.length + nonLeafExits.length)
                  let extraHot := hotNonLeaf + (U - 1) * (hotNodes + hotLeaf + hotNonLeaf)
                  let extraW := extraHot + (extra - extraHot) / 4
                  let maxW := if isTight then 450 else 200
                  if w + extraW > maxW || n + extra > 1400 then none
                  else
                    let off := nextFreshVReg F
                    let availMap := computeLoopAvail F h nodes leafExits
                    if loopCloneOk F h nodes leafExits nonLeafExits off availMap then
                      some (h, U)
                    else none

/-! ## 4. General 4× straight-line array-loop strip-mining (`stripMine4LoopSite`)

Transforms a clean 2-block counted loop `h(iv, ...) -> b -> h(iv + step, ...)`
(`step ∈ {1, 2}`, raw or tagged fixnum indices, supporting elementwise maps,
in-place array transforms, and overlapping multi-point stencils including
saturating lower-bound decrements) into:
- pre-loop guards (`lim ≥ 3*step + 1`, `lim4 := lim - 3*step < 2^58`, `ivInit ≥ minIv`),
- a 4× strip-mined fast loop `h4 -> fastBody -> h4` emitting a single straight-line
  4-lane block with one hoisted `idx0 := shr.64 iv0, 1` at the top (for `step = 2`),
  folded displaced indexed addresses across all 4 lanes, all intermediate 64-bit IV
  computations eliminated, and a single `iv4 := add.64 iv0, 4*step` at the very bottom
  after all 4 stores so downstream SLP vectorization (`Xv.Select.RegSimdMulti`) sees
  one unbroken 4-lane slice, and
- a tail hop `hopTail -> h` executing the remaining `0..3` scalar iterations in the
  untouched original loop.

Proved directly via `PotentialForward` (`Sem.Sim Eq (fun k => 4 * k + 3)`) in
`IxCC.Lir.Opt.Proof.Unroll`. -/

/-- Scale multiplier as an integer for displacement folding. -/
def scaleInt : X86.Scale → Int
  | .one => 1
  | .two => 2
  | .four => 4
  | .eight => 8

/-- Symbolic affine form of a 64-bit induction-variable expression inside a counted
1-element/iteration loop body (`step ∈ {1, 2}`). -/
inductive IvExpr where
  /-- Exact word value `iv + d`. -/
  | ivOff (d : Int)
  /-- Exact word value `(iv >>> 1) + d` (for tagged fixnum loops with `step = 2`). -/
  | idxOff (d : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Classify a single 64-bit induction-variable `Rhs` into an `IvExpr` plus the updated
lower bound `minIv` required to avoid unsigned underflow or saturate-branch triggers. -/
def classifyIvRhs (step : Nat) (iv : VReg) (ivMap : Src.NatMap IvExpr) (minIv : Nat) :
    Rhs → Option (IvExpr × Nat)
  | .arg (.v x) =>
      match ivMap.get? x with
      | some e => some (e, minIv)
      | none => none
  | .bin .add .w64 (.v x) (.imm k) =>
      if k.toNat ≤ 16 then
        match ivMap.get? x with
        | some (.ivOff d) =>
            let d' := d + (k.toNat : Int)
            if decide (-16 ≤ d') && decide (d' ≤ 16) then some (.ivOff d', minIv) else none
        | some (.idxOff d) =>
            let d' := d + (k.toNat : Int)
            if decide (-16 ≤ d') && decide (d' ≤ 16) then some (.idxOff d', minIv) else none
        | none => none
      else none
  | .bin .add .w64 (.imm k) (.v x) =>
      if k.toNat ≤ 16 then
        match ivMap.get? x with
        | some (.ivOff d) =>
            let d' := d + (k.toNat : Int)
            if decide (-16 ≤ d') && decide (d' ≤ 16) then some (.ivOff d', minIv) else none
        | some (.idxOff d) =>
            let d' := d + (k.toNat : Int)
            if decide (-16 ≤ d') && decide (d' ≤ 16) then some (.idxOff d', minIv) else none
        | none => none
      else none
  | .bin .sub .w64 (.v x) (.imm k) =>
      if k.toNat ≤ 16 then
        match ivMap.get? x with
        | some (.ivOff d) =>
            let d' := d - (k.toNat : Int)
            if decide (-16 ≤ d') && decide (d' ≤ 16) then
              let req := if d' < 0 then (-d').toNat else 0
              some (.ivOff d', max minIv req)
            else none
        | some (.idxOff d) =>
            let d' := d - (k.toNat : Int)
            if decide (-16 ≤ d') && decide (d' ≤ 16) then
              let req := if d' < 0 then 2 * (-d').toNat else 0
              some (.idxOff d', max minIv req)
            else none
        | none => none
      else none
  | .bin .shr .w64 (.v x) (.imm k) =>
      if step == 2 && k == 1 then
        match ivMap.get? x with
        | some (.ivOff d) =>
            if decide (-16 ≤ d) && decide (d ≤ 16) && d % 2 == 0 then
              let q := d / 2
              let req := if d < 0 then (-d).toNat else 0
              some (.idxOff q, max minIv req)
            else none
        | _ => none
      else none
  | .select .ult .w64 (.v r) (.imm c) (.imm _) (.v r2) =>
      if r == iv && c.toNat ≤ 16 then
        match ivMap.get? r2 with
        | some e2 => some (e2, max minIv c.toNat)
        | none => none
      else none
  | _ => none

/-- Register layout for the 4× strip-mined fast loop derived from `off = nextFreshVReg F`
and header parameter count `nParams`. Every fresh register is `≥ off` and pairwise disjoint. -/
def smLim4Reg (off : VReg) : VReg := off
def smParamReg (off k : VReg) : VReg := off + 1 + k
def smIdx0Reg (off nParams : Nat) : VReg := off + 1 + nParams
def smIvNext4Reg (off nParams : Nat) : VReg := off + 2 + nParams
def smLaneReg (off nParams lane x : Nat) : VReg := off + 3 + nParams + lane * off + x

/-- Map a non-IV virtual register `r` for `lane ∈ {0..3}` of `fastBody`:
- body-defined non-IV registers shift to `smLaneReg off nParams lane r`,
- header parameters shift to `smParamReg off k`,
- outer dominating registers remain unchanged. -/
def smMapReg (ps : List VReg) (nonIvDefs : Src.NatSet) (off lane : Nat) (r : VReg) : VReg :=
  if nonIvDefs.contains r then smLaneReg off ps.length lane r
  else match listIndexOf ps r with
  | some k => smParamReg off k
  | none => r

def smMapArg (ps : List VReg) (nonIvDefs : Src.NatSet) (off lane : Nat) : Arg → Arg
  | .v x => .v (smMapReg ps nonIvDefs off lane x)
  | .imm w => .imm w

def smMapBase (ps : List VReg) (nonIvDefs : Src.NatSet) (off lane : Nat) : Base → Base
  | .v x => .v (smMapReg ps nonIvDefs off lane x)
  | .ctx => .ctx

/-- Fold an `Addr` for `lane ∈ {0..3}`: when `m.index = some (x, sc)` and `x` is tracked in
`ivMap`, rewrite the index to the chunk's shared `iv4Param` or `idx0Reg` and fold the
per-lane byte offset directly into `disp`. -/
def smMapAddr (ps : List VReg) (ivIdx step : Nat) (ivMap : Src.NatMap IvExpr)
    (nonIvDefs : Src.NatSet) (off lane : Nat) (m : Addr) : Addr :=
  let base' := m.base.map (smMapBase ps nonIvDefs off lane)
  match m.index with
  | none => { base := base', index := none, disp := m.disp }
  | some (x, sc) =>
      match ivMap.get? x with
      | some (.ivOff d) =>
          let iv4 := smParamReg off ivIdx
          let delta : Int := (d + ((lane * step : Nat) : Int)) * scaleInt sc
          { base := base', index := some (iv4, sc), disp := m.disp + delta }
      | some (.idxOff d) =>
          let idx0 := smIdx0Reg off ps.length
          let delta : Int := (d + (lane : Int)) * scaleInt sc
          { base := base', index := some (idx0, sc), disp := m.disp + delta }
      | none =>
          { base := base', index := some (smMapReg ps nonIvDefs off lane x, sc), disp := m.disp }

def smMapLimbOp (ps : List VReg) (nonIvDefs : Src.NatSet) (off lane : Nat) : LimbOp → LimbOp
  | .mulWide64 a b =>
      .mulWide64 (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
  | .divWide64 hi lo d =>
      .divWide64 (smMapArg ps nonIvDefs off lane hi) (smMapArg ps nonIvDefs off lane lo)
        (smMapArg ps nonIvDefs off lane d)
  | .addCarry64 a b c =>
      .addCarry64 (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
        (smMapArg ps nonIvDefs off lane c)
  | .subBorrow64 a b c =>
      .subBorrow64 (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
        (smMapArg ps nonIvDefs off lane c)
  | .mulAddCarry64 a b acc c =>
      .mulAddCarry64 (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
        (smMapArg ps nonIvDefs off lane acc) (smMapArg ps nonIvDefs off lane c)

def smMapRhs (ps : List VReg) (ivIdx step : Nat) (ivMap : Src.NatMap IvExpr)
    (nonIvDefs : Src.NatSet) (off lane : Nat) : Rhs → Rhs
  | .arg a => .arg (smMapArg ps nonIvDefs off lane a)
  | .bin o w a b => .bin o w (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
  | .load w e m => .load w e (smMapAddr ps ivIdx step ivMap nonIvDefs off lane m)
  | .addr m => .addr (smMapAddr ps ivIdx step ivMap nonIvDefs off lane m)
  | .select c w a b t f =>
      .select c w (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
        (smMapArg ps nonIvDefs off lane t) (smMapArg ps nonIvDefs off lane f)
  | .test c w a b =>
      .test c w (smMapArg ps nonIvDefs off lane a) (smMapArg ps nonIvDefs off lane b)
  | .bsr64 a => .bsr64 (smMapArg ps nonIvDefs off lane a)

/-- Check that `a` references no register in `ivMap`, and any reference to `bDefs` has already
been defined earlier in `b` (i.e. lies in `seenNonIv`). -/
def smArgOk (ivMap : Src.NatMap IvExpr) (bDefs seenNonIv : Src.NatSet) : Arg → Bool
  | .imm _ => true
  | .v x => !ivMap.contains x && (!bDefs.contains x || seenNonIv.contains x)

/-- Check that an address `m` uses no IV register in `base`, uses only previously defined body
registers, and folds to a valid `fitsI32` displacement (and non-protected-ctx for stores)
across all 4 lanes. -/
def smAddrOk (ps : List VReg) (ivIdx step : Nat) (ivMap : Src.NatMap IvExpr)
    (bDefs seenNonIv : Src.NatSet) (off : VReg) (storeWidth? : Option Width) (m : Addr) : Bool :=
  let baseOk := match m.base with
    | none | some .ctx => true
    | some (.v x) => !ivMap.contains x && (!bDefs.contains x || seenNonIv.contains x)
  let idxOk := match m.index with
    | none => true
    | some (x, _) =>
        match ivMap.get? x with
        | some (.ivOff _) => true
        | some (.idxOff _) => step == 2
        | none => !bDefs.contains x || seenNonIv.contains x
  let lanesOk := [0, 1, 2, 3].all fun lane =>
    let m' := smMapAddr ps ivIdx step ivMap seenNonIv off lane m
    Lir.fitsI32 m'.disp &&
    match storeWidth? with
    | none => true
    | some w => !m'.hitsProtectedCtx w.bytes
  baseOk && idxOk && lanesOk

/-- Check that a non-IV `Rhs` is safe to clone across all 4 lanes. -/
def smRhsOk (ps : List VReg) (ivIdx step : Nat) (ivMap : Src.NatMap IvExpr)
    (bDefs seenNonIv : Src.NatSet) (off : VReg) : Rhs → Bool
  | .arg a => smArgOk ivMap bDefs seenNonIv a
  | .bin _ _ a b => smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b
  | .load _ _ m => smAddrOk ps ivIdx step ivMap bDefs seenNonIv off none m
  | .addr m => smAddrOk ps ivIdx step ivMap bDefs seenNonIv off none m
  | .select _ _ a b t f =>
      smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b &&
      smArgOk ivMap bDefs seenNonIv t && smArgOk ivMap bDefs seenNonIv f
  | .test _ _ a b => smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b
  | .bsr64 a => smArgOk ivMap bDefs seenNonIv a

/-- Check that a `LimbOp` uses no IV registers and only previously defined body registers. -/
def smLimbOpOk (ivMap : Src.NatMap IvExpr) (bDefs seenNonIv : Src.NatSet) : LimbOp → Bool
  | .mulWide64 a b => smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b
  | .divWide64 hi lo d =>
      smArgOk ivMap bDefs seenNonIv hi && smArgOk ivMap bDefs seenNonIv lo &&
      smArgOk ivMap bDefs seenNonIv d
  | .addCarry64 a b c =>
      smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b &&
      smArgOk ivMap bDefs seenNonIv c
  | .subBorrow64 a b c =>
      smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b &&
      smArgOk ivMap bDefs seenNonIv c
  | .mulAddCarry64 a b acc c =>
      smArgOk ivMap bDefs seenNonIv a && smArgOk ivMap bDefs seenNonIv b &&
      smArgOk ivMap bDefs seenNonIv acc && smArgOk ivMap bDefs seenNonIv c

/-- Analysis result for a single-block loop body `b.body`:
`(ivMap, minIv, nonIvDefs, emittedStmts)` where `emittedStmts` holds the non-IV statements
in original order with the `ivMap` snapshot valid at each statement. -/
structure StripMine4BodyInfo where
  ivMap : Src.NatMap IvExpr
  minIv : Nat
  nonIvDefs : Src.NatSet
  emitted : List Stmt

/-- Recursive worker for `analyzeStripMine4Body`, exposed for direct structural induction. -/
def analyzeStripMine4BodyGo (ps : List VReg) (psSet : Src.NatSet) (ivIdx iv step : Nat)
    (bDefs : Src.NatSet) (off : VReg)
    (ivMap : Src.NatMap IvExpr) (minIv : Nat) (nonIvDefs : Src.NatSet)
    (revEmitted : List Stmt) : List Stmt → Option StripMine4BodyInfo
  | [] => some { ivMap, minIv, nonIvDefs, emitted := revEmitted.reverse }
  | s :: rest =>
      match s with
      | .call .. => none
      | .assign x rhs =>
          if psSet.contains x || ivMap.contains x || nonIvDefs.contains x then none
          else match classifyIvRhs step iv ivMap minIv rhs with
          | some (expr, minIv') =>
              analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off
                (ivMap.insert x expr) minIv' nonIvDefs revEmitted rest
          | none =>
              if smRhsOk ps ivIdx step ivMap bDefs nonIvDefs off rhs then
                analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off
                  ivMap minIv (nonIvDefs.insert x) (s :: revEmitted) rest
              else none
      | .limb r1 r2 op =>
          if r1 == r2 || psSet.contains r1 || psSet.contains r2 ||
             ivMap.contains r1 || ivMap.contains r2 ||
             nonIvDefs.contains r1 || nonIvDefs.contains r2 then none
          else if smLimbOpOk ivMap bDefs nonIvDefs op then
            analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off
              ivMap minIv ((nonIvDefs.insert r1).insert r2) (s :: revEmitted) rest
          else none
      | .store w m val =>
          if smArgOk ivMap bDefs nonIvDefs val &&
             smAddrOk ps ivIdx step ivMap bDefs nonIvDefs off (some w) m then
            analyzeStripMine4BodyGo ps psSet ivIdx iv step bDefs off
              ivMap minIv nonIvDefs (s :: revEmitted) rest
          else none

/-- Scan `stmts` left-to-right, partitioning pure 64-bit IV arithmetic (tracked in `ivMap`)
from payload statements (retained in `emitted` and cloned across all 4 lanes). -/
def analyzeStripMine4Body (ps : List VReg) (ivIdx iv step : Nat) (bDefs : Src.NatSet) (off : VReg)
    (stmts : List Stmt) : Option StripMine4BodyInfo :=
  analyzeStripMine4BodyGo ps (Src.NatSet.ofList ps) ivIdx iv step bDefs off
    (Src.NatMap.leaf.insert iv (.ivOff 0)) 0 .leaf [] stmts

/-- All virtual registers defined by statements in a single block `blk`. -/
def collectBodyDefs (blk : Block) : Src.NatSet :=
  blk.body.toList.foldl (fun s st => st.defs.foldl (fun a x => a.insert x) s) .leaf

/-- Check that `blk` uses no register in `s`. -/
def blockUsesDisjoint (blk : Block) (s : Src.NatSet) : Bool :=
  blk.body.toList.all (fun st => st.uses.all fun x => !s.contains x) &&
  blk.term.uses.all (fun x => !s.contains x) &&
  blk.term.edgeUses.all (fun x => !s.contains x)

/-- Check that `xs` has no duplicate registers. -/
def vregsNoDup : List VReg → Bool
  | [] => true
  | x :: xs => !xs.contains x && vregsNoDup xs

/-- Rewritten payload statement for `lane ∈ {0..3}` of `fastBody`. -/
def smEmitStmt (ps : List VReg) (ivIdx step : Nat) (ivMap : Src.NatMap IvExpr)
    (nonIvDefs : Src.NatSet) (off lane : Nat) : Stmt → Stmt
  | .assign x rhs =>
      .assign (smLaneReg off ps.length lane x)
        (smMapRhs ps ivIdx step ivMap nonIvDefs off lane rhs)
  | .limb r1 r2 op =>
      .limb (smLaneReg off ps.length lane r1) (smLaneReg off ps.length lane r2)
        (smMapLimbOp ps nonIvDefs off lane op)
  | .store w m val =>
      .store w (smMapAddr ps ivIdx step ivMap nonIvDefs off lane m)
        (smMapArg ps nonIvDefs off lane val)
  | .call rs f as => .call rs f as

/-- Validated metadata for a 4× straight-line array-loop strip-mining site `(ph, h, b)`. -/
structure StripMine4Site where
  ph : Label
  h : Label
  b : Label
  ivIdx : Nat
  iv : VReg
  step : Nat
  limArg : Arg
  limAtPh : Arg
  initArgs : List Arg
  ivInit : Arg
  exitEdge : Edge
  ivNext : VReg
  off : VReg
  info : StripMine4BodyInfo

/-- Validate `(ph, h, b)` in `F` for 4× straight-line strip-mining with stride `step ∈ {1, 2}`
and induction parameter index `ivIdx`, returning `some site` iff all soundness checks pass. -/
def checkStripMine4Site (F : Func) (ph h b ivIdx step : Nat) : Option StripMine4Site := do
  let n := F.blocks.size
  guard (step == 1 || step == 2)
  guard (0 < h && ph < h && h < b && b < n)
  let phBlk ← F.blocks[ph]?
  let hBlk ← F.blocks[h]?
  let bBlk ← F.blocks[b]?
  guard (hBlk.body.isEmpty && bBlk.params.isEmpty)
  let ps := hBlk.params
  guard (vregsNoDup ps)
  let iv ← ps[ivIdx]?
  -- Preheader jumps unconditionally to `h`
  let eInit ← match phBlk.term with
    | .jump e => if e.target == h then some e else none
    | _ => none
  guard (eInit.args.length == ps.length)
  let ivInit ← eInit.args[ivIdx]?
  -- Header branches `ult.64 iv, limArg -> b, exitEdge`
  let (limArg, exitEdge) ← match hBlk.term with
    | .br .ult .w64 (.v iv') limArg eT eF =>
        if iv' == iv && eT.target == b && eT.args.isEmpty &&
           eF.target != h && eF.target != b && eF.target < n then
          some (limArg, eF)
        else none
    | _ => none
  -- Body jumps back to `h` with invariant non-IV params and `ivNext`
  let eBack ← match bBlk.term with
    | .jump e => if e.target == h then some e else none
    | _ => none
  guard (eBack.args.length == ps.length)
  let ivNext ← match eBack.args[ivIdx]? with
    | some (.v r) => some r
    | _ => none
  let invOk := (List.range ps.length).all fun k =>
    if k == ivIdx then true
    else match ps[k]?, eBack.args[k]? with
      | some pk, some (.v ak) => ak == pk
      | _, _ => false
  guard invOk
  let bDefs := collectBodyDefs bBlk
  -- `limArg` must be constant across iterations (imm, outer reg, or invariant header param)
  let limAtPh ← match limArg with
    | .imm k => some (.imm k)
    | .v r =>
        if r == iv || bDefs.contains r then none
        else match listIndexOf ps r with
        | some k => eInit.args[k]?
        | none => some (.v r)
  -- No block other than `b` may use any register defined in `b`
  let usesDisj := (List.range n).all fun u =>
    if u == b then true
    else match F.blocks[u]? with
      | some blk => blockUsesDisjoint blk bDefs
      | none => false
  guard usesDisj
  let off := nextFreshVReg F
  guard (0 < off && funcRegsLt F off)
  let info ← analyzeStripMine4Body ps ivIdx iv step bDefs off bBlk.body.toList
  guard (!info.emitted.isEmpty)
  guard (info.minIv ≤ 16)
  guard (info.ivMap.get? ivNext == some (.ivOff (step : Int)))
  some {
    ph, h, b, ivIdx, iv, step, limArg, limAtPh,
    initArgs := eInit.args, ivInit, exitEdge, ivNext, off, info
  }

/-- Upper safety bound `< 2^58` ensuring `lim4 + 4 * step + 16 < 2^64` (no 64-bit wrap). -/
def smLim58 : Word := UInt64.ofNat (2 ^ 58)

/-- Build the 4× strip-mined function from a validated `StripMine4Site` by appending
10 fresh blocks `[g0, g1, hopOrig0, g2, hopOrig1, hopFast, hopOrig2, h4, fastBody, hopTail]`
at indices `n .. n + 9` while keeping all original blocks `0 .. n - 1` at their exact indices
(redirecting only `ph`'s unconditional jump from `h` to `g0`). -/
def buildStripMine4Func (F : Func) (site : StripMine4Site) : Func :=
  let n := F.blocks.size
  let ps := (F.blocks[site.h]?.map (·.params)).getD []
  let off := site.off
  let lim4Reg := smLim4Reg off
  let ps4 := (List.range ps.length).map (smParamReg off)
  let iv4Param := smParamReg off site.ivIdx
  let idx0Reg := smIdx0Reg off ps.length
  let ivNext4Reg := smIvNext4Reg off ps.length
  let g0Lbl : Label := n
  let g1Lbl : Label := n + 1
  let hopOrig0Lbl : Label := n + 2
  let g2Lbl : Label := n + 3
  let hopOrig1Lbl : Label := n + 4
  let hopFastLbl : Label := n + 5
  let hopOrig2Lbl : Label := n + 6
  let h4Lbl : Label := n + 7
  let fastBodyLbl : Label := n + 8
  let hopTailLbl : Label := n + 9
  let minLim : Word := UInt64.ofNat (3 * site.step + 1)
  let subAmt : Word := UInt64.ofNat (3 * site.step)
  let minIvW : Word := UInt64.ofNat site.info.minIv
  let step4W : Word := UInt64.ofNat (4 * site.step)
  -- Redirect `ph`'s jump from `h` to `g0`
  let origBlocks : Array Block :=
    match F.blocks[site.ph]? with
    | some phBlk =>
        F.blocks.set! site.ph { phBlk with term := .jump { target := g0Lbl, args := [] } }
    | none => F.blocks
  let g0Blk : Block :=
    { params := [], body := #[]
      term := .br .uge .w64 site.limAtPh (.imm minLim)
        { target := g1Lbl, args := [] } { target := hopOrig0Lbl, args := [] }
      cold := false }
  let g1Blk : Block :=
    { params := [], body := #[.assign lim4Reg (.bin .sub .w64 site.limAtPh (.imm subAmt))]
      term := .br .ult .w64 (.v lim4Reg) (.imm smLim58)
        { target := g2Lbl, args := [] } { target := hopOrig1Lbl, args := [] }
      cold := false }
  let hopOrig0Blk : Block :=
    { params := [], body := #[],
      term := .jump { target := site.h, args := site.initArgs }, cold := true }
  let g2Blk : Block :=
    { params := [], body := #[]
      term := .br .uge .w64 site.ivInit (.imm minIvW)
        { target := hopFastLbl, args := [] } { target := hopOrig2Lbl, args := [] }
      cold := false }
  let hopOrig1Blk : Block :=
    { params := [], body := #[],
      term := .jump { target := site.h, args := site.initArgs }, cold := true }
  let hopFastBlk : Block :=
    { params := [], body := #[],
      term := .jump { target := h4Lbl, args := site.initArgs }, cold := false }
  let hopOrig2Blk : Block :=
    { params := [], body := #[],
      term := .jump { target := site.h, args := site.initArgs }, cold := true }
  let h4Blk : Block :=
    { params := ps4, body := #[]
      term := .br .ult .w64 (.v iv4Param) (.v lim4Reg)
        { target := fastBodyLbl, args := [] } { target := hopTailLbl, args := [] }
      cold := false }
  let prefixStmts : List Stmt :=
    if site.step == 2 then [.assign idx0Reg (.bin .shr .w64 (.v iv4Param) (.imm 1))] else []
  let laneStmts : List Stmt :=
    [0, 1, 2, 3].flatMap fun lane =>
      site.info.emitted.map
        (smEmitStmt ps site.ivIdx site.step site.info.ivMap site.info.nonIvDefs off lane)
  let tailIvStmt : Stmt := .assign ivNext4Reg (.bin .add .w64 (.v iv4Param) (.imm step4W))
  let backArgs4 : List Arg :=
    (List.range ps.length).map fun k =>
      if k == site.ivIdx then .v ivNext4Reg else .v (smParamReg off k)
  let fastBodyBlk : Block :=
    { params := []
      body := (prefixStmts ++ laneStmts ++ [tailIvStmt]).toArray
      term := .jump { target := h4Lbl, args := backArgs4 }
      cold := false }
  let hopTailBlk : Block :=
    { params := [], body := #[],
      term := .jump { target := site.h, args := ps4.map .v }, cold := false }
  let extra : Array Block :=
    #[g0Blk, g1Blk, hopOrig0Blk, g2Blk, hopOrig1Blk, hopFastBlk, hopOrig2Blk,
      h4Blk, fastBodyBlk, hopTailBlk]
  { F with blocks := origBlocks ++ extra }

/-- Apply 4× straight-line strip-mining at `(fi, ph, h, b, ivIdx, step)` if checks pass. -/
def stripMine4LoopSite (p : Program) (fi : FunId) (ph h b ivIdx step : Nat) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match checkStripMine4Site F ph h b ivIdx step with
      | none => none
      | some site => some { p with funcs := p.funcs.set! fi (buildStripMine4Func F site) }

/-- Checked single-site 4× strip-mining preserving `Program.wellFormed`. -/
def stripMine4LoopSiteChecked (p : Program) (fi : FunId) (ph h b ivIdx step : Nat) :
    Program × Bool :=
  match stripMine4LoopSite p fi ph h b ivIdx step with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-- Untrusted heuristic finder: locate a qualifying indexed array-store 2-block loop
`(ph, h, b, ivIdx, step)` in `F` for 4× straight-line strip-mining. -/
def findStripMine4Site (F : Func) : Option (Label × Label × Label × Nat × Nat) :=
  let n := F.blocks.size
  if n < 3 || n > 400 then none
  else
    (List.range n).reverse.findSome? fun h =>
      match F.blocks[h]? with
      | none => none
      | some hBlk =>
          if hBlk.cold || !hBlk.body.isEmpty || hBlk.params.isEmpty then none
          else match hBlk.term with
          | .br .ult .w64 (.v iv) _ eT _ =>
              let b := eT.target
              match listIndexOf hBlk.params iv, F.blocks[b]? with
              | some ivIdx, some bBlk =>
                  let hasIndexedStore := bBlk.body.any fun
                    | .store _ m _ => m.index.isSome
                    | _ => false
                  if !hasIndexedStore || bBlk.body.size > 24 then none
                  else
                    -- Find a preheader `ph` jumping unconditionally to `h`
                    (List.range n).findSome? fun ph =>
                      if ph == h || ph == b then none
                      else match F.blocks[ph]? with
                      | some phBlk =>
                          match phBlk.term with
                          | .jump e =>
                              if e.target == h then
                                [1, 2].findSome? fun step =>
                                  match checkStripMine4Site F ph h b ivIdx step with
                                  | some _ => some (ph, h, b, ivIdx, step)
                                  | none => none
                              else none
                          | _ => none
                      | none => none
              | _, _ => none
          | _ => none

/-- Clock bound for `fuel` applications of `stripMine4LoopSiteChecked` (`k ↦ 4k + 3` iterated). -/
def stripMine4Clock : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => 4 * stripMine4Clock n k + 3

/-- Iterated 4× straight-line array-loop strip-mining across functions of `p` (at most one loop
per function, up to `fuel` functions). -/
def stripMine4ProgramFuel : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      let found := (List.range p.funcs.size).findSome? fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with
        | some F =>
            (findStripMine4Site F).map fun (ph, h, b, ivIdx, step) => (fi, ph, h, b, ivIdx, step)
        | none => none
      match found with
      | none => p
      | some (fi, ph, h, b, ivIdx, step) =>
          let (p1, ch) := stripMine4LoopSiteChecked p fi ph h b ivIdx step
          if ch then stripMine4ProgramFuel fuel (doneFns.insert fi) p1 else p

/-- Default fuel for `stripMine4Program`. -/
def stripMine4Fuel : Nat := 8

/-- Certified 4× straight-line array-loop strip-mining pass over a `Lir.Program`. -/
def stripMine4Program (p : Program) : Program :=
  stripMine4ProgramFuel stripMine4Fuel .leaf p

end IxCC.Lir.Opt
