import IxCC.Lir.WellFormed
import IxCC.Lir.Opt.MergeJump
import IxCC.Lir.Opt.Unroll

/-!
# Directly-verified dead-load sinking (`Lir.Opt.SinkLoad`)

Sinks a pure `.assign x (.load w ext addr)` statement from a branching block `b`
past its terminator into one exclusive successor subgraph (`t1`, keeping `x`), or
into two disjoint exclusive successor subgraphs (`t1` keeping `x`, `t2` renaming
`x → x2` with fresh `x2`) when sinking enables cascading removal of dead constructor
field loads from hot RC fast paths (e.g., `rbmap_fbip`'s `ins` and `zip`, `rbmap`,
`deriv`, `boyer`, `knuth-bendix`).

Soundness is proved directly via `Sem.Forward` in `IxCC.Lir.Proof.Opt.SinkLoad`
(`sinkLoadSite_sim : Sem.Sim Eq id`), preserving exact clock counts.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word)

/-! ## Renaming a single read-only register `oldR → newR` -/

def slRenArg (oldR newR : VReg) : Arg → Arg
  | .v r => .v (if r == oldR then newR else r)
  | .imm k => .imm k

def slRenBase (oldR newR : VReg) : Base → Base
  | .v r => .v (if r == oldR then newR else r)
  | .ctx => .ctx

def slRenAddr (oldR newR : VReg) (m : Addr) : Addr :=
  { base := m.base.map (slRenBase oldR newR)
    index := m.index.map fun (r, sc) => (if r == oldR then newR else r, sc)
    disp := m.disp }

def slRenRhs (oldR newR : VReg) : Rhs → Rhs
  | .arg a => .arg (slRenArg oldR newR a)
  | .bin o w a b => .bin o w (slRenArg oldR newR a) (slRenArg oldR newR b)
  | .load w ext m => .load w ext (slRenAddr oldR newR m)
  | .addr m => .addr (slRenAddr oldR newR m)
  | .select c w a b t f =>
      .select c w (slRenArg oldR newR a) (slRenArg oldR newR b)
        (slRenArg oldR newR t) (slRenArg oldR newR f)
  | .test c w a b => .test c w (slRenArg oldR newR a) (slRenArg oldR newR b)
  | .bsr64 a => .bsr64 (slRenArg oldR newR a)

def slRenLimbOp (oldR newR : VReg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (slRenArg oldR newR a) (slRenArg oldR newR b)
  | .divWide64 hi lo d => .divWide64 (slRenArg oldR newR hi) (slRenArg oldR newR lo) (slRenArg oldR newR d)
  | .addCarry64 a b c => .addCarry64 (slRenArg oldR newR a) (slRenArg oldR newR b) (slRenArg oldR newR c)
  | .subBorrow64 a b c => .subBorrow64 (slRenArg oldR newR a) (slRenArg oldR newR b) (slRenArg oldR newR c)
  | .mulAddCarry64 a b acc c =>
      .mulAddCarry64 (slRenArg oldR newR a) (slRenArg oldR newR b)
        (slRenArg oldR newR acc) (slRenArg oldR newR c)

def slRenStmt (oldR newR : VReg) : Stmt → Stmt
  | .assign d rhs => .assign d (slRenRhs oldR newR rhs)
  | .limb d1 d2 op => .limb d1 d2 (slRenLimbOp oldR newR op)
  | .store w m a => .store w (slRenAddr oldR newR m) (slRenArg oldR newR a)
  | .call rs f as => .call rs f (as.map (slRenArg oldR newR))

def slRenEdge (oldR newR : VReg) (e : Edge) : Edge :=
  { e with args := e.args.map (slRenArg oldR newR) }

def slRenTerm (oldR newR : VReg) : Term → Term
  | .jump e => .jump (slRenEdge oldR newR e)
  | .br c w a b t f =>
      .br c w (slRenArg oldR newR a) (slRenArg oldR newR b)
        (slRenEdge oldR newR t) (slRenEdge oldR newR f)
  | .brOvf o d a b ok ovf =>
      .brOvf o d (slRenArg oldR newR a) (slRenArg oldR newR b)
        (slRenEdge oldR newR ok) (slRenEdge oldR newR ovf)
  | .ret as => .ret (as.map (slRenArg oldR newR))
  | .tail f as => .tail f (as.map (slRenArg oldR newR))
  | .fail r => .fail r
  | .trap => .trap

def slRenBlock (oldR newR : VReg) (blk : Block) : Block :=
  { blk with
    body := blk.body.map (slRenStmt oldR newR)
    term := slRenTerm oldR newR blk.term }

/-! ## Decidable soundness checker -/

def slStmtTouchesMem : Stmt → Bool
  | .store .. | .call .. => true
  | _ => false

def slBlkUsesReg (blk : Block) (r : VReg) : Bool :=
  blk.body.any (fun s => s.uses.contains r) ||
  blk.term.uses.contains r ||
  blk.term.edgeUses.contains r

def slBlkDefsReg (blk : Block) (r : VReg) : Bool :=
  blk.params.contains r ||
  blk.body.any (fun s => s.defs.contains r) ||
  blk.term.defs.contains r

def slBlkMentionsReg (blk : Block) (r : VReg) : Bool :=
  slBlkUsesReg blk r || slBlkDefsReg blk r

def slFuncMentionsReg (F : Func) (r : VReg) : Bool :=
  F.params.contains r || F.blocks.any (fun blk => slBlkMentionsReg blk r)

/-- Region code of block `u`: `1` in `inSub1`, `2` in `inSub2` (when `t2?.isSome`), else `0`. -/
def slRegion (inSub1 : Array Bool) (has2 : Bool) (inSub2 : Array Bool) (u : Label) : Nat :=
  if inSub1.getD u false then 1
  else if has2 && inSub2.getD u false then 2
  else 0

/-- Decidable soundness certificate for sinking `.assign x (.load w ext addr)` from block `b`
position `pos` into exclusive subgraph `(t1, inSub1)` (and optionally disjoint `(t2, x2, inSub2)`). -/
def sinkLoadOk (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext) (addr : Addr)
    (t1 : Label) (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) : Bool :=
  let n := F.blocks.size
  let has2 := t2?.isSome
  if n == 0 || b ≥ n || t1 ≤ b || t1 ≥ n then false
  else if inSub1.size != n || inSub1.getD 0 false || inSub1.getD b false || !inSub1.getD t1 false then false
  else
    let ok2 : Bool := match t2? with
      | none => true
      | some (t2, x2) =>
          b < t2 && t2 < n && t2 != t1 &&
          inSub2.size == n && !inSub2.getD 0 false && !inSub2.getD b false && inSub2.getD t2 false &&
          x2 != x && !slFuncMentionsReg F x2 &&
          (List.range n).all fun u => !(inSub1.getD u false && inSub2.getD u false)
    if !ok2 then false
    else
      match F.blocks[b]?, F.blocks[t1]? with
      | some blkB, some blkT1 =>
          let addrUses := addr.uses
          let okB : Bool :=
            match blkB.body[pos]? with
            | some (.assign x' (.load w' ext' addr')) =>
                x' == x && w' == w && ext' == ext && addr' == addr &&
                !addrUses.contains x &&
                (blkB.body.toList.take pos).all (fun s => !s.uses.contains x) &&
                (blkB.body.toList.drop (pos + 1)).all (fun s =>
                  !slStmtTouchesMem s &&
                  !s.uses.contains x && !s.defs.contains x &&
                  s.defs.all (fun d => !addrUses.contains d)) &&
                !blkB.term.uses.contains x && !blkB.term.edgeUses.contains x &&
                !blkB.term.defs.contains x &&
                blkB.term.defs.all (fun d => !addrUses.contains d)
            | _ => false
          let okT1 : Bool :=
            !blkT1.params.contains x && blkT1.params.all (fun p => !addrUses.contains p)
          let okT2 : Bool := match t2? with
            | none => true
            | some (t2, _) =>
                match F.blocks[t2]? with
                | some blkT2 => !blkT2.params.contains x && blkT2.params.all (fun p => !addrUses.contains p)
                | none => false
          if !okB || !okT1 || !okT2 then false
          else
            let t2Lbl? := t2?.map Prod.fst
            (List.range n).all fun u =>
              match F.blocks[u]? with
              | none => false
              | some blkU =>
                  let regU := slRegion inSub1 has2 inSub2 u
                  if regU == 0 then
                    (u == b || !slBlkMentionsReg blkU x) &&
                    blkU.term.edges.all fun e =>
                      e.target < n &&
                      (slRegion inSub1 has2 inSub2 e.target == 0 ||
                       (u == b && (e.target == t1 || t2Lbl? == some e.target)))
                  else if regU == 1 then
                    blkU.term.edges.all fun e =>
                      e.target < n && slRegion inSub1 has2 inSub2 e.target != 2 && e.target != t1
                  else
                    !slBlkDefsReg blkU x &&
                    blkU.term.edges.all fun e =>
                      e.target < n && slRegion inSub1 has2 inSub2 e.target != 1 && t2Lbl? != some e.target
      | _, _ => false

/-- Build the transformed function with `.assign x (.load w ext addr)` removed from block `b`
at `pos`, prepended to `t1`, and (when `t2? = some (t2, x2)`) renamed `x → x2` in `inSub2`
and prepended as `.assign x2 (.load w ext addr)` to `t2`. -/
def buildSinkLoadFunc (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext) (addr : Addr)
    (t1 : Label) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) : Func :=
  let blocks' := (List.range F.blocks.size).toArray.map fun u =>
    match F.blocks[u]? with
    | none => default
    | some blk =>
        if u == b then
          { blk with body := (blk.body.toList.eraseIdx pos).toArray }
        else if u == t1 then
          { blk with body := #[.assign x (.load w ext addr)] ++ blk.body }
        else
          match t2? with
          | some (t2, x2) =>
              if inSub2.getD u false then
                let ren := slRenBlock x x2 blk
                if u == t2 then
                  { ren with body := #[.assign x2 (.load w ext addr)] ++ ren.body }
                else ren
              else blk
          | none => blk
  { F with blocks := blocks' }

/-- Verified single-function dead-load sinking step on `p` at `fi`. -/
def sinkLoadSite (p : Program) (fi : FunId) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (inSub1 : Array Bool) (t2? : Option (Label × VReg))
    (inSub2 : Array Bool) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      if sinkLoadOk F b pos x w ext addr t1 inSub1 t2? inSub2 then
        some { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) }
      else none

/-! ## Untrusted heuristic site finder -/

/-- Compute blocks exclusively reachable from `0` via edge `b → target` (i.e., `!(reachWithout F b target)`). -/
private def computeExclSubgraph (F : Func) (b target : Label) : Array Bool :=
  let n := F.blocks.size
  if n == 0 || b ≥ n || target ≥ n then Array.replicate n false
  else
    let rec bfs (fuel : Nat) (wl : List Label) (vis : Array Bool) : Array Bool :=
      match fuel, wl with
      | 0, _ | _, [] => vis
      | fuel + 1, u :: rest =>
          match F.blocks[u]? with
          | none => bfs fuel rest vis
          | some blk =>
              let (wl', vis') := blk.term.edges.foldl (init := (rest, vis)) fun (wAcc, vAcc) e =>
                let v := e.target
                if (u == b && v == target) || v ≥ n || vAcc.getD v true then (wAcc, vAcc)
                else (v :: wAcc, vAcc.set! v true)
              bfs fuel wl' vis'
    let vis0 := (Array.replicate n false).set! 0 true
    let reach := bfs (n + 1) [0] vis0
    reach.map (!·)

/-- Check whether `x` is used in any block `u` with `mask[u] == true`. -/
private def maskUsesReg (F : Func) (mask : Array Bool) (x : VReg) : Bool :=
  (List.range F.blocks.size).any fun u =>
    mask.getD u false &&
    match F.blocks[u]? with
    | some blk => slBlkUsesReg blk x
    | none => false

/-- Check whether block `t` is a branch-only relay for `x` (ends in `.br` and does not itself use `x`),
making 2-target sinking worthwhile because `x` can cascade out of a hot path on the next step. -/
private def isCascadeRelay (F : Func) (t : Label) (x : VReg) : Bool :=
  match F.blocks[t]? with
  | none => false
  | some blk =>
      !slBlkUsesReg blk x &&
      match blk.term with
      | .br .. => true
      | _ => false

/-- Quick O(|blk.body|) pre-check: does `blk` have at least one `.load` statement after its
last memory-mutating statement (store/call)? Avoids `computeExclSubgraph` BFS on blocks
with no sinkable loads. -/
private def blkHasTrailingLoad (blk : Block) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | k + 1 =>
        match blk.body[k]? with
        | none => false
        | some s =>
            if slStmtTouchesMem s then false
            else match s with
            | .assign _ (.load ..) => true
            | _ => go k
  go blk.body.size

/-- Find one profitable dead-load sinking site in `F` (single-target or cascading 2-target).
Skips cold blocks and functions with `> 1000` blocks for compile-time scalability. -/
def findSinkLoadSite (F : Func) :
    Option (Nat × Nat × VReg × Width × Ext × Addr × Label × Array Bool × Option (Label × VReg) × Array Bool) :=
  let n := F.blocks.size
  if n < 3 || n > 1000 then none
  else
    let fresh := nextFreshVReg F
    -- Pass 1: prefer pure single-target sinks (eliminates load from the other branch immediately!)
    let single? := (List.range n).findSome? fun b =>
      match F.blocks[b]? with
      | none => none
      | some blk =>
          if blk.cold || !blkHasTrailingLoad blk then none
          else match blk.term with
          | .br _ _ _ _ eT eF =>
              let t1 := eT.target
              let t2 := eF.target
              if t1 == t2 then none
              else
                let subT? : Option (Array Bool) :=
                  if b < t1 && t1 < n then
                    let s := computeExclSubgraph F b t1
                    if s.getD t1 false then some s else none
                  else none
                let subF? : Option (Array Bool) :=
                  if b < t2 && t2 < n then
                    let s := computeExclSubgraph F b t2
                    if s.getD t2 false then some s else none
                  else none
                if subT?.isNone && subF?.isNone then none
                else
                  let len := blk.body.size
                  -- Scan statements backwards from the last statement, stopping at any store/call
                  let rec scan (idx : Nat) :
                      Option (Nat × Nat × VReg × Width × Ext × Addr × Label × Array Bool × Option (Label × VReg) × Array Bool) :=
                    match idx with
                    | 0 => none
                    | k + 1 =>
                        match blk.body[k]? with
                        | none => none
                        | some s =>
                            if slStmtTouchesMem s then none
                            else
                              let hit? := match s with
                                | .assign x (.load w ext addr) =>
                                    let tryOne (tgt : Label) (sub? : Option (Array Bool)) :=
                                      match sub? with
                                      | none => none
                                      | some sub =>
                                          if sinkLoadOk F b k x w ext addr tgt sub none #[] then
                                            some (b, k, x, w, ext, addr, tgt, sub, none, #[])
                                          else none
                                    (tryOne t1 subT?).orElse fun _ => tryOne t2 subF?
                                | _ => none
                              hit?.orElse fun _ => scan k
                  scan len
          | _ => none
    single?.orElse fun _ =>
      -- Pass 2: cascading 2-target sink into disjoint exclusive subgraphs when at least one
      -- target is a branch relay not using `x` (e.g. `rbmap_fbip` `ins` loading fields before key compare!)
      (List.range n).findSome? fun b =>
        match F.blocks[b]? with
        | none => none
        | some blk =>
            if blk.cold || !blkHasTrailingLoad blk then none
            else match blk.term with
            | .br _ _ _ _ eT eF =>
                let t1 := eT.target
                let t2 := eF.target
                if t1 == t2 || !(b < t1 && t1 < n && b < t2 && t2 < n) then none
                else
                  let sub1 := computeExclSubgraph F b t1
                  let sub2 := computeExclSubgraph F b t2
                  if !sub1.getD t1 false || !sub2.getD t2 false then none
                  else
                    let len := blk.body.size
                    let rec scan2 (idx : Nat) :
                        Option (Nat × Nat × VReg × Width × Ext × Addr × Label × Array Bool × Option (Label × VReg) × Array Bool) :=
                      match idx with
                      | 0 => none
                      | k + 1 =>
                          match blk.body[k]? with
                          | none => none
                          | some s =>
                              if slStmtTouchesMem s then none
                              else
                                let hit? := match s with
                                  | .assign x (.load w ext addr) =>
                                      if (isCascadeRelay F t1 x || isCascadeRelay F t2 x) &&
                                         maskUsesReg F sub1 x && maskUsesReg F sub2 x &&
                                         sinkLoadOk F b k x w ext addr t1 sub1 (some (t2, fresh)) sub2 then
                                        some (b, k, x, w, ext, addr, t1, sub1, some (t2, fresh), sub2)
                                      else none
                                  | _ => none
                                hit?.orElse fun _ => scan2 k
                    scan2 len
            | _ => none

end IxCC.Lir.Opt
