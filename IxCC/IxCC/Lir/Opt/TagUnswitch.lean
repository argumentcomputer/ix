import IxCC.Lir.Opt.Driver

/-!
# Pointer-tag loop unswitching, a certificate producer (`Lir.Opt.TagUnswitch`)

On the plain-RC route an array value is either a heap pointer (even) or the empty-array
immediate `1`, so every inline array access of `Cfg.Rc.ArrayInline` first tests
`br tnz arr, 1` (to the trap or to the size-1 path). In a loop over arrays defined before the
loop the outcome of that test never changes, but it is paid on every iteration: two
instructions per array per iteration in IxMP's limb kernels.

`unswitchProgram` versions each such loop: the loop's dedicated preheader gets a chain of guards
`br tz arr, 1`, one per loop-invariant array the loop tests and accesses; if every guard holds,
control enters a copy of the region the loop header dominates, otherwise the original loop. In
the copy the tests are decided by the guard facts, and `gvnFunc` folds them. Nothing is hoisted
from memory: the guards read registers only.

**Soundness does not depend on this file.** It is an untrusted producer that runs after the
replayed pipeline, in `Recheck.OptReplay`'s plain-RC certificate producer: its output is the
certificate's `optLir`, which the verifier (`Recheck.OptReplay.runOptRc`) validates against its own
replay of `Lir.Opt.run` with the proved validator (`checkOptCert`, i.e. `checkProgramWithPlan`).
This file is not replayed and carries no proof. It keeps a function only where
`checkFuncWithPlan` already accepts the result, so the certificate it produces is accepted.

Limits: call-free loops of at most `maxLoopBlocks` hot blocks whose header region has at most
`maxRegionBlocks` hot blocks (cold blocks, the trap relays and slow paths each array access brings,
are not counted: they add copy size but never run on the fast path), with at most
`maxRegionTotal` blocks in all, at most `maxGuards` arrays per loop, and a function grows to at most
`2 · size + maxGrowth` blocks.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.TagUnswitch

open IxCC.Lir (VReg Label Arg Addr Base Rhs LimbOp Stmt Edge Term Block Func Program)
open IxCC.Lir.Opt (naturalLoopNodes defBlockMap nextFreshVReg insertPreheader shiftEdgeTargets
  shiftTermTargets gvnFunc checkFuncWithPlan inferFuncPlan isTrivialStub maxLocalOptBlocks)

def maxLoopBlocks : Nat := 64
def maxRegionBlocks : Nat := 192
def maxRegionTotal : Nat := 384
def maxEntryBlocks : Nat := 1000
def maxGuards : Nat := 4
def maxGrowth : Nat := 160

/-! ## Renaming the copied region -/

def rv (m : Src.NatMap VReg) (x : VReg) : VReg := m.getD x x

def rArg (m : Src.NatMap VReg) : Arg → Arg
  | .v x => .v (rv m x)
  | .imm w => .imm w

def rAddr (m : Src.NatMap VReg) (ad : Addr) : Addr :=
  { ad with
    base := match ad.base with
      | some (.v x) => some (.v (rv m x))
      | b => b
    index := ad.index.map fun (x, s) => (rv m x, s) }

def rRhs (m : Src.NatMap VReg) : Rhs → Rhs
  | .arg a => .arg (rArg m a)
  | .bin o w a b => .bin o w (rArg m a) (rArg m b)
  | .load w e ad => .load w e (rAddr m ad)
  | .addr ad => .addr (rAddr m ad)
  | .select c w a b t f => .select c w (rArg m a) (rArg m b) (rArg m t) (rArg m f)
  | .test c w a b => .test c w (rArg m a) (rArg m b)
  | .bsr64 a => .bsr64 (rArg m a)

def rLimb (m : Src.NatMap VReg) : LimbOp → LimbOp
  | .mulWide64 a b => .mulWide64 (rArg m a) (rArg m b)
  | .divWide64 hi lo d => .divWide64 (rArg m hi) (rArg m lo) (rArg m d)
  | .addCarry64 a b c => .addCarry64 (rArg m a) (rArg m b) (rArg m c)
  | .subBorrow64 a b c => .subBorrow64 (rArg m a) (rArg m b) (rArg m c)
  | .mulAddCarry64 a b acc c => .mulAddCarry64 (rArg m a) (rArg m b) (rArg m acc) (rArg m c)

def rStmt (m : Src.NatMap VReg) : Stmt → Stmt
  | .assign x r => .assign (rv m x) (rRhs m r)
  | .limb r1 r2 op => .limb (rv m r1) (rv m r2) (rLimb m op)
  | .store w ad a => .store w (rAddr m ad) (rArg m a)
  | .call rs f as => .call (rs.map (rv m)) f (as.map (rArg m))

/-- An edge relabelled by `lab`, its arguments renamed by `m`. -/
def rEdge (m : Src.NatMap VReg) (lab : Label → Label) (e : Edge) : Edge :=
  { target := lab e.target, args := e.args.map (rArg m) }

def rTerm (m : Src.NatMap VReg) (lab : Label → Label) : Term → Term
  | .jump e => .jump (rEdge m lab e)
  | .br c w a b t f => .br c w (rArg m a) (rArg m b) (rEdge m lab t) (rEdge m lab f)
  | .brOvf o x a b ok ovf =>
      .brOvf o (rv m x) (rArg m a) (rArg m b) (rEdge m lab ok) (rEdge m lab ovf)
  | .ret as => .ret (as.map (rArg m))
  | .tail f as => .tail f (as.map (rArg m))
  | .fail r => .fail r
  | .trap => .trap

/-! ## The transformation -/

/-- The register a terminator tests for the empty-array immediate (`br tnz/tz arr, 1`). -/
def tagTest? : Term → Option VReg
  | .br .tnz .w64 (.v a) (.imm 1) _ _ => some a
  | .br .tz .w64 (.v a) (.imm 1) _ _ => some a
  | _ => none

/-- Whether `s` loads or stores at an address whose base is `x`. -/
def accessesBase (x : VReg) (s : Stmt) : Bool :=
  let baseIs (m : Addr) : Bool := match m.base with
    | some (.v y) => y == x
    | _ => false
  match s with
  | .assign _ (.load _ _ m) => baseIs m
  | .store _ m _ => baseIs m
  | _ => false

/-- Whether `s` stores at an address whose base is `x`. -/
def storesToBase (x : VReg) (s : Stmt) : Bool :=
  match s with
  | .store _ m _ => match m.base with
    | some (.v y) => y == x
    | _ => false
  | _ => false

/-- The loop headers of `F`, innermost (highest label) first. -/
def loopHeaders (F : Func) : List Label :=
  let n := F.blocks.size
  let doms := F.dominators
  let preds := F.preds
  ((List.range n).filter fun h =>
    h > 0 && (preds[h]?.getD []).any fun b => Lir.Func.dominates doms h b).reverse

/-- Unswitch the loop at header `h`, which must have a dedicated preheader `ph`. Returns the new
function with `(cut, delta)`: every old label `≥ cut` moved up by `delta`. Errors: `some loopNodes`
when the loop qualifies but has no dedicated preheader, `none` when it does not qualify. -/
def unswitchCore (F : Func) (h : Label) : Except (Option Src.NatSet) (Func × Nat × Nat) := do
  let n := F.blocks.size
  if h == 0 || h ≥ n then throw none
  let doms := F.dominators
  let preds := F.preds
  let backSrcs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
  if backSrcs.isEmpty then throw none
  let loopNodes := naturalLoopNodes n preds h backSrcs
  let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
  let hotCount (bs : List Label) : Nat :=
    bs.countP fun b => match F.blocks[b]? with
      | some blk => !blk.cold
      | none => true
  if hotCount loopList > maxLoopBlocks || loopList.length > maxRegionTotal then throw none
  let some hdr := F.blocks[h]? | throw none
  if hdr.cold then throw none
  let blocksOf : List Block := loopList.filterMap fun b => F.blocks[b]?
  if blocksOf.length != loopList.length then throw none
  if blocksOf.any (fun blk => blk.body.any fun | .call .. => true | _ => false) then throw none
  let defMap := defBlockMap F
  let above (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => db != h && Lir.Func.dominates doms db h
    | none => false
  let accessed (x : VReg) : Bool := blocksOf.any fun blk => blk.body.any (accessesBase x)
  let arrs := ((blocksOf.filterMap fun blk => tagTest? blk.term).eraseDups.filter fun a =>
    above a && accessed a).take maxGuards
  if arrs.isEmpty then throw none
  -- Profitability: only a loop that writes into one of the arrays it would guard (a kernel over an
  -- array window, which runs the window's length). A read-only loop such as a search usually stops
  -- after a few iterations, where the entry guards cost what the copy saves and the copy only adds
  -- text, compile time and certificate (`array-qsort`'s `scanRight`/`scanLeft`, notes/loops.md 8).
  unless arrs.any (fun a => blocksOf.any fun blk => blk.body.any (storesToBase a)) do throw none
  -- a dedicated preheader `ph < h` ending in `jump h`
  let outside := ((preds[h]?.getD []).filter fun p => !loopNodes.contains p).eraseDups
  let dedicated? : Option (Label × Edge) :=
    match outside with
    | [ph] =>
      match F.blocks[ph]? with
      | some phBlk =>
        match phBlk.term with
        | .jump e => if e.target == h && ph < h then some (ph, e) else none
        | _ => none
      | none => none
    | _ => none
  match dedicated? with
  | none => if outside.isEmpty then throw none else throw (some loopNodes)
  | some (ph, eToH) =>
    let some phBlk := F.blocks[ph]? | throw none
    let region := (List.range n).filter fun b => Lir.Func.dominates doms h b
    if hotCount region > maxRegionBlocks || region.length > maxRegionTotal then throw none
    -- Layout (labels after the change): the guard chain and the hops back into the original
    -- loop are inserted right after `ph`, so every entry into the original loop stays a forward
    -- edge (`inferFuncPlan` follows only forward relays into a loop header); everything from
    -- `ph + 1` on moves up by `delta`. The hop into the copy and the copy are appended.
    let k := arrs.length
    let cut := ph + 1
    let delta := 2 * k - 1
    let shift (l : Label) : Label := if l ≥ cut then l + delta else l
    let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
    let hopOrig (i : Nat) : Label := cut + (k - 1) + i
    let hopFast : Label := n + delta
    let fastBase : Label := n + delta + 1
    let fastLab : Src.NatMap Label :=
      region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
    let lab (l : Label) : Label := fastLab.getD l l
    let defs := (region.flatMap fun b => match F.blocks[b]? with
      | some blk => blk.defs
      | none => []).eraseDups
    let (ren, _) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
      fun (m, fr) v => (m.insert v fr, fr + 1)
    let eToH' : Edge := shiftEdgeTargets cut delta eToH
    let guard (i : Nat) : Term :=
      .br .tz .w64 (.v (arrs.getD i 0)) (.imm 1)
        { target := if i + 1 < k then gLabel (i + 1) else hopFast }
        { target := hopOrig i }
    let shifted (blk : Block) : Block := { blk with term := shiftTermTargets cut delta blk.term }
    let before : List Block := (List.range cut).filterMap fun b =>
      if b == ph then some { phBlk with term := guard 0 } else F.blocks[b]?.map shifted
    let gBlocks : List Block := (List.range (k - 1)).map fun j =>
      { params := [], body := #[], term := guard (j + 1), cold := phBlk.cold }
    let oBlocks : List Block := (List.range k).map fun _ =>
      { params := [], body := #[], term := .jump eToH', cold := true }
    let after : List Block := (List.range (n - cut)).filterMap fun d => F.blocks[cut + d]?.map shifted
    let fBlock : Block :=
      { params := [], body := #[], term := .jump { eToH' with target := lab (shift h) },
        cold := phBlk.cold }
    let fast : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
      { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
        term := rTerm ren lab (shiftTermTargets cut delta blk.term), cold := blk.cold }
    return ({ F with blocks := (before ++ gBlocks ++ oBlocks ++ after ++ [fBlock] ++ fast).toArray },
      cut, delta)

/-- `unswitchCore`, inserting a dedicated preheader first when the loop qualifies but lacks one. -/
def unswitchAt (F : Func) (h : Label) : Option (Func × Nat × Nat) :=
  match unswitchCore F h with
  | .ok r => some r
  | .error none => none
  | .error (some loopNodes) =>
    -- `insertPreheader` moves every label `≥ h` up by one; the core's own move follows.
    let (F', _) := insertPreheader F h loopNodes
    match unswitchCore F' (h + 1) with
    | .ok r => some r
    | .error _ => none

/-- The loops at `hs` (labels of the original function, innermost first, so a preheader inserted
for one never moves the next), each unswitched once; `adj` maps an original label to its label
in `cur`. -/
def unswitchLoops (limit : Nat) (adj : Label → Label) : List Label → Func → Func
  | [], cur => cur
  | h :: rest, cur =>
    if cur.blocks.size > limit then cur
    else match unswitchAt cur (adj h) with
      | some (G, cut, delta) =>
        unswitchLoops limit (fun l => let l' := adj l; if l' ≥ cut then l' + delta else l') rest G
      | none => unswitchLoops limit adj rest cur

/-- Blocks reachable from `start` in `F`, in ascending label order. -/
def reachableFrom (F : Func) (start : Label) : List Label :=
  let n := F.blocks.size
  let rec go : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, l :: work, seen =>
        if l ≥ n || seen.contains l then go fuel work seen
        else
          let seen' := seen.insert l
          let succs := match F.blocks[l]? with
            | some blk => blk.term.edges.map Edge.target
            | none => []
          go fuel (succs ++ work) seen'
  let seen := go (n * 4 + 1) [start] .leaf
  (seen.toList.map Prod.fst).mergeSort (· ≤ ·)

/-- Straight-line entry pointer-tag unswitching for call-free loop-free functions with repeated
array parameter tag tests (`br tnz/tz arr, 1`) and at least one store into a guarded array.
Inserts a `br tz arr, 1` guard chain at entry (`b0` if `jump`, or along `b0`'s even-pointer arm
if `b0` already begins with `br tnz/tz a0, 1`) routing into a renamed clone of the reachable
region where all guarded pointer-tag checks fold away under `gvnFunc`. -/
def unswitchEntry (F : Func) : Option Func := do
  let n := F.blocks.size
  if n < 2 || n > maxEntryBlocks then failure
  if F.blocks.any (fun blk => blk.body.any fun | .call .. => true | _ => false) then failure
  let some b0 := F.blocks[0]? | failure
  if b0.cold || !b0.body.isEmpty then failure
  let (eEntry, alreadyEven?, isJump) ←
    match b0.term with
    | .jump e => some (e, none, true)
    | .br .tnz .w64 (.v a0) (.imm 1) _ f => some (f, some a0, false)
    | .br .tz .w64 (.v a0) (.imm 1) t _ => some (t, some a0, false)
    | _ => none
  let region := reachableFrom F eEntry.target
  if region.isEmpty || region.contains 0 then failure
  let regionBlocks := region.filterMap fun b => F.blocks[b]?
  if regionBlocks.length != region.length then failure
  let testCount (x : VReg) : Nat := regionBlocks.countP fun blk => tagTest? blk.term == some x
  let accessed (x : VReg) : Bool := regionBlocks.any fun blk => blk.body.any (accessesBase x)
  let candParams := F.params.eraseDups.filter fun p =>
    alreadyEven? != some p && accessed p && testCount p ≥ 2
  let ranked := candParams.mergeSort fun a b => testCount a ≥ testCount b
  let arrs := ranked.take maxGuards
  if arrs.isEmpty then failure
  let allGuarded := match alreadyEven? with | some a0 => a0 :: arrs | none => arrs
  let totalTests := allGuarded.foldl (fun acc x => acc + testCount x) 0
  if totalTests < 4 then failure
  if !(allGuarded.any fun a => regionBlocks.any fun blk => blk.body.any (storesToBase a)) then failure
  let k := arrs.length
  let cut : Label := 1
  let delta : Nat := if isJump then k - 1 else k
  let gLabel (i : Nat) : Label := if isJump then i else 1 + i
  let shift (l : Label) : Label := if l ≥ cut then l + delta else l
  let fastBase : Label := n + delta
  let fastLab : Src.NatMap Label :=
    region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
  let lab (l : Label) : Label := fastLab.getD l l
  let defs := (regionBlocks.flatMap Block.defs).eraseDups
  let (ren, _) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let eEntry' : Edge := shiftEdgeTargets cut delta eEntry
  let mkGuard (i : Nat) : Term :=
    .br .tz .w64 (.v (arrs.getD i 0)) (.imm 1)
      (if i + 1 < k then { target := gLabel (i + 1) } else { eEntry' with target := lab (shift eEntry.target) })
      eEntry'
  let b0' : Block :=
    if isJump then { b0 with term := mkGuard 0 }
    else match b0.term with
      | .br .tnz .w64 (.v a0) (.imm 1) t _ =>
          { b0 with term := .br .tnz .w64 (.v a0) (.imm 1) (shiftEdgeTargets cut delta t) { target := gLabel 0 } }
      | .br .tz .w64 (.v a0) (.imm 1) _ f =>
          { b0 with term := .br .tz .w64 (.v a0) (.imm 1) { target := gLabel 0 } (shiftEdgeTargets cut delta f) }
      | _ => b0
  let gBlocks : List Block :=
    if isJump then
      (List.range (k - 1)).map fun j =>
        { params := [], body := #[], term := mkGuard (j + 1), cold := false }
    else
      (List.range k).map fun i =>
        { params := [], body := #[], term := mkGuard i, cold := false }
  let after : List Block := (List.range (n - 1)).filterMap fun d =>
    F.blocks[1 + d]?.map fun blk => { blk with term := shiftTermTargets cut delta blk.term }
  let fast : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
    { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
      term := rTerm ren lab (shiftTermTargets cut delta blk.term), cold := blk.cold }
  some { F with blocks := ([b0'] ++ gBlocks ++ after ++ fast).toArray }

/-- Unswitch every qualifying loop of `F` (innermost first), or entry-unswitch a qualifying
call-free straight-line function, fold the decided tests with `gvnFunc`, and keep the result only
if the proved validator accepts it against `F`. -/
def unswitchFunc (F : Func) : Func :=
  if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then F
  else
    let n := F.blocks.size
    let hs := loopHeaders F
    let G :=
      if hs.isEmpty then (unswitchEntry F).getD F
      else unswitchLoops (2 * n + maxGrowth) id hs F
    if G == F then F
    else
      let G' := gvnFunc G
      if G'.blocks.size ≤ maxLocalOptBlocks && checkFuncWithPlan F G' (inferFuncPlan F G') then G'
      else F

/-- `unswitchFunc` on every function of `p` (the output of `Lir.Opt.run`), each kept only if it is
also well formed in `p`. The plain-RC `--opt` certificate producer's `optLir`. -/
def unswitchProgram (p : Program) : Program :=
  { p with funcs := (List.range p.funcs.size).toArray.map fun fi =>
      match p.funcs[fi]? with
      | none => default
      | some F =>
        let G := unswitchFunc F
        if G != F && (G.checkShape p fi).toBool && (G.checkSsa fi).toBool then G else F }

end IxCC.Lir.Opt.TagUnswitch
