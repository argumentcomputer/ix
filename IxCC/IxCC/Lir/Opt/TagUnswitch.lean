import IxCC.Lir.Opt.Gvn
import IxCC.Lir.Opt.Licm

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

**Soundness does not depend on this file.** It is an untrusted producer: `Lir.Opt.runLoopVersion`,
the last validated stage of `Lir.Opt.run`, keeps its output for a function only where the proved
validator `checkProgramWithPlan` accepts it (`runLoopVersion_sim`, proved for any producer). This
file carries no proof. It keeps a function only where `checkFuncWithPlan` already accepts the
result.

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
  shiftTermTargets findLoopUpper gvnFunc hoistDiamondBceFunc checkFuncWithPlan inferFuncPlan)

def maxLoopBlocks : Nat := 96
def maxRegionBlocks : Nat := 320
def maxRegionTotal : Nat := 512
def maxEntryBlocks : Nat := 1000
def maxGuards : Nat := 4
def maxGrowth : Nat := 160

/-- `Lir.Opt.maxLocalOptBlocks` (`Driver.lean` imports this file, so it cannot be used here;
`Driver.lean` checks the two are equal). -/
def maxFuncBlocks : Nat := 2500

/-- `Lir.Opt.isTrivialStub` (same reason; `Driver.lean` checks the two agree). -/
def trivialStub (F : Func) : Bool :=
  F.blocks.size == 0 || (F.blocks.size == 1 && F.blocks[0]!.body.isEmpty) ||
  (F.params.isEmpty && F.blocks.size > 400)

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

/-- Loop blocks reachable from header `h` along the pointer-even and in-bounds arms of array
tag/length guards inside `loopNodes`. Any `.call` strictly outside this set lies on an
out-of-bounds or scalar fallback arm and vanishes once loop versioning folds the guard. -/
def inBoundsLoopNodes (F : Func) (loopNodes : Src.NatSet) (loopList : List Label) (h : Label) :
    Src.NatSet :=
  let rawLens : Src.NatSet := loopList.foldl (init := .leaf) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.body.foldl (init := acc) fun s st =>
        match st with
        | .assign r (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => s.insert r
        | _ => s
  let tagLens0 : Src.NatSet := loopList.foldl (init := rawLens) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.body.foldl (init := acc) fun s st =>
        match st with
        | .assign t (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
            if l1 == l2 && rawLens.contains l1 then s.insert t else s
        | _ => s
  let lenRegs : Src.NatSet := loopList.foldl (init := tagLens0) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.term.edges.foldl (init := acc) fun s e =>
        if !loopNodes.contains e.target then s
        else match F.blocks[e.target]? with
        | none => s
        | some tb => (tb.params.zip e.args).foldl (init := s) fun s' (p, a) =>
            match a with
            | .v r => if tagLens0.contains r then s'.insert p else s'
            | _ => s'
  let rec bfs : Nat → List Label → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, b :: work, seen =>
        if seen.contains b || !loopNodes.contains b then bfs fuel work seen
        else
          let nexts : List Label := match F.blocks[b]? with
            | none => []
            | some blk =>
                match blk.term with
                | .br .tnz .w64 (.v _) (.imm 1) _ evenE => [evenE.target]
                | .br .tz .w64 (.v _) (.imm 1) evenE _ => [evenE.target]
                | .br .ult .w64 _ (.v lr) inB _ =>
                    if lenRegs.contains lr then [inB.target] else blk.term.edges.map (·.target)
                | .br .uge .w64 _ (.v lr) _ inB =>
                    if lenRegs.contains lr then [inB.target] else blk.term.edges.map (·.target)
                | .br .ugt .w64 (.v lr) _ inB _ =>
                    if lenRegs.contains lr then [inB.target] else blk.term.edges.map (·.target)
                | .br .ule .w64 (.v lr) _ _ inB =>
                    if lenRegs.contains lr then [inB.target] else blk.term.edges.map (·.target)
                | _ => blk.term.edges.map (·.target)
          let filt := nexts.filter fun t => t != h && loopNodes.contains t
          bfs fuel (filt ++ work) (seen.insert b)
  bfs (loopList.length * 4 + 4) [h] .leaf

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
  if loopList.length > maxRegionTotal then throw none
  let some hdr := F.blocks[h]? | throw none
  if hdr.cold then throw none
  let blocksOf : List Block := loopList.filterMap fun b => F.blocks[b]?
  if blocksOf.length != loopList.length then throw none
  let inBSet := inBoundsLoopNodes F loopNodes loopList h
  let inBList := loopList.filter inBSet.contains
  if hotCount inBList > maxLoopBlocks then throw none
  let inBBlocks : List Block := inBList.filterMap fun b => F.blocks[b]?
  if inBBlocks.any (fun blk => blk.body.any fun | .call .. => true | _ => false) then throw none
  let defMap := defBlockMap F
  let above (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => db != h && Lir.Func.dominates doms db h
    | none => false
  let accessed (x : VReg) : Bool := inBBlocks.any fun blk => blk.body.any (accessesBase x)
  let arrs := ((inBBlocks.filterMap fun blk => tagTest? blk.term).eraseDups.filter fun a =>
    above a && accessed a).take maxGuards
  if arrs.isEmpty then throw none
  -- Profitability: only a loop that writes into one of the arrays it would guard (a kernel over an
  -- array window, which runs the window's length). A read-only loop such as a search usually stops
  -- after a few iterations, where the entry guards cost what the copy saves and the copy only adds
  -- text, compile time and certificate.
  unless arrs.any (fun a => inBBlocks.any fun blk => blk.body.any (storesToBase a)) do throw none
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

/-- Straight-line entry pointer-tag (and constant-offset base-disjointness) unswitching for
call-free loop-free functions with repeated array parameter tag tests (`br tnz/tz arr, 1`) and
at least one store into a guarded array. Inserts `br tz arr, 1` guards (plus `src - dst` modular
interval disjointness guards when one guarded array receives only constant-offset element stores)
at entry, routing into a renamed clone of the reachable region where tag checks, disjoint header
reloads, and redundant traps fold away under `gvnFunc`. -/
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
  let storedGuarded := allGuarded.filter fun a =>
    regionBlocks.any fun blk => blk.body.any (storesToBase a)
  if storedGuarded.isEmpty then failure
  -- Collect constant-offset disjointness pairs `(src, dst, maxEnd)` when a unique guarded array
  -- `dst` is stored into exclusively at constant offsets `disp ≥ 24`.
  let disjPairs : List (VReg × VReg × Nat) :=
    match storedGuarded with
    | [dst] =>
        let allStores := regionBlocks.flatMap fun blk =>
          blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
        let constRange? : Option Nat :=
          allStores.foldl (init := some 0) fun acc (w, m) =>
            match acc, m.base, m.index with
            | some mx, some (.v b), none =>
                if b == dst && m.disp ≥ 24 then
                  let endOff := m.disp.toNat + w.bytes
                  if endOff < 2 ^ 31 then some (max mx endOff) else none
                else none
            | _, _, _ => none
        match constRange? with
        | some maxEnd =>
            if maxEnd ≥ 24 then
              let hasHdrLoad (src : VReg) : Bool :=
                regionBlocks.any fun blk => blk.body.any fun
                  | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) => a == src
                  | _ => false
              let maxPairs := (7 - arrs.length) / 2
              (allGuarded.filter fun s => s != dst && hasHdrLoad s).take maxPairs |>.map fun s => (s, dst, maxEnd)
            else []
        | none => []
    | _ => []
  let k := arrs.length
  let totalG := k + 2 * disjPairs.length
  let cut : Label := 1
  -- Insert `gBlocks` followed by `totalG` cold relay blocks `oBlocks` (`jump eEntry'`) so no guard
  -- creates a critical edge into `shift eEntry.target`.
  let delta : Nat := if isJump then 2 * totalG - 1 else 2 * totalG
  let gLabel (i : Nat) : Label := if isJump then i else 1 + i
  let hopOrig (i : Nat) : Label := (if isJump then totalG else 1 + totalG) + i
  let shift (l : Label) : Label := if l ≥ cut then l + delta else l
  let fastBase : Label := n + delta
  let fastLab : Src.NatMap Label :=
    region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
  let lab (l : Label) : Label := fastLab.getD l l
  let defs := (regionBlocks.flatMap Block.defs).eraseDups
  let (ren, frAfterRen) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let eEntry' : Edge := shiftEdgeTargets cut delta eEntry
  let nextOf (i : Nat) : Edge :=
    if i + 1 < totalG then { target := gLabel (i + 1) } else { eEntry' with target := lab (shift eEntry.target) }
  let tagGuards : List (Array Stmt × Term) :=
    arrs.zipIdx.map fun (a, i) =>
      (#[], .br .tz .w64 (.v a) (.imm 1) (nextOf i) { target := hopOrig i })
  let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
  let disjGuards : List (Array Stmt × Term) :=
    disjPairs.zipIdx.flatMap fun ((src, dst, maxEnd), j) =>
      let idxA := k + 2 * j
      let idxB := k + 2 * j + 1
      let dReg := frAfterRen + j
      [(#[.assign dReg (.bin .sub .w64 (.v src) (.v dst))],
        .br .uge .w64 (.v dReg) (.imm (UInt64.ofNat maxEnd)) (nextOf idxA) { target := hopOrig idxA }),
       (#[],
        .br .ule .w64 (.v dReg) (.imm hi24) (nextOf idxB) { target := hopOrig idxB })]
  let allGuards := tagGuards ++ disjGuards
  let b0' : Block :=
    if isJump then
      match allGuards with
      | (gb, gt) :: _ => { b0 with body := gb, term := gt }
      | [] => b0
    else match b0.term with
      | .br .tnz .w64 (.v a0) (.imm 1) t _ =>
          { b0 with term := .br .tnz .w64 (.v a0) (.imm 1) (shiftEdgeTargets cut delta t) { target := gLabel 0 } }
      | .br .tz .w64 (.v a0) (.imm 1) _ f =>
          { b0 with term := .br .tz .w64 (.v a0) (.imm 1) { target := gLabel 0 } (shiftEdgeTargets cut delta f) }
      | _ => b0
  let gBlocks : List Block :=
    (if isJump then allGuards.drop 1 else allGuards).map fun (gb, gt) =>
      { params := [], body := gb, term := gt, cold := false }
  let oBlocks : List Block :=
    (List.range totalG).map fun _ =>
      { params := [], body := #[], term := .jump eEntry', cold := true }
  let after : List Block := (List.range (n - 1)).filterMap fun d =>
    F.blocks[1 + d]?.map fun blk => { blk with term := shiftTermTargets cut delta blk.term }
  let fast : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
    { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
      term := rTerm ren lab (shiftTermTargets cut delta blk.term), cold := blk.cold }
  some { F with blocks := ([b0'] ++ gBlocks ++ oBlocks ++ after ++ fast).toArray }

/-- Peel iteration 0 of an already tag-unswitched fast loop `h` (with dedicated preheader `ph`),
guarding `lim >>> 1 < 2^58` and modular base-disjointness `src - dst ∈ [24 + (lim >>> 1)*scale, 2^64 - 24]`
in `ph`, non-speculatively loading `[arr + 8]` in the peeled iteration (`h_peel`, placed after
`h_fast` so backedges charge the clock), and guarding `lim >>> 1 ≤ len` / `lim ≤ 2*len + 1` on
the store-performing backedge into `h_fast` so all header reloads and bounds checks fold away
inside `h_fast` under `gvnFunc`. -/
def peelAndBceOneLoop (F : Func) (h : Label) : Option Func := do
  let n := F.blocks.size
  if h == 0 || h ≥ n then failure
  let doms := F.dominators
  let preds := F.preds
  let backSrcs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
  if backSrcs.isEmpty then failure
  let loopNodes := naturalLoopNodes n preds h backSrcs
  let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
  if loopList.length > maxRegionBlocks then failure
  let some hdr := F.blocks[h]? | failure
  if hdr.cold || hdr.params.isEmpty then failure
  let loopBlocks := loopList.filterMap fun b => F.blocks[b]?
  if loopBlocks.length != loopList.length then failure
  -- Only target loops whose in-bounds hot path is call-free and already tag-unswitched
  let inBSet := inBoundsLoopNodes F loopNodes loopList h
  let inBBlocks : List Block := loopList.filterMap fun b =>
    if inBSet.contains b then F.blocks[b]? else none
  if inBBlocks.any (fun blk => blk.body.any fun | .call .. => true | _ => false) then failure
  if inBBlocks.any (fun blk => (tagTest? blk.term).isSome) then failure
  -- Require dedicated empty 0-param preheader `ph < h` ending in `jump h`
  let outside := ((preds[h]?.getD []).filter fun p => !loopNodes.contains p).eraseDups
  let (ph, eToH) ← match outside with
    | [ph] =>
        match F.blocks[ph]? with
        | some phBlk =>
            if ph < h && phBlk.params.isEmpty && phBlk.body.isEmpty then
              match phBlk.term with
              | .jump e => if e.target == h then some (ph, e) else none
              | _ => none
            else none
        | none => none
    | _ => none
  let region := (List.range n).filter fun b => Lir.Func.dominates doms h b
  if region.isEmpty || region.length > maxRegionBlocks then failure
  if n + 2 * region.length + 16 > maxFuncBlocks then failure
  let defMap := defBlockMap F
  let domStrictH (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => db != h && Lir.Func.dominates doms db h
    | none => false
  let domStrictHArg : Arg → Bool
    | .imm _ => true
    | .v x => domStrictH x
  -- Find strict upper bound `iv < lim` on a loop-header parameter `iv`
  let (_, ivReg, limArg, isStrict) ← findLoopUpper F preds loopNodes domStrictHArg h 3
  if !isStrict then failure
  let some ivIdx := hdr.params.idxOf? ivReg | failure
  let some ivInit := eToH.args[ivIdx]? | failure
  -- Confirm `iv` is odd (odd init + every backedge steps `iv` by `+2`)
  let initOdd : Bool := match ivInit with
    | .imm k => (k &&& 1) == 1
    | .v initV =>
        let andSources : List VReg := (List.range n).flatMap fun b =>
          if Lir.Func.dominates doms b h then
            match F.blocks[b]? with
            | some blk => blk.body.toList.filterMap fun
                | .assign r (.bin .and .w64 (.v a) (.v b')) =>
                    if a == initV || b' == initV then some r else none
                | _ => none
            | none => []
          else []
        (List.range n).any fun b =>
          if b != h && Lir.Func.dominates doms b h then
            match F.blocks[b]? with
            | some blk =>
                match blk.term with
                | .br .tnz .w64 (.v t) (.imm 1) tE _ =>
                    (t == initV || andSources.contains t) && Lir.Func.dominates doms tE.target h
                | _ => false
            | none => false
          else false
  if !initOdd then failure
  let isStep2 (b : Label) (arg : Arg) : Bool :=
    match arg, F.blocks[b]? with
    | .v nxt, some blk =>
        blk.body.any fun
          | .assign r (.bin .add .w64 (.v x) (.imm 2))
          | .assign r (.bin .add .w64 (.imm 2) (.v x)) => r == nxt && x == ivReg
          | _ => false
    | _, _ => false
  let backStepOk := backSrcs.all fun b =>
    match F.blocks[b]? with
    | some blk =>
        match blk.term with
        | .jump e =>
            e.target == h &&
            match e.args[ivIdx]? with
            | some a => isStep2 b a
            | none => false
        | _ => false
    | none => false
  if !backStepOk then failure
  -- Collect `ivShr1s` (`r = iv >>> 1`)
  let ivShr1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
    blk.body.foldl (init := acc) fun s st =>
      match st with
      | .assign r (.bin .shr .w64 (.v x) (.imm 1)) => if x == ivReg then s.insert r else s
      | _ => s
  if ivShr1s == .leaf then failure
  -- Collect all stores on the in-bounds hot path; require a single `dst` array and single scale
  -- with `disp = 24`, index in `ivShr1s`, and `w.bytes ≤ scale.word.toNat`.
  let allStores := inBBlocks.flatMap fun blk =>
    blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
  if allStores.isEmpty then failure
  let (dst, scale) ← allStores.foldl (init := (none : Option (VReg × X86.Scale))) fun acc (w, m) =>
    match m.base, m.index with
    | some (.v d), some (idx, sc) =>
        if domStrictH d && m.disp == 24 && ivShr1s.contains idx && w.bytes ≤ sc.word.toNat then
          match acc with
          | none => some (d, sc)
          | some (d0, sc0) => if d == d0 && sc == sc0 then some (d0, sc0) else none
        else none
    | _, _ => none
  -- Identify store-performing hot backedge blocks
  let hotBacks := backSrcs.filter fun b =>
    inBSet.contains b &&
    match F.blocks[b]? with
    | some blk => blk.body.any fun | .store .. => true | _ => false
    | none => false
  if hotBacks.isEmpty then failure
  -- Collect invariant header loads `lenReg = load.64 [arr + 8]` dominating all `hotBacks`,
  -- and any tagged lengths `tagReg = addr [lenReg + lenReg*1 + 1]` dominating all `hotBacks`.
  let domAllHot (b : Label) : Bool := hotBacks.all fun hb => Lir.Func.dominates doms b hb
  let hdrLoads : List (VReg × VReg) :=
    (loopList.flatMap fun b =>
      if !domAllHot b then []
      else match F.blocks[b]? with
        | none => []
        | some blk => blk.body.toList.filterMap fun
            | .assign lenR (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                if domStrictH arr then some (arr, lenR) else none
            | _ => none).foldl (init := []) fun acc (arr, lenR) =>
      if acc.any (fun (a, _) => a == arr) then acc else acc ++ [(arr, lenR)]
  if hdrLoads.isEmpty || hdrLoads.length > 3 then failure
  let tagOfLen : Src.NatMap VReg := loopList.foldl (init := .leaf) fun acc b =>
    if !domAllHot b then acc
    else match F.blocks[b]? with
      | none => acc
      | some blk => blk.body.foldl (init := acc) fun m st =>
          match st with
          | .assign tR (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
              if l1 == l2 then m.insert l1 tR else m
          | _ => m
  -- Collect bounds guards needed on hot backedges:
  -- `(isRaw, targetReg)` where `isRaw = true` means `ule limShr, lenR`, `false` means `ule limArg, tagR`.
  let rawNeeded : List VReg :=
    hdrLoads.filterMap fun (_, lenR) =>
      let hasRaw := loopBlocks.any fun blk =>
        match blk.term with
        | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
            ivShr1s.contains idx && lr == lenR
        | _ => false
      if hasRaw then some lenR else none
  let tagAliases (tagR : VReg) : Src.NatSet :=
    loopBlocks.foldl (init := Src.NatSet.ofList [tagR]) fun s blk =>
      blk.term.edges.foldl (init := s) fun s1 e =>
        match F.blocks[e.target]? with
        | none => s1
        | some tb =>
            (tb.params.zip e.args).foldl (init := s1) fun s2 (p, arg) =>
              match arg with
              | .v v => if s2.contains v then Src.NatSet.insert s2 p else s2
              | _ => s2
  let tagNeeded : List VReg :=
    hdrLoads.filterMap fun (_, lenR) =>
      match tagOfLen.get? lenR with
      | none => none
      | some tagR =>
          let tSet := tagAliases tagR
          let hasTag := loopBlocks.any fun blk =>
            match blk.term with
            | .br .ult .w64 (.v iv) (.v tr) _ _ | .br .uge .w64 (.v iv) (.v tr) _ _ =>
                iv == ivReg && tSet.contains tr
            | _ => false
          if hasTag then some tagR else none
  let postGuardsSpec : List (Bool × VReg) :=
    (rawNeeded.map (true, ·)) ++ (tagNeeded.map (false, ·))
  if postGuardsSpec.isEmpty || postGuardsSpec.length > 4 then failure
  let readArrs : List VReg :=
    (hdrLoads.map Prod.fst).filter (· != dst)
  if readArrs.length > 2 then failure
  -- Layout:
  --   `ph .. ph + mPre - 1`: preheader guards (`limShr < 2^58` + `src - dst ∈ [endOff, hi24]`)
  --   `cut + delta .. n - 1 + delta`: shifted original blocks (so `shift h` is fallback `h_even`)
  --   `fastBase .. fastBase + rLen - 1`: `h_fast` clone of `region`
  --   `peelBase .. peelBase + rLen - 1`: `h_peel` clone of `region`
  --   `peelBase + rLen ..`: extra post-peel bounds-guard blocks for each hot backedge
  let mPre := 1 + 2 * readArrs.length
  let cut : Label := ph + 1
  -- `ph .. ph + mPre - 1`: preheader guards; `ph + mPre .. ph + 2*mPre - 1`: cold fallback relays
  -- (`jump eToH'`, avoiding critical edges into `shift h`).
  let delta : Nat := 2 * mPre - 1
  let shift (l : Label) : Label := if l ≥ cut then l + delta else l
  let rLen := region.length
  let fastBase : Label := n + delta
  let peelBase : Label := fastBase + rLen
  let fastLab : Src.NatMap Label :=
    region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
  let peelLab : Src.NatMap Label :=
    region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (peelBase + i)
  let labFast (l : Label) : Label := fastLab.getD l l
  let labPeel (l : Label) : Label := peelLab.getD l l
  let regionBlocks := region.filterMap fun b => F.blocks[b]?
  let defs := (regionBlocks.flatMap Block.defs).eraseDups
  let fr0 := nextFreshVReg F
  let limShrReg := fr0
  let endOffReg := fr0 + 1
  let diffBase := fr0 + 2
  let fr1 := diffBase + readArrs.length
  let (renFast, fr2) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr1))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let (renPeel, _) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr2))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let eToH' : Edge := shiftEdgeTargets cut delta eToH
  let hFast := labFast (shift h)
  let hPeel := labPeel (shift h)
  let eToPeel : Edge := { eToH' with target := hPeel }
  let gLbl (i : Nat) : Label := ph + i
  let preHopLbl (i : Nat) : Label := ph + mPre + i
  let nextPre (i : Nat) : Edge :=
    if i + 1 < mPre then { target := gLbl (i + 1) } else eToPeel
  let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
  let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
  let phBody : Array Stmt :=
    if readArrs.isEmpty then
      #[.assign limShrReg (.bin .shr .w64 limArg (.imm 1))]
    else
      #[.assign limShrReg (.bin .shr .w64 limArg (.imm 1)),
        .assign endOffReg (.addr { base := none, index := some (limShrReg, scale), disp := 24 })]
  let phBlk' : Block :=
    { params := [], body := phBody
      term := .br .ult .w64 (.v limShrReg) (.imm lim58) (nextPre 0) { target := preHopLbl 0 }
      cold := false }
  let preGuards : List Block :=
    readArrs.zipIdx.flatMap fun (src, j) =>
      let idxA := 1 + 2 * j
      let idxB := 2 + 2 * j
      let dReg := diffBase + j
      [{ params := [], body := #[.assign dReg (.bin .sub .w64 (.v src) (.v dst))],
         term := .br .uge .w64 (.v dReg) (.v endOffReg) (nextPre idxA) { target := preHopLbl idxA }, cold := false },
       { params := [], body := #[],
         term := .br .ule .w64 (.v dReg) (.imm hi24) (nextPre idxB) { target := preHopLbl idxB }, cold := false }]
  let preHops : List Block :=
    (List.range mPre).map fun _ =>
      { params := [], body := #[], term := .jump eToH', cold := true }
  let shifted (blk : Block) : Block := { blk with term := shiftTermTargets cut delta blk.term }
  let before : List Block := (List.range cut).filterMap fun b =>
    if b == ph then some phBlk' else F.blocks[b]?.map shifted
  let after : List Block := (List.range (n - cut)).filterMap fun d => F.blocks[cut + d]?.map shifted
  -- In `fastBlks` (entered only from `peel` after preheader disjointness guards and post-peel
  -- bounds guards), reuse the peel's already-loaded `[arr + 8]` lengths so GVN can immediately fold
  -- in-bounds OOB/trap branches even before dead OOB-panic backedges are pruned.
  let hdrLoadOf : Src.NatMap VReg :=
    hdrLoads.foldl (init := .leaf) fun m (arr, lenR) => m.insert arr (rv renPeel lenR)
  let rStmtFast (s : Stmt) : Stmt :=
    match s with
    | .assign r (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
        match hdrLoadOf.get? arr with
        | some peelLen => .assign (rv renFast r) (.arg (.v peelLen))
        | none => rStmt renFast s
    | _ => rStmt renFast s
  let fastBlks : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
    { params := blk.params.map (rv renFast), body := blk.body.map rStmtFast
      term := rTerm renFast labFast (shiftTermTargets cut delta blk.term), cold := blk.cold }
  let mPost := postGuardsSpec.length
  let extraPostStart := peelBase + rLen
  -- Build `h_peel` blocks + extra post-peel guard blocks and 1-pred relays (`fastHop` & `postHops`)
  -- so no post-peel guard introduces a critical edge into `hFast` or `shift h`.
  let (peelBlksRev, extraPost) := region.foldl (init := (([] : List Block), ([] : List Block)))
    fun (acc, ex) b =>
      match F.blocks[b]? with
      | none => (acc, ex)
      | some blk =>
          let isHotBack := hotBacks.contains b
          let isColdBack := !isHotBack && backSrcs.contains b
          let baseParams := blk.params.map (rv renPeel)
          let baseBody := blk.body.map (rStmt renPeel)
          if isHotBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := shift h, args := eBack.args.map (rArg renPeel) }
                let eBackFast : Edge := { target := hFast, args := eBackRen.args }
                let extraStart := extraPostStart + ex.length
                -- Layout of appended blocks for this hot backedge:
                --   `extraStart .. extraStart + (mPost - 1) - 1`: tail guards `bg 1 .. bg (mPost - 1)`
                --   `fastHopLbl := extraStart + (mPost - 1)`: `jump eBackFast`
                --   `postHopLbl i := fastHopLbl + 1 + i`: cold `jump eBackRen` for `bg i`
                let fastHopLbl : Label := extraStart + (mPost - 1)
                let postHopLbl (idx : Nat) : Label := fastHopLbl + 1 + idx
                let mkPostTerm (idx : Nat) (nextE : Edge) : Term :=
                  match postGuardsSpec[idx]? with
                  | some (true, lenR) =>
                      .br .ule .w64 (.v limShrReg) (.v (rv renPeel lenR)) nextE { target := postHopLbl idx }
                  | some (false, tagR) =>
                      .br .ule .w64 limArg (.v (rv renPeel tagR)) nextE { target := postHopLbl idx }
                  | none => .jump { target := fastHopLbl }
                let firstNext : Edge := if mPost == 1 then { target := fastHopLbl } else { target := extraStart }
                let pBlk : Block := { params := baseParams, body := baseBody, term := mkPostTerm 0 firstNext, cold := blk.cold }
                let tailGuards : List Block := (List.range (mPost - 1)).map fun j =>
                  let idx := j + 1
                  let nxt := if idx + 1 < mPost then { target := extraStart + j + 1 } else { target := fastHopLbl }
                  { params := [], body := #[], term := mkPostTerm idx nxt, cold := false }
                let fastHopBlk : Block :=
                  { params := [], body := #[], term := .jump eBackFast, cold := false }
                let postHops : List Block := (List.range mPost).map fun _ =>
                  { params := [], body := #[], term := .jump eBackRen, cold := true }
                (pBlk :: acc, ex ++ tailGuards ++ [fastHopBlk] ++ postHops)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
                (pBlk :: acc, ex)
          else if isColdBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := shift h, args := eBack.args.map (rArg renPeel) }
                let pBlk : Block := { params := baseParams, body := baseBody, term := .jump eBackRen, cold := blk.cold }
                (pBlk :: acc, ex)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
                (pBlk :: acc, ex)
          else
            let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
            (pBlk :: acc, ex)
  some { F with blocks := (before ++ preGuards ++ preHops ++ after ++ fastBlks ++ peelBlksRev.reverse ++ extraPost).toArray }

/-- Count `[arr + 8]` header loads and `.trap` blocks inside the natural loop rooted at `h`. -/
def loopHeaderTrapCost (F : Func) (h : Label) : Nat :=
  let doms := F.dominators
  let preds := F.preds
  let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
  if backs.isEmpty then 0
  else
    let lnodes := naturalLoopNodes F.blocks.size preds h backs
    (lnodes.toList.map Prod.fst).foldl (init := 0) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          let hdrs := blk.body.toList.countP fun
            | .assign _ (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => true
            | _ => false
          let trap := match blk.term with | .trap => 1 | _ => 0
          acc + hdrs + trap

/-- Count non-cold loops in `F` whose `(hdrLoads + traps)` cost is strictly below `bound`. -/
def countFastLoopsBelow (F : Func) (bound : Nat) : Nat :=
  (loopHeaders F).countP fun h =>
    !((F.blocks[h]?.map Block.cold).getD true) && loopHeaderTrapCost F h < bound

/-- Apply `peelAndBceOneLoop` to qualifying tag-unswitched fast loops of `G` (up to 2 loops),
keeping each peel only when it strictly creates a non-cold loop with fewer `hdrLoads + traps`. -/
def peelAndBceFastLoops (G : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match (loopHeaders cur).findSome? (fun h =>
          let before := loopHeaderTrapCost cur h
          if before == 0 then none
          else match peelAndBceOneLoop cur h with
          | none => none
          | some cand =>
              let cur' := gvnFunc cand
              if countFastLoopsBelow cur' before > countFastLoopsBelow cur before then some cur'
              else none) with
        | some cur' => go fuel cur'
        | none => cur
  go 2 G

/-- Unswitch every qualifying loop of `F` (innermost first), or entry-unswitch a qualifying
call-free straight-line function, fold the decided tests with `gvnFunc`, optionally peel and
bounds-version already-unswitched fast loops, and keep the result only if the proved validator
accepts it against `F`. -/
def unswitchFunc (F : Func) : Func :=
  if trivialStub F || F.blocks.size > maxFuncBlocks then F
  else
    let n := F.blocks.size
    let hs := loopHeaders F
    let G :=
      if hs.isEmpty then (unswitchEntry F).getD F
      else unswitchLoops (2 * n + maxGrowth) id hs F
    if G == F then F
    else
      let G1 := gvnFunc G
      let ok1 := G1.blocks.size ≤ maxFuncBlocks && checkFuncWithPlan F G1 (inferFuncPlan F G1)
      if !ok1 then F
      else if hs.isEmpty then
        -- Follow straight-line entry unswitching with up to 2 rounds of hot constant-index
        -- length-guard specialization + GVN (folding constant-index bounds checks and enabling
        -- straight-line store-to-load forwarding and DSE across unswitched regions).
        let rec specializeEntry : Nat → Func → Func
          | 0, cur => cur
          | fuel + 1, cur =>
              let cand := hoistDiamondBceFunc cur
              if cand == cur || cand.blocks.size > maxFuncBlocks then cur
              else
                let cand' := gvnFunc cand
                if cand' != cur && cand'.blocks.size ≤ maxFuncBlocks &&
                   checkFuncWithPlan F cand' (inferFuncPlan F cand') then
                  specializeEntry fuel cand'
                else cur
        specializeEntry 2 G1
      else
        let G2 := peelAndBceFastLoops G1
        if G2 != G1 && G2.blocks.size ≤ maxFuncBlocks &&
           checkFuncWithPlan F G2 (inferFuncPlan F G2) then G2
        else G1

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
