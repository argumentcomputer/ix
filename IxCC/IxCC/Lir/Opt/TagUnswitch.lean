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
def maxFuncBlocks : Nat := 6000

/-- `Lir.Opt.isTrivialStub` (same reason; `Driver.lean` checks the two agree). -/
def trivialStub (F : Func) : Bool :=
  F.blocks.size == 0 || (F.blocks.size == 1 && F.blocks[0]!.body.isEmpty) ||
  (F.params.isEmpty && F.blocks.size > 1600 &&
    !(List.range F.blocks.size).any fun b =>
      match F.blocks[b]? with
      | some blk => blk.term.edges.any fun e => decide (e.target ≤ b)
      | none => false)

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
    -- Collect constant-offset disjointness pairs `(src, dst, maxEnd)` when a unique guarded array
    -- `dst` has ≥ 2 constant-offset stores (`disp ≥ 24`) in `region` and another guarded `src` has
    -- ≥ 2 header loads `[src + 8]` (so `src - dst ∈ [maxEnd, 2^64 - 24]` keeps `[src + 8]` alive
    -- across straight-line constant-offset round/block writes inside the versioned region).
    let regionBlocks := region.filterMap fun b => F.blocks[b]?
    let storedArrs := arrs.filter fun a => regionBlocks.any fun blk => blk.body.any (storesToBase a)
    let disjPairs : List (VReg × VReg × Nat) :=
      match storedArrs with
      | [dst] =>
          let constStores := regionBlocks.flatMap fun blk =>
            blk.body.toList.filterMap fun
              | .store w m _ =>
                  match m.base, m.index with
                  | some (.v b), none =>
                      if b == dst && m.disp ≥ 24 && m.disp.toNat + w.bytes < 2 ^ 31 then
                        some (m.disp.toNat + w.bytes)
                      else none
                  | _, _ => none
              | _ => none
          if constStores.length < 2 then []
          else
            let maxEnd := constStores.foldl max 0
            let hdrCount (src : VReg) : Nat :=
              regionBlocks.foldl (init := 0) fun acc blk =>
                acc + blk.body.toList.countP fun
                  | .assign _ (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) => a == src
                  | _ => false
            let maxPairs := (6 - arrs.length) / 2
            (arrs.filter fun s => s != dst && hdrCount s ≥ 2).take maxPairs |>.map fun s => (s, dst, maxEnd)
      | _ => []
    -- Layout (labels after the change): the guard chain and the hops back into the original
    -- loop are inserted right after `ph`, so every entry into the original loop stays a forward
    -- edge (`inferFuncPlan` follows only forward relays into a loop header); everything from
    -- `ph + 1` on moves up by `delta`. The hop into the copy and the copy are appended.
    let k := arrs.length
    let totalG := k + 2 * disjPairs.length
    let cut := ph + 1
    let delta := 2 * totalG - 1
    let shift (l : Label) : Label := if l ≥ cut then l + delta else l
    let gLabel (i : Nat) : Label := if i == 0 then ph else cut + i - 1
    let hopOrig (i : Nat) : Label := cut + (totalG - 1) + i
    let hopFast : Label := n + delta
    let fastBase : Label := n + delta + 1
    let fastLab : Src.NatMap Label :=
      region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
    let lab (l : Label) : Label := fastLab.getD l l
    let defs := (region.flatMap fun b => match F.blocks[b]? with
      | some blk => blk.defs
      | none => []).eraseDups
    let (ren, frAfterRen) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
      fun (m, fr) v => (m.insert v fr, fr + 1)
    let eToH' : Edge := shiftEdgeTargets cut delta eToH
    let nextOf (i : Nat) : Edge :=
      if i + 1 < totalG then { target := gLabel (i + 1) } else { target := hopFast }
    let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
    let tagGuards : List (Array Stmt × Term) :=
      arrs.zipIdx.map fun (a, i) =>
        (#[], .br .tz .w64 (.v a) (.imm 1) (nextOf i) { target := hopOrig i })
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
    let shifted (blk : Block) : Block := { blk with term := shiftTermTargets cut delta blk.term }
    let before : List Block := (List.range cut).filterMap fun b =>
      if b == ph then
        match allGuards with
        | (gb, gt) :: _ => some { phBlk with body := phBlk.body ++ gb, term := gt }
        | [] => some phBlk
      else F.blocks[b]?.map shifted
    let gBlocks : List Block := (allGuards.drop 1).map fun (gb, gt) =>
      { params := [], body := gb, term := gt, cold := phBlk.cold }
    let oBlocks : List Block := (List.range totalG).map fun _ =>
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
  -- Find strict upper bound `iv < lim`: either strictly dominating `h`, or header-loaded
  -- `srcLen = load.64 [limArr + 8]; lim = addr [srcLen + srcLen*1 + 1]; ...; br ult iv, lim`
  -- along up to 4 unconditional forward jump hops from `h` (before `mergeJump` collapses relays).
  let rec findHdrLim : Nat → Label → Src.NatMap VReg → Src.NatMap (VReg × VReg) →
      Option (VReg × Arg × Option (VReg × VReg × VReg))
    | 0, _, _, _ => none
    | fuel + 1, cur, lenMap, tagInfo =>
        match F.blocks[cur]? with
        | none => none
        | some blk =>
            let lenMap' : Src.NatMap VReg := blk.body.foldl (init := lenMap) fun m st =>
              match st with
              | .assign lr (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
                  if domStrictH a then m.insert lr a else m
              | _ => m
            let tagInfo' : Src.NatMap (VReg × VReg) := blk.body.foldl (init := tagInfo) fun m st =>
              match st with
              | .assign t (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
                  if l1 == l2 then
                    match lenMap'.get? l1 with
                    | some a => m.insert t (a, l1)
                    | none => m
                  else m
              | _ => m
            match blk.term with
            | .br .ult .w64 (.v iv) (.v limR) tE fE =>
                if hdr.params.contains iv && loopNodes.contains tE.target && !loopNodes.contains fE.target then
                  match tagInfo'.get? limR with
                  | some (a, lr) => some (iv, .v limR, some (a, lr, limR))
                  | none => none
                else none
            | .jump e =>
                if loopNodes.contains e.target && e.target != h then
                  let tagInfo'' := match F.blocks[e.target]? with
                    | none => tagInfo'
                    | some tb => (tb.params.zip e.args).foldl (init := tagInfo') fun m (p, arg) =>
                        match arg with
                        | .v r => match tagInfo'.get? r with | some info => m.insert p info | none => m
                        | _ => m
                  findHdrLim fuel e.target lenMap' tagInfo''
                else none
            | _ => none
  let hdrLimMatch? : Option (VReg × Arg × Option (VReg × VReg × VReg)) :=
    match findLoopUpper F preds loopNodes domStrictHArg h 3 with
    | some (_, iv, lim, true) => some (iv, lim, none)
    | _ => findHdrLim 4 h .leaf .leaf
  let (ivReg, limArg, hdrLim?) ← hdrLimMatch?
  let some ivIdx := hdr.params.idxOf? ivReg | failure
  let some ivInit := eToH.args[ivIdx]? | failure
  -- Confirm `iv` is odd (odd init + every backedge steps `iv` by `+2`, also tracing `x + 2`
  -- or 1-hop phi of odd `+ 2` values produced by an earlier peeled iteration)
  let isDirectlyOdd (v : VReg) : Bool :=
    let andSources : List VReg := (List.range n).flatMap fun b =>
      if Lir.Func.dominates doms b h then
        match F.blocks[b]? with
        | some blk => blk.body.toList.filterMap fun
            | .assign r (.bin .and .w64 (.v a) (.v b')) =>
                if a == v || b' == v then some r else none
            | _ => none
        | none => []
      else []
    (List.range n).any fun b =>
      if b != h && Lir.Func.dominates doms b h then
        match F.blocks[b]? with
        | some blk =>
            match blk.term with
            | .br .tnz .w64 (.v t) (.imm 1) tE _ =>
                (t == v || andSources.contains t) && Lir.Func.dominates doms tE.target h
            | _ => false
        | none => false
      else false
  let stepEvenOrigin (v : VReg) : Option VReg :=
    match defMap.get? v with
    | none => none
    | some db =>
        match F.blocks[db]? with
        | none => none
        | some blk => blk.body.toList.findSome? fun
            | .assign r (.bin .add .w64 (.v x) (.imm k))
            | .assign r (.bin .add .w64 (.imm k) (.v x)) =>
                if r == v && (k &&& 1) == 0 then some x else none
            | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
                if r == v && d % 2 == 0 then some x else none
            | _ => none
  let isOddReg (v : VReg) : Bool :=
    isDirectlyOdd v ||
    (match stepEvenOrigin v with | some x => isDirectlyOdd x | none => false)
  let initOdd : Bool := match ivInit with
    | .imm k => (k &&& 1) == 1
    | .v initV =>
        isOddReg initV ||
        match defMap.get? initV with
        | none => false
        | some db =>
            match F.blocks[db]? with
            | none => false
            | some dblk =>
                match dblk.params.idxOf? initV with
                | none => false
                | some pidx =>
                    let inPreds := preds[db]?.getD []
                    !inPreds.isEmpty && inPreds.all fun p =>
                      match F.blocks[p]? with
                      | none => false
                      | some pblk =>
                          pblk.term.edges.all fun e =>
                            if e.target != db then true
                            else match e.args[pidx]? with
                            | some (.imm k) => (k &&& 1) == 1
                            | some (.v v) => isOddReg v
                            | none => false
  if !initOdd then failure
  let isEvenReg (s : VReg) : Bool :=
    let defEven : Bool := match defMap.get? s with
      | none => false
      | some db => match F.blocks[db]? with
          | none => false
          | some blk => blk.body.any fun
              | .assign r (.bin .shl .w64 _ (.imm k)) => r == s && (k &&& 63).toNat ≥ 1
              | .assign r (.bin .add .w64 (.v a) (.v b)) => r == s && a == b
              | .assign r (.bin .and .w64 _ (.imm m))
              | .assign r (.bin .and .w64 (.imm m) _) => r == s && (m &&& 1) == 0
              | .assign r (.bin .mul .w64 _ (.imm k))
              | .assign r (.bin .mul .w64 (.imm k) _) => r == s && (k &&& 1) == 0
              | _ => false
    defEven ||
    (List.range n).any fun b =>
      if b != h && Lir.Func.dominates doms b h then
        match F.blocks[b]? with
        | some blk => match blk.term with
            | .br .tz .w64 (.v t) (.imm 1) tE _ => t == s && Lir.Func.dominates doms tE.target h
            | .br .tnz .w64 (.v t) (.imm 1) _ fE => t == s && Lir.Func.dominates doms fE.target h
            | _ => false
        | none => false
      else false
  let isEvenStep (_b : Label) (arg : Arg) : Bool :=
    match arg with
    | .v nxt =>
        match defMap.get? nxt with
        | some db =>
            loopNodes.contains db &&
            match F.blocks[db]? with
            | some blk =>
                blk.body.any (fun
                  | .assign r (.bin .add .w64 (.v x) (.imm k))
                  | .assign r (.bin .add .w64 (.imm k) (.v x)) =>
                      r == nxt && x == ivReg && (k &&& 1) == 0
                  | .assign r (.bin .sub .w64 (.v x) (.imm k)) =>
                      r == nxt && x == ivReg && (k &&& 1) == 0
                  | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
                      r == nxt && x == ivReg && d % 2 == 0
                  | .assign r (.bin .add .w64 (.v x) (.v s)) =>
                      r == nxt &&
                      ((x == ivReg && domStrictH s && isEvenReg s) ||
                       (s == ivReg && domStrictH x && isEvenReg x))
                  | .assign r (.bin .sub .w64 (.v x) (.v s)) =>
                      r == nxt && x == ivReg && domStrictH s && isEvenReg s
                  | _ => false) ||
                (match blk.term with
                 | .brOvf .addC r (.v x) (.imm k) _ _
                 | .brOvf .addC r (.imm k) (.v x) _ _
                 | .brOvf .subB r (.v x) (.imm k) _ _ =>
                     r == nxt && x == ivReg && (k &&& 1) == 0
                 | .brOvf .addC r (.v x) (.v s) _ _ =>
                     r == nxt &&
                     ((x == ivReg && domStrictH s && isEvenReg s) ||
                      (s == ivReg && domStrictH x && isEvenReg x))
                 | .brOvf .subB r (.v x) (.v s) _ _ =>
                     r == nxt && x == ivReg && domStrictH s && isEvenReg s
                 | _ => false)
            | none => false
        | none => false
    | _ => false
  let backStepOk := backSrcs.all fun b =>
    match F.blocks[b]? with
    | some blk =>
        match blk.term with
        | .jump e =>
            e.target == h &&
            match e.args[ivIdx]? with
            | some a => isEvenStep b a
            | none => false
        | _ => false
    | none => false
  if !backStepOk then failure
  -- Collect direct raw indices (`r = iv >>> 1`) and offset-indexed tagged/raw indices
  -- (`idxTag = off + (iv - 1)`, `r = idxTag >>> 1`) for offset-indexed array loops (`dst[off + i]`).
  let ivShr1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
    blk.body.foldl (init := acc) fun s st =>
      match st with
      | .assign r (.bin .shr .w64 (.v x) (.imm 1)) => if x == ivReg then s.insert r else s
      | _ => s
  let ivSub1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
    blk.body.foldl (init := acc) fun s st =>
      match st with
      | .assign r (.bin .sub .w64 (.v x) (.imm 1)) => if x == ivReg then s.insert r else s
      | .assign r (.bin .add .w64 (.v x) (.imm k))
      | .assign r (.bin .add .w64 (.imm k) (.v x)) =>
          if x == ivReg && k == UInt64.ofNat (2 ^ 64 - 1) then s.insert r else s
      | .assign r (.addr { base := some (.v x), index := none, disp := -1 }) =>
          if x == ivReg then s.insert r else s
      | _ => s
  let offTagPairs : List (VReg × VReg) := loopBlocks.flatMap fun blk =>
    let fromBody := blk.body.toList.filterMap fun
      | .assign r (.bin .add .w64 (.v a) (.v b)) =>
          if ivSub1s.contains b && domStrictH a then some (r, a)
          else if ivSub1s.contains a && domStrictH b then some (r, b)
          else none
      | .assign r (.addr { base := some (.v a), index := some (b, .one), disp := -1 }) =>
          if b == ivReg && domStrictH a then some (r, a)
          else if a == ivReg && domStrictH b then some (r, b)
          else none
      | _ => none
    let fromTerm := match blk.term with
      | .brOvf .addC r (.v a) (.v b) _ _ =>
          if ivSub1s.contains b && domStrictH a then [(r, a)]
          else if ivSub1s.contains a && domStrictH b then [(r, b)]
          else []
      | _ => []
    fromBody ++ fromTerm
  let offRawPairs : List (VReg × VReg) := loopBlocks.flatMap fun blk =>
    blk.body.toList.filterMap fun
      | .assign r (.bin .shr .w64 (.v t) (.imm 1)) =>
          (offTagPairs.find? (·.1 == t)).map fun (_, off) => (r, off)
      | _ => none
  -- Collect all stores on the in-bounds hot path; require a single `(dst, scale)` with `disp = 24`
  -- indexed either directly (`ivShr1s`, `off? = none`) or offset-indexed (`offRawPairs`, `off? = some off`).
  let allStores := inBBlocks.flatMap fun blk =>
    blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
  if allStores.isEmpty then failure
  let directStore? : Option (VReg × X86.Scale × Option VReg) :=
    if ivShr1s == .leaf then none
    else
      (allStores.foldl (init := (none : Option (VReg × X86.Scale))) fun acc (w, m) =>
        match m.base, m.index with
        | some (.v d), some (idx, sc) =>
            if domStrictH d && m.disp == 24 && ivShr1s.contains idx && w.bytes ≤ sc.word.toNat then
              match acc with
              | none => some (d, sc)
              | some (d0, sc0) => if d == d0 && sc == sc0 then some (d0, sc0) else none
            else none
        | _, _ => none).map fun (d, sc) => (d, sc, none)
  let offsetStore? : Option (VReg × X86.Scale × Option VReg) :=
    if offRawPairs.isEmpty then none
    else
      (allStores.foldl (init := (none : Option (VReg × X86.Scale × VReg))) fun acc (w, m) =>
        match m.base, m.index with
        | some (.v d), some (idx, sc) =>
            match offRawPairs.find? (·.1 == idx) with
            | some (_, off) =>
                if domStrictH d && m.disp == 24 && w.bytes ≤ sc.word.toNat then
                  match acc with
                  | none => some (d, sc, off)
                  | some (d0, sc0, off0) =>
                      if d == d0 && sc == sc0 && off == off0 then some (d0, sc0, off0) else none
                else none
            | none => none
        | _, _ => none).map fun (d, sc, off) => (d, sc, some off)
  let (dst, scale, off?) ← directStore?.orElse (fun _ => offsetStore?)
  -- Identify store-performing hot backedge blocks
  let hotBacks := backSrcs.filter fun b =>
    inBSet.contains b &&
    match F.blocks[b]? with
    | some blk => blk.body.any fun | .store .. => true | _ => false
    | none => false
  if hotBacks.isEmpty then failure
  -- Optional outer invariant bound `br ult iv, outerLim` (and optional `br ult (iv + 2), outerLim`
  -- for 3-point stencil loops) when `hdrLim?.isNone && off?.isNone`.
  let ivPlus2s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
    blk.body.foldl (init := acc) fun s st =>
      match st with
      | .assign r (.bin .add .w64 (.v x) (.imm 2))
      | .assign r (.bin .add .w64 (.imm 2) (.v x)) => if x == ivReg then s.insert r else s
      | _ => s
  let ivPlus2Shr1s : Src.NatSet := loopBlocks.foldl (init := .leaf) fun acc blk =>
    blk.body.foldl (init := acc) fun s st =>
      match st with
      | .assign r (.bin .shr .w64 (.v x) (.imm 1)) => if ivPlus2s.contains x then s.insert r else s
      | _ => s
  let outerLim? : Option VReg :=
    if hdrLim?.isSome || off?.isSome then none
    else inBBlocks.findSome? fun blk =>
      match blk.term with
      | .br .ult .w64 (.v iv) (.v ol) _ _ =>
          if iv == ivReg && domStrictH ol && .v ol != limArg then some ol else none
      | _ => none
  let outerPlus2 : Bool := match outerLim? with
    | none => false
    | some ol => loopBlocks.any fun blk =>
        match blk.term with
        | .br .ult .w64 (.v r) (.v ol') _ _ => ol' == ol && ivPlus2s.contains r
        | _ => false
  let foldOuterTerm (t : Term) : Term :=
    match outerLim?, t with
    | some ol, .br .ult .w64 (.v idx) (.v ol') tE _ =>
        if ol' == ol && (idx == ivReg || (outerPlus2 && ivPlus2s.contains idx)) then .jump tE
        else t
    | _, _ => t
  let domsEff := match outerLim? with
    | none => doms
    | some _ => ({ F with blocks := F.blocks.map (fun blk => { blk with term := foldOuterTerm blk.term }) } : Func).dominators
  -- Collect invariant header loads `lenReg = load.64 [arr + 8]` dominating all `hotBacks`
  -- (keeping the deepest/latest load per array so earlier OOB panic calls cannot clobber `memEq`),
  -- and any tagged lengths `tagReg = addr [lenReg + lenReg*1 + 1]`.
  let domAllHot (b : Label) : Bool := hotBacks.all fun hb => Lir.Func.dominates domsEff b hb
  let hdrLoads : List (VReg × VReg) :=
    (F.rpo.toList.filter fun b => loopNodes.contains b && domAllHot b).foldl (init := []) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          blk.body.foldl (init := acc) fun a st =>
            match st with
            | .call .. => []
            | .assign lenR (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                if domStrictH arr && !(a.any fun (a0, _) => a0 == arr) then a ++ [(arr, lenR)] else a
            | _ => a
  if hdrLoads.isEmpty || hdrLoads.length > 3 then failure
  let tagOfLenAll : Src.NatMap VReg := loopList.foldl (init := .leaf) fun acc b =>
    match F.blocks[b]? with
    | none => acc
    | some blk => blk.body.foldl (init := acc) fun m st =>
        match st with
        | .assign tR (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
            if l1 == l2 then m.insert l1 tR else m
        | _ => m
  let tagOfLen : Src.NatMap VReg := loopList.foldl (init := .leaf) fun acc b =>
    if !domAllHot b then acc
    else match F.blocks[b]? with
      | none => acc
      | some blk => blk.body.foldl (init := acc) fun m st =>
          match st with
          | .assign tR (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
              if l1 == l2 then m.insert l1 tR else m
          | _ => m
  let allHdrRegsOf (arr : VReg) : List VReg :=
    loopBlocks.flatMap fun blk =>
      blk.body.toList.filterMap fun
        | .assign r (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
            if a == arr then some r else none
        | _ => none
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
  let offTagSet : Src.NatSet := match off? with
    | none => .leaf
    | some off => Src.NatSet.ofList ((offTagPairs.filter (·.2 == off)).map Prod.fst)
  let offRawSet : Src.NatSet := match off? with
    | none => .leaf
    | some off => Src.NatSet.ofList ((offRawPairs.filter (·.2 == off)).map Prod.fst)
  -- Collect bounds guards needed on hot backedges:
  -- `(kind, targetReg)` where:
  --   `0` = raw direct (`limShr ≤ lenR`), `1` = tag direct (`lim ≤ tagR`),
  --   `2` = raw offset (`endLim ≤ lenR`), `3` = tag offset (`offLim ≤ tagR`),
  --   `4` = synthesized tag direct (`lim ≤ 2*lenR + 1`),
  --   `5` = raw plus-1 (`limShr + 1 ≤ lenR`, for `i + 1` stencil reads).
  let limArr? := hdrLim?.map Prod.fst
  let rawNeeded : List (Nat × VReg) :=
    hdrLoads.flatMap fun (arr, lenR) =>
      if limArr? == some arr then []
      else
        let arrLenRegs := allHdrRegsOf arr
        let hasPlus1 := outerPlus2 && loopBlocks.any fun blk =>
          match blk.term with
          | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
              ivPlus2Shr1s.contains idx && arrLenRegs.contains lr
          | _ => false
        let hasDirect := !hasPlus1 && loopBlocks.any fun blk =>
          match blk.term with
          | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
              ivShr1s.contains idx && arrLenRegs.contains lr
          | _ => false
        let hasOff := off?.isSome && loopBlocks.any fun blk =>
          match blk.term with
          | .br .uge .w64 (.v idx) (.v lr) _ _ | .br .ult .w64 (.v idx) (.v lr) _ _ =>
              offRawSet.contains idx && arrLenRegs.contains lr
          | _ => false
        (if hasPlus1 then [(5, lenR)] else []) ++
        (if hasDirect then [(0, lenR)] else []) ++
        (if hasOff then [(2, lenR)] else [])
  let tagNeeded : List (Nat × VReg) :=
    hdrLoads.flatMap fun (arr, lenR) =>
      if limArr? == some arr then []
      else
        let arrLenRegs := allHdrRegsOf arr
        let allTagRegs : List VReg := arrLenRegs.filterMap fun lr => tagOfLenAll.get? lr
        let allTagSet : Src.NatSet := allTagRegs.foldl (init := .leaf) fun s tr =>
          (tagAliases tr).toList.foldl (init := s) fun s1 (v, _) => Src.NatSet.insert s1 v
        let hasDirect := loopBlocks.any fun blk =>
          match blk.term with
          | .br .ult .w64 (.v iv) (.v tr) _ _ | .br .uge .w64 (.v iv) (.v tr) _ _ =>
              iv == ivReg && allTagSet.contains tr
          | _ => false
        let hasOff := off?.isSome && loopBlocks.any fun blk =>
          match blk.term with
          | .br .ult .w64 (.v iv) (.v tr) _ _ | .br .uge .w64 (.v iv) (.v tr) _ _ =>
              offTagSet.contains iv && allTagSet.contains tr
          | _ => false
        match tagOfLen.get? lenR with
        | some tagR =>
            (if hasDirect then [(1, tagR)] else []) ++ (if hasOff then [(3, tagR)] else [])
        | none =>
            if hasDirect && hdrLim?.isNone && off?.isNone then [(4, lenR)] else []
  let postBoundsSpec : List (Nat × VReg) := rawNeeded ++ tagNeeded
  if postBoundsSpec.isEmpty || postBoundsSpec.length > 4 then failure
  let readArrs : List VReg :=
    (hdrLoads.map Prod.fst).filter (· != dst)
  if readArrs.length > 2 then failure
  let allPostMode : Bool := hdrLim?.isSome || off?.isSome
  if allPostMode && hotBacks.length > 4 then failure
  -- Layout:
  --   When `!allPostMode`:
  --     `ph .. ph + mPre - 1`: preheader guards (`limShr < 2^58`, optional `lim ≤ outerLim`, `src - dst`)
  --     `ph + mPre .. ph + 2*mPre - 1`: cold fallback relays into `shift h`
  --   When `allPostMode`:
  --     `ph` jumps directly to `hPeel` (`mPre = 0`, `delta = 0`), and ALL guards sit on the
  --     post-peel hot backedge so zero header loads are ever speculative.
  let mPre := if allPostMode then 0 else 1 + (if outerLim?.isSome then 1 else 0) + 2 * readArrs.length
  let cut : Label := if allPostMode then n else ph + 1
  let delta : Nat := if allPostMode then 0 else 2 * mPre - 1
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
  let limP1Reg := fr0 + 2
  let limP2Reg := fr0 + 3
  let diffBase := fr0 + 4
  let fr1 := diffBase + readArrs.length
  let (renFast, fr2) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr1))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let (renPeel, fr3) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr2))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let eToH' : Edge := shiftEdgeTargets cut delta eToH
  let hFast := labFast (shift h)
  let hPeel := labPeel (shift h)
  let eToPeel : Edge := { eToH' with target := hPeel }
  let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
  let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
  let shifted (blk : Block) : Block := { blk with term := shiftTermTargets cut delta blk.term }
  let (before, preGuards, preHops, after) : List Block × List Block × List Block × List Block :=
    if allPostMode then
      let bs := (List.range n).filterMap fun b =>
        if b == ph then some { params := [], body := #[], term := .jump eToPeel, cold := false }
        else F.blocks[b]?
      (bs, [], [], [])
    else
      let gLbl (i : Nat) : Label := ph + i
      let preHopLbl (i : Nat) : Label := ph + mPre + i
      let nextPre (i : Nat) : Edge :=
        if i + 1 < mPre then { target := gLbl (i + 1) } else eToPeel
      let phBody : Array Stmt :=
        #[.assign limShrReg (.bin .shr .w64 limArg (.imm 1))] ++
        (if outerPlus2 then
           #[.assign limP1Reg (.bin .add .w64 (.v limShrReg) (.imm 1)),
             .assign limP2Reg (.bin .add .w64 limArg (.imm 2))]
         else #[]) ++
        (if readArrs.isEmpty then #[]
         else #[.assign endOffReg (.addr { base := none, index := some (limShrReg, scale), disp := 24 })])
      let phBlk' : Block :=
        { params := [], body := phBody
          term := .br .ult .w64 (if outerPlus2 then limArg else .v limShrReg) (.imm lim58)
            (nextPre 0) { target := preHopLbl 0 }
          cold := false }
      let outerGuard : List Block := match outerLim? with
        | none => []
        | some ol =>
            [{ params := [], body := #[],
               term := .br .ule .w64 (if outerPlus2 then .v limP2Reg else limArg) (.v ol)
                 (nextPre 1) { target := preHopLbl 1 }, cold := false }]
      let readBase := 1 + outerGuard.length
      let readGuards : List Block :=
        readArrs.zipIdx.flatMap fun (src, j) =>
          let idxA := readBase + 2 * j
          let idxB := readBase + 2 * j + 1
          let dReg := diffBase + j
          [{ params := [], body := #[.assign dReg (.bin .sub .w64 (.v src) (.v dst))],
             term := .br .uge .w64 (.v dReg) (.v endOffReg) (nextPre idxA) { target := preHopLbl idxA }, cold := false },
           { params := [], body := #[],
             term := .br .ule .w64 (.v dReg) (.imm hi24) (nextPre idxB) { target := preHopLbl idxB }, cold := false }]
      let pHops : List Block :=
        (List.range mPre).map fun _ =>
          { params := [], body := #[], term := .jump eToH', cold := true }
      let bef : List Block := (List.range cut).filterMap fun b =>
        if b == ph then some phBlk' else F.blocks[b]?.map shifted
      let aft : List Block := (List.range (n - cut)).filterMap fun d => F.blocks[cut + d]?.map shifted
      (bef, outerGuard ++ readGuards, pHops, aft)
  -- In `fastBlks` (entered only from `peel` after disjointness and bounds guards), reuse the
  -- peel's already-loaded `[arr + 8]` lengths so GVN immediately folds in-bounds OOB/trap branches.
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
  let extraPostStart := peelBase + rLen
  -- Build `h_peel` blocks + extra post-peel guard blocks and 1-pred relays (`fastHop` & `postHops`)
  -- so no post-peel guard introduces a critical edge into `hFast` or `shift h`.
  let (peelBlksRev, extraPost, _) := region.foldl
    (init := (([] : List Block), ([] : List Block), fr3))
    fun (acc, ex, frCur) b =>
      match F.blocks[b]? with
      | none => (acc, ex, frCur)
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
                -- Build per-backedge post-peel guard sequence `(guardBody, cond, lhs, rhs)`
                let (postList, frNext) : List (Array Stmt × Lir.Cond × Arg × Arg) × VReg :=
                  if !allPostMode then
                    let (gsRev, frN) := postBoundsSpec.foldl (init := ([], frCur)) fun (gs, fr) (kind, r) =>
                      let rp := rv renPeel r
                      if kind == 0 then ((#[], .ule, .v limShrReg, .v rp) :: gs, fr)
                      else if kind == 4 then
                        let tReg := fr
                        ((#[.assign tReg (.addr { base := some (.v rp), index := some (rp, .one), disp := 1 })],
                          .ule, limArg, .v tReg) :: gs, fr + 1)
                      else if kind == 5 then ((#[], .ule, .v limP1Reg, .v rp) :: gs, fr)
                      else ((#[], .ule, limArg, .v rp) :: gs, fr)
                    (gsRev.reverse, frN)
                  else
                    let limP : Arg := match hdrLim? with
                      | some (_, _, limR) => .v (rv renPeel limR)
                      | none => limArg
                    match off? with
                    | none =>
                        -- Header-loaded limit with direct indexing (`mul1` shape)
                        let limShrP : VReg := match hdrLim? with
                          | some (_, srcLenR, _) => rv renPeel srcLenR
                          | none => limShrReg
                        let endOffP := frCur
                        let dBaseP := frCur + 1
                        let frN := dBaseP + readArrs.length
                        let lim57 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 57)
                        let g0Body : Array Stmt :=
                          if readArrs.isEmpty then #[]
                          else #[.assign endOffP (.addr { base := none, index := some (limShrP, scale), disp := 24 })]
                        let g0 : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          [(g0Body, .ult, .v limShrP, .imm lim57)]
                        let gDisj : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          readArrs.zipIdx.flatMap fun (src, j) =>
                            let dR := dBaseP + j
                            [(#[.assign dR (.bin .sub .w64 (.v src) (.v dst))], .uge, .v dR, .v endOffP),
                             (#[], .ule, .v dR, .imm hi24)]
                        let gBnd : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          postBoundsSpec.map fun (kind, r) =>
                            if kind == 0 then (#[], .ule, .v limShrP, .v (rv renPeel r))
                            else (#[], .ule, limP, .v (rv renPeel r))
                        (g0 ++ gDisj ++ gBnd, frN)
                    | some off =>
                        -- Offset-indexed store (`dst[off + i]`)
                        let limSub1P := frCur
                        let offLimP := frCur + 1
                        let endLimP := frCur + 2
                        let limShrP := frCur + 3
                        let endOffP := frCur + 4
                        let dBaseP := frCur + 5
                        let frN := dBaseP + readArrs.length
                        let (limShrArg, needShrStmt) : Arg × Bool := match hdrLim? with
                          | some (_, srcLenR, _) => (.v (rv renPeel srcLenR), false)
                          | none => (.v limShrP, postBoundsSpec.any (·.1 == 0))
                        let prep : Array Stmt :=
                          #[.assign limSub1P (.bin .sub .w64 limP (.imm 1)),
                            .assign offLimP (.bin .add .w64 (.v off) (.v limSub1P)),
                            .assign endLimP (.bin .shr .w64 (.v offLimP) (.imm 1))] ++
                          (if needShrStmt then #[.assign limShrP (.bin .shr .w64 limP (.imm 1))] else #[]) ++
                          (if readArrs.isEmpty then #[]
                           else #[.assign endOffP (.addr { base := none, index := some (endLimP, scale), disp := 24 })])
                        let gPre : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          [(prep, .tnz, .v off, .imm 1),
                           (#[], .ult, .v off, .imm lim58),
                           (#[], .ult, limP, .imm lim58),
                           (#[], .ult, .v endLimP, .imm lim58)]
                        let gDisj : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          readArrs.zipIdx.flatMap fun (src, j) =>
                            let dR := dBaseP + j
                            [(#[.assign dR (.bin .sub .w64 (.v src) (.v dst))], .uge, .v dR, .v endOffP),
                             (#[], .ule, .v dR, .imm hi24)]
                        let gBnd : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          postBoundsSpec.map fun (kind, r) =>
                            match kind with
                            | 0 => (#[], .ule, limShrArg, .v (rv renPeel r))
                            | 1 => (#[], .ule, limP, .v (rv renPeel r))
                            | 2 => (#[], .ule, .v endLimP, .v (rv renPeel r))
                            | _ => (#[], .ule, .v offLimP, .v (rv renPeel r))
                        (gPre ++ gDisj ++ gBnd, frN)
                let mPost := postList.length
                let extraStart := extraPostStart + ex.length
                let fastHopLbl : Label := extraStart + (mPost - 1)
                let postHopLbl (idx : Nat) : Label := fastHopLbl + 1 + idx
                let mkPostTerm (idx : Nat) (nextE : Edge) : Term :=
                  match postList[idx]? with
                  | some (_, c, lhs, rhs) => .br c .w64 lhs rhs nextE { target := postHopLbl idx }
                  | none => .jump { target := fastHopLbl }
                let firstBody : Array Stmt := match postList[0]? with | some (bs, _, _, _) => bs | none => #[]
                let firstNext : Edge := if mPost == 1 then { target := fastHopLbl } else { target := extraStart }
                let pBlk : Block :=
                  { params := baseParams, body := baseBody ++ firstBody, term := mkPostTerm 0 firstNext, cold := blk.cold }
                let tailGuards : List Block := (List.range (mPost - 1)).map fun j =>
                  let idx := j + 1
                  let gBody : Array Stmt := match postList[idx]? with | some (bs, _, _, _) => bs | none => #[]
                  let nxt := if idx + 1 < mPost then { target := extraStart + j + 1 } else { target := fastHopLbl }
                  { params := [], body := gBody, term := mkPostTerm idx nxt, cold := false }
                let fastHopBlk : Block :=
                  { params := [], body := #[], term := .jump eBackFast, cold := false }
                let postHops : List Block := (List.range mPost).map fun _ =>
                  { params := [], body := #[], term := .jump eBackRen, cold := true }
                (pBlk :: acc, ex ++ tailGuards ++ [fastHopBlk] ++ postHops, frNext)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else if isColdBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := shift h, args := eBack.args.map (rArg renPeel) }
                let pBlk : Block := { params := baseParams, body := baseBody, term := .jump eBackRen, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta blk.term), cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else
            let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel (shiftTermTargets cut delta (foldOuterTerm blk.term)), cold := blk.cold }
            (pBlk :: acc, ex, frCur)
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

/-- Peel iteration 0 of a tag-free loop `h` whose bounds checks are governed by either:
1. a loop-invariant bitwise mask (`idx = x &&& mask`, guarding `mask < len` or `(mask >>> 1) < len`
   for `and_ult_trans`), or
2. a raw / variable-step / decrementing / affine-fuel upper bound (`idx < lim`, `idx + step ≤ lim`,
   or `idx = a - b` with `b ≤ a ≤ lim`, guarding `lim ≤ len` for `ultTrans`/`ultAddBound`/`ultSubBound`).
All guards are placed on the post-peel backedge so zero `[arr + 8]` header loads are speculative. -/
def peelAndBceSpecialLoop (F : Func) (h : Label) : Option Func := do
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
  let hotBacks := backSrcs.filter fun b => inBSet.contains b
  if hotBacks.isEmpty || hotBacks.length > 4 then failure
  let domAllHot (b : Label) : Bool := hotBacks.all fun hb => Lir.Func.dominates doms b hb
  -- Collect invariant header loads `lenR = load.64 [arr + 8]` dominating all `hotBacks`
  let hdrLoads : List (VReg × VReg) :=
    (F.rpo.toList.filter fun b => loopNodes.contains b && domAllHot b).foldl (init := []) fun acc b =>
      match F.blocks[b]? with
      | none => acc
      | some blk =>
          blk.body.foldl (init := acc) fun a st =>
            match st with
            | .call .. => []
            | .assign lenR (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) =>
                if domStrictH arr && !(a.any fun (a0, _) => a0 == arr) then a ++ [(arr, lenR)] else a
            | _ => a
  if hdrLoads.isEmpty || hdrLoads.length > 3 then failure
  let allHdrRegsOf (arr : VReg) : List VReg :=
    loopBlocks.flatMap fun blk =>
      blk.body.toList.filterMap fun
        | .assign r (.load .w64 .zero { base := some (.v a), index := none, disp := 8 }) =>
            if a == arr then some r else none
        | _ => none
  -- Pattern A: masked index `idx = x &&& mask` (or tagged `(x &&& mask) >>> 1`) where `mask` is
  -- loop-invariant, checked against `[arr + 8]` via `ult`/`uge`.
  let maskedDefs : List (VReg × Arg × Bool) := loopBlocks.flatMap fun blk =>
    let rawAnds : List (VReg × Arg) := blk.body.toList.filterMap fun
      | .assign r (.bin .and .w64 a b) =>
          if domStrictHArg b then some (r, b)
          else if domStrictHArg a then some (r, a)
          else none
      | _ => none
    let shrAnds : List (VReg × Arg × Bool) := blk.body.toList.filterMap fun
      | .assign r (.bin .shr .w64 (.v x) (.imm 1)) =>
          (rawAnds.find? (·.1 == x)).map fun (_, m) => (r, m, true)
      | _ => none
    (rawAnds.map fun (r, m) => (r, m, false)) ++ shrAnds
  let maskGuards : List (VReg × Arg × Bool) :=
    hdrLoads.flatMap fun (arr, lenR) =>
      let arrLenRegs := allHdrRegsOf arr
      let matched? := loopBlocks.findSome? fun blk =>
        match blk.term with
        | .br .ult .w64 (.v idx) (.v lr) _ _ | .br .uge .w64 (.v idx) (.v lr) _ _ =>
            if arrLenRegs.contains lr then
              (maskedDefs.find? (·.1 == idx)).map fun (_, m, isShr1) => (lenR, m, isShr1)
            else none
        | _ => none
      match matched? with | some g => [g] | none => []
  -- Pattern B: raw / variable-step / decrementing / affine-fuel upper bound `limArg`:
  -- find a loop-exiting branch `ult/ule` on `iv` (or `iv + step`) against a loop-invariant `lim`,
  -- or a decrementing `sub a b` where `a` is loop-invariant or bounded by `lim`.
  let rawLim? : Option (VReg × Arg) :=
    if !maskGuards.isEmpty then none
    else
      match findLoopUpper F preds loopNodes domStrictHArg h 3 with
      | some (_, iv, lim, _) => some (iv, lim)
      | none =>
          -- Also match `add sum = iv + step; br ule sum, lim` (variable-step / affine-fuel)
          -- or `br ugt iv, 0` with `idx = iv - step` and `iv ≤ lim` (from `hdr.params` + init).
          let addMap : List (VReg × VReg) := loopBlocks.flatMap fun blk =>
            blk.body.toList.filterMap fun
              | .assign r (.bin .add .w64 (.v a) (.v b)) =>
                  if hdr.params.contains a && domStrictH b then some (r, a)
                  else if hdr.params.contains b && domStrictH a then some (r, b)
                  else none
              | .assign r (.bin .add .w64 (.v a) (.imm _))
              | .assign r (.bin .add .w64 (.imm _) (.v a)) =>
                  if hdr.params.contains a then some (r, a) else none
              | _ => none
          (loopBlocks.findSome? fun blk =>
            match blk.term with
            | .br .ule .w64 (.v iv) lim tE fE
            | .br .ult .w64 (.v iv) lim tE fE =>
                if hdr.params.contains iv && domStrictHArg lim &&
                   loopNodes.contains tE.target && !loopNodes.contains fE.target then
                  some (iv, lim)
                else none
            | .br .uge .w64 lim (.v iv) tE fE
            | .br .ugt .w64 lim (.v iv) tE fE =>
                if hdr.params.contains iv && domStrictHArg lim &&
                   loopNodes.contains tE.target && !loopNodes.contains fE.target then
                  some (iv, lim)
                else none
            | _ => none).orElse fun _ =>
          loopBlocks.findSome? fun blk =>
            match blk.term with
            | .br .ule .w64 (.v sumR) lim tE fE =>
                if domStrictHArg lim && loopNodes.contains tE.target && !loopNodes.contains fE.target then
                  (addMap.find? (·.1 == sumR)).map fun (_, iv) => (iv, lim)
                else none
            | .br .ugt .w64 (.v sumR) lim fE tE =>
                if domStrictHArg lim && loopNodes.contains tE.target && !loopNodes.contains fE.target then
                  (addMap.find? (·.1 == sumR)).map fun (_, iv) => (iv, lim)
                else none
            | _ => none
  -- Collect derived raw indices bounded by `rawLim?`: `iv` itself, `iv - b`, or `lim - b`.
  let rawGuards : List (VReg × Arg) := match rawLim? with
    | none => []
    | some (iv, lim) =>
        let derivedIdxs : Src.NatSet := loopBlocks.foldl (init := Src.NatSet.ofList [iv]) fun acc blk =>
          blk.body.foldl (init := acc) fun s st =>
            match st with
            | .assign r (.bin .sub .w64 (.v a) _) =>
                if a == iv || (.v a) == lim then s.insert r else s
            | .assign r (.bin .add .w64 (.v a) (.imm k))
            | .assign r (.bin .add .w64 (.imm k) (.v a)) =>
                let neg := 2 ^ 64 - k.toNat
                if (a == iv || (.v a) == lim) && 1 ≤ neg && neg < 2 ^ 31 then s.insert r else s
            | _ => s
        hdrLoads.flatMap fun (arr, lenR) =>
          let arrLenRegs := allHdrRegsOf arr
          let hasCheck := loopBlocks.any fun blk =>
            match blk.term with
            | .br .ult .w64 (.v idx) (.v lr) _ _ | .br .uge .w64 (.v idx) (.v lr) _ _ =>
                derivedIdxs.contains idx && arrLenRegs.contains lr
            | _ => false
          if hasCheck then [(lenR, lim)] else []
  if maskGuards.isEmpty && rawGuards.isEmpty then failure
  -- Check array stores: if the loop stores to an array `dst`, require single `dst` + modular
  -- disjointness guards against any other `hdrLoads` arrays (or store-free read-only loop!).
  let allStores := inBBlocks.flatMap fun blk =>
    blk.body.toList.filterMap fun | .store w m _ => some (w, m) | _ => none
  let dstInfo? : Option (VReg × X86.Scale) :=
    if allStores.isEmpty then none
    else
      allStores.foldl (init := (none : Option (VReg × X86.Scale))) fun acc (w, m) =>
        match m.base, m.index with
        | some (.v d), some (_, sc) =>
            if domStrictH d && m.disp == 24 && w.bytes ≤ sc.word.toNat then
              match acc with
              | none => some (d, sc)
              | some (d0, sc0) => if d == d0 && sc == sc0 then some (d0, sc0) else none
            else none
        | _, _ => none
  if !allStores.isEmpty && dstInfo?.isNone then failure
  let readArrs : List VReg := match dstInfo? with
    | none => []
    | some (dst, _) => (hdrLoads.map Prod.fst).filter (· != dst)
  if readArrs.length > 2 then failure
  -- Determine the bound argument used for disjointness end-offset `24 + bound * scale`
  let disjBound? : Option Arg :=
    if !maskGuards.isEmpty then
      match maskGuards.head? with
      | some (_, m, false) => some m
      | _ => none
    else rawLim?.map Prod.snd
  if !readArrs.isEmpty && disjBound?.isNone then failure
  -- Build peel + fast copy with all guards on post-peel hot backedges (`delta = 0`)
  let rLen := region.length
  let fastBase : Label := n
  let peelBase : Label := fastBase + rLen
  let fastLab : Src.NatMap Label :=
    region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastBase + i)
  let peelLab : Src.NatMap Label :=
    region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (peelBase + i)
  let labFast (l : Label) : Label := fastLab.getD l l
  let labPeel (l : Label) : Label := peelLab.getD l l
  let regionBlocks := region.filterMap fun b => F.blocks[b]?
  let defs := (regionBlocks.flatMap Block.defs).eraseDups
  let fr0 := nextFreshVReg F
  let (renFast, fr1) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr0))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let (renPeel, fr2) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), fr1))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let hFast := labFast h
  let hPeel := labPeel h
  let eToPeel : Edge := { eToH with target := hPeel }
  let hi24 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 64 - 24)
  let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
  let before : List Block := (List.range n).filterMap fun b =>
    if b == ph then some { params := [], body := #[], term := .jump eToPeel, cold := false }
    else F.blocks[b]?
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
      term := rTerm renFast labFast blk.term, cold := blk.cold }
  let extraPostStart := peelBase + rLen
  let (peelBlksRev, extraPost, _) := region.foldl
    (init := (([] : List Block), ([] : List Block), fr2))
    fun (acc, ex, frCur) b =>
      match F.blocks[b]? with
      | none => (acc, ex, frCur)
      | some blk =>
          let isHotBack := hotBacks.contains b
          let isColdBack := !isHotBack && backSrcs.contains b
          let baseParams := blk.params.map (rv renPeel)
          let baseBody := blk.body.map (rStmt renPeel)
          if isHotBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := h, args := eBack.args.map (rArg renPeel) }
                let eBackFast : Edge := { target := hFast, args := eBackRen.args }
                let (gMaskRev, frA) := maskGuards.foldl (init := ([], frCur)) fun (gs, fr) (lenR, mArg, isShr1) =>
                  let lp := rv renPeel lenR
                  if isShr1 then
                    let shrR := fr
                    ((#[.assign shrR (.bin .shr .w64 mArg (.imm 1))], .ult, .v shrR, .v lp) :: gs, fr + 1)
                  else ((#[], .ult, mArg, .v lp) :: gs, fr)
                let gRaw : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                  rawGuards.map fun (lenR, limA) => (#[], .ule, limA, .v (rv renPeel lenR))
                let (gDisj, frNext) : List (Array Stmt × Lir.Cond × Arg × Arg) × VReg :=
                  match dstInfo?, disjBound? with
                  | some (dst, sc), some bnd =>
                      if readArrs.isEmpty then ([], frA)
                      else
                        let bndReg := frA
                        let endOff := frA + 1
                        let dBase := frA + 2
                        let prepEnd : Array Stmt :=
                          match bnd with
                          | .v br =>
                              #[.assign endOff (.addr { base := none, index := some (br, sc), disp := 24 })]
                          | .imm k =>
                              #[.assign bndReg (.arg (.imm k)),
                                .assign endOff (.addr { base := none, index := some (bndReg, sc), disp := 24 })]
                        let gBound : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          [(prepEnd, .ult, bnd, .imm lim58)]
                        let gPairs : List (Array Stmt × Lir.Cond × Arg × Arg) :=
                          readArrs.zipIdx.flatMap fun (src, j) =>
                            let dR := dBase + j
                            [(#[.assign dR (.bin .sub .w64 (.v src) (.v dst))], .uge, .v dR, .v endOff),
                             (#[], .ule, .v dR, .imm hi24)]
                        (gBound ++ gPairs, dBase + readArrs.length)
                  | _, _ => ([], frA)
                let postList := gDisj ++ gMaskRev.reverse ++ gRaw
                let mPost := postList.length
                let extraStart := extraPostStart + ex.length
                let fastHopLbl : Label := extraStart + (mPost - 1)
                let postHopLbl (idx : Nat) : Label := fastHopLbl + 1 + idx
                let mkPostTerm (idx : Nat) (nextE : Edge) : Term :=
                  match postList[idx]? with
                  | some (_, c, lhs, rhs) => .br c .w64 lhs rhs nextE { target := postHopLbl idx }
                  | none => .jump { target := fastHopLbl }
                let firstBody : Array Stmt := match postList[0]? with | some (bs, _, _, _) => bs | none => #[]
                let firstNext : Edge := if mPost == 1 then { target := fastHopLbl } else { target := extraStart }
                let pBlk : Block :=
                  { params := baseParams, body := baseBody ++ firstBody, term := mkPostTerm 0 firstNext, cold := blk.cold }
                let tailGuards : List Block := (List.range (mPost - 1)).map fun j =>
                  let idx := j + 1
                  let gBody : Array Stmt := match postList[idx]? with | some (bs, _, _, _) => bs | none => #[]
                  let nxt := if idx + 1 < mPost then { target := extraStart + j + 1 } else { target := fastHopLbl }
                  { params := [], body := gBody, term := mkPostTerm idx nxt, cold := false }
                let fastHopBlk : Block :=
                  { params := [], body := #[], term := .jump eBackFast, cold := false }
                let postHops : List Block := (List.range mPost).map fun _ =>
                  { params := [], body := #[], term := .jump eBackRen, cold := true }
                (pBlk :: acc, ex ++ tailGuards ++ [fastHopBlk] ++ postHops, frNext)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel blk.term, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else if isColdBack then
            match blk.term with
            | .jump eBack =>
                let eBackRen : Edge := { target := h, args := eBack.args.map (rArg renPeel) }
                let pBlk : Block := { params := baseParams, body := baseBody, term := .jump eBackRen, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
            | _ =>
                let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel blk.term, cold := blk.cold }
                (pBlk :: acc, ex, frCur)
          else
            let pBlk : Block := { params := baseParams, body := baseBody, term := rTerm renPeel labPeel blk.term, cold := blk.cold }
            (pBlk :: acc, ex, frCur)
  some { F with blocks := (before ++ fastBlks ++ peelBlksRev.reverse ++ extraPost).toArray }

/-- Apply `peelAndBceOneLoop` (and `peelAndBceSpecialLoop` fallback for masked/raw/decrementing
loops) to qualifying fast loops of `G` (up to 2 loops), keeping each peel only when it strictly
creates a non-cold loop with fewer `hdrLoads + traps`. -/
def peelAndBceFastLoops (G : Func) : Func :=
  let rec go : Nat → Func → Func
    | 0, cur => cur
    | fuel + 1, cur =>
        match (loopHeaders cur).findSome? (fun h =>
          let before := loopHeaderTrapCost cur h
          if before == 0 then none
          else
            let cand? := (peelAndBceOneLoop cur h).orElse (fun _ => peelAndBceSpecialLoop cur h)
            match cand? with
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
    if G == F then
      if hs.isEmpty then F
      else
        let G2 := peelAndBceFastLoops F
        if G2 != F && G2.blocks.size ≤ maxFuncBlocks &&
           checkFuncWithPlan F G2 (inferFuncPlan F G2) then G2
        else F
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

/-- Strip-mine a 4×-unrolled clean counted loop chain (either 5-block merged
`c0 -> b0 -> b1 -> b2 -> b3 -> c0` after `mergeJumpAt` or 8-block unmerged
`c0 -> body0 -> c1 -> body1 -> c2 -> body2 -> c3 -> body3 -> c0`, step `1` or `2`):
guards `lim ≥ 3*step + 1` and `lim4 := lim - 3*step < 2^58` in `ph`, and versions `c0` into a
single-test main header `br ult iv, lim4 -> b0_fast, shift c0` (using the original loop as the
scalar tail). Under `gvnFunc` all 3 internal bounds checks fold to `true` and `(iv + 2k) >>> 1`
folds into shared-index displaced addressing `[base + idx0*s + 24 + k*s]`, after which `mergeJump`
collapses all 4 bodies into one straight-line basic block. -/
def stripMine4OneLoop (F : Func) (c0 : Label) : Option Func := do
  let n := F.blocks.size
  if c0 == 0 || c0 ≥ n || n + 20 > maxFuncBlocks then failure
  let doms := F.dominators
  let preds := F.preds
  let backSrcs := (preds[c0]?.getD []).filter fun b => Lir.Func.dominates doms c0 b
  if backSrcs.length != 1 then failure
  let loopNodes := naturalLoopNodes n preds c0 backSrcs
  let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
  if loopList.length != 5 && loopList.length != 8 then failure
  let some c0Blk := F.blocks[c0]? | failure
  if c0Blk.cold || c0Blk.params.isEmpty || !c0Blk.body.isEmpty then failure
  -- Dedicated preheader `ph ≠ c0` ending in `jump c0(...)` (supports both `ph < c0` and `ph > c0`,
  -- e.g. `peelAndBceFastLoops`'s post-peel guard `g_post` placed after `h_fast`)
  let outside := ((preds[c0]?.getD []).filter fun p => !loopNodes.contains p).eraseDups
  let (ph, eToC0) ← match outside with
    | [ph] =>
        match F.blocks[ph]? with
        | some phBlk =>
            if ph != c0 then
              match phBlk.term with
              | .jump e => if e.target == c0 then some (ph, e) else none
              | _ => none
            else none
        | none => none
    | _ => none
  let defMap := defBlockMap F
  let domAtPh (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => Lir.Func.dominates doms db ph
    | none => false
  let (iv0, limArg, body0) ← match c0Blk.term with
    | .br .ult .w64 (.v iv) lim tE fE =>
        let limOk : Bool := match lim with
          | .imm k => k.toNat ≥ 4 && k.toNat < 2 ^ 58
          | .v lr => domAtPh lr
        if limOk && tE.args.isEmpty && loopNodes.contains tE.target && !loopNodes.contains fE.target then
          some (iv, lim, tE.target)
        else none
    | _ => none
  let some ivIdx := c0Blk.params.idxOf? iv0 | failure
  let stepFromStmt (ivPrev : VReg) (nxt : VReg) : Stmt → Option Nat
    | .assign r (.bin .add .w64 (.v x) (.imm d))
    | .assign r (.bin .add .w64 (.imm d) (.v x)) =>
        if r == nxt && x == ivPrev && (d == 1 || d == 2) then some d.toNat else none
    | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
        if r == nxt && x == ivPrev && (d == 1 || d == 2) then some d.toNat else none
    | _ => none
  let findStep1 (blk : Block) (a : Arg) : Option Nat :=
    match a with
    | .v nxt => blk.body.toList.findSome? (stepFromStmt iv0 nxt)
    | _ => none
  let isStepIn (blk : Block) (ivPrev : VReg) (step k : Nat) (a : Arg) : Bool :=
    let stepW := UInt64.ofNat step
    let totW := UInt64.ofNat (k * step)
    let stepI := Int.ofNat step
    let totI := Int.ofNat (k * step)
    match a with
    | .v nxt =>
        blk.body.any fun
          | .assign r (.bin .add .w64 (.v x) (.imm d))
          | .assign r (.bin .add .w64 (.imm d) (.v x)) =>
              r == nxt && ((x == ivPrev && d == stepW) || (x == iv0 && d == totW))
          | .assign r (.addr { base := some (.v x), index := none, disp := d }) =>
              r == nxt && ((x == ivPrev && d == stepI) || (x == iv0 && d == totI))
          | _ => false
    | _ => false
  let bodyOk (blk : Block) (bLbl : Label) : Bool :=
    !blk.cold && blk.params.isEmpty && blk.body.size ≤ 20 &&
    !blk.body.any (fun | .call .. => true | _ => false) &&
    (preds[bLbl]?.getD []).length == 1
  let (step, chain) ←
    if loopList.length == 5 then do
      -- Merged 5-block chain: `c0 -> b0 -> b1 -> b2 -> b3 -> c0`
      let b0Blk ← F.blocks[body0]?
      if !bodyOk b0Blk body0 then failure
      let (iv1, b1) ← match b0Blk.term with
        | .br .ult .w64 (.v iv) lim tE fE =>
            if lim == limArg && tE.args.isEmpty && loopNodes.contains tE.target && !loopNodes.contains fE.target then
              some (iv, tE.target)
            else none
        | _ => none
      let step ← findStep1 b0Blk (.v iv1)
      let checkMerged (bLbl : Label) (ivPrev : VReg) (k : Nat) : Option (VReg × Label) := do
        let blk ← F.blocks[bLbl]?
        if !bodyOk blk bLbl then failure
        match blk.term with
        | .br .ult .w64 (.v iv) lim tE fE =>
            if lim == limArg && isStepIn blk ivPrev step k (.v iv) && tE.args.isEmpty &&
               loopNodes.contains tE.target && !loopNodes.contains fE.target then
              some (iv, tE.target)
            else failure
        | _ => failure
      let (iv2, b2) ← checkMerged b1 iv1 2
      let (iv3, b3) ← checkMerged b2 iv2 3
      let b3Blk ← F.blocks[b3]?
      if !bodyOk b3Blk b3 then failure
      match b3Blk.term with
      | .jump e =>
          if e.target != c0 || e.args.length != c0Blk.params.length then failure
          let nxtArg ← e.args[ivIdx]?
          if !isStepIn b3Blk iv3 step 4 nxtArg then failure
      | _ => failure
      pure (step, [c0, body0, b1, b2, b3])
    else do
      -- Unmerged 8-block chain: `c0 -> body0 -> c1 -> body1 -> c2 -> body2 -> c3 -> body3 -> c0`
      let b0Blk ← F.blocks[body0]?
      if !bodyOk b0Blk body0 then failure
      let (c1, step) ← match b0Blk.term with
        | .jump e =>
            if e.args.length != c0Blk.params.length then failure
            let nxtArg ← e.args[ivIdx]?
            let step ← findStep1 b0Blk nxtArg
            pure (e.target, step)
        | _ => failure
      let checkCopy (cLbl : Label) : Option (VReg × Label) := do
        let blk ← F.blocks[cLbl]?
        if blk.cold || !blk.body.isEmpty || blk.params.length != c0Blk.params.length then failure
        if (preds[cLbl]?.getD []).length != 1 then failure
        let iv ← blk.params[ivIdx]?
        match blk.term with
        | .br .ult .w64 (.v iv') lim tE fE =>
            if iv' == iv && lim == limArg && tE.args.isEmpty &&
               loopNodes.contains tE.target && !loopNodes.contains fE.target then
              some (iv, tE.target)
            else failure
        | _ => failure
      let checkBody (bLbl : Label) (ivPrev : VReg) (k : Nat) : Option Label := do
        let blk ← F.blocks[bLbl]?
        if !bodyOk blk bLbl then failure
        match blk.term with
        | .jump e =>
            if e.args.length != c0Blk.params.length then failure
            let nxtArg ← e.args[ivIdx]?
            if !isStepIn blk ivPrev step k nxtArg then failure
            some e.target
        | _ => failure
      let (iv1, body1) ← checkCopy c1
      let c2 ← checkBody body1 iv1 2
      let (iv2, body2) ← checkCopy c2
      let c3 ← checkBody body2 iv2 3
      let (iv3, body3) ← checkCopy c3
      let cEnd ← checkBody body3 iv3 4
      if cEnd != c0 then failure
      pure (step, [c0, body0, c1, body1, c2, body2, c3, body3])
  let subAmt : Nat := 3 * step
  let minLim : Nat := subAmt + 1
  match limArg with
  | .imm k => if k.toNat < minLim then failure
  | _ => pure ()
  if chain.eraseDups.length != loopList.length || !chain.all loopNodes.contains then failure
  -- Layout (exact 1:1 clock-tick preservation & zero critical edges for both `ph < c0` and `ph > c0`):
  --   `h4` is always placed strictly before `shift c0` so `h4 -> shift c0` is a 0-tick forward relay.
  --   When `ph < c0`: `[0..ph], [g1, hopOrig0, hopOrig1, hopFast], [ph+1..c0-1], [h4..], [c0..n-1]`.
  --   When `ph > c0`: `[0..c0-1], [h4..], [c0..n-1] (with ph' rewritten), [g1, hopOrig0, hopOrig1, hopFast]`.
  let fLen : Nat := chain.length
  let lim58 : IxCC.Lir.Word := UInt64.ofNat (2 ^ 58)
  let chainBlocks := chain.filterMap fun b => F.blocks[b]?
  let defs := (chainBlocks.flatMap Block.defs).eraseDups
  let lim4Reg : VReg := nextFreshVReg F
  let (renFast, _) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), lim4Reg + 1))
    fun (m, fr) v => (m.insert v fr, fr + 1)
  let h4Params := c0Blk.params.map (rv renFast)
  if ph < c0 then
    let cut1 : Label := ph + 1
    let gDelta : Nat := 4
    let fastBase : Label := c0 + gDelta
    let hopTailLbl : Label := fastBase + fLen
    let shift (l : Label) : Label :=
      if l ≥ c0 then l + gDelta + fLen + 1 else if l ≥ cut1 then l + gDelta else l
    let shiftEdge (e : Edge) : Edge := { e with target := shift e.target }
    let shiftTerm (t : Term) : Term := t.setEdges (t.edges.map shiftEdge)
    let fastLab : Src.NatMap Label :=
      chain.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
    let labFast (l : Label) : Label := fastLab.getD l l
    let eToC0' : Edge := shiftEdge eToC0
    let g1Lbl : Label := ph + 1
    let hopOrig0Lbl : Label := ph + 2
    let hopOrig1Lbl : Label := ph + 3
    let hopFastLbl : Label := ph + 4
    let before : List Block := (List.range cut1).filterMap fun b =>
      if b == ph then
        F.blocks[b]?.map fun blk =>
          { blk with
              term := .br .uge .w64 limArg (.imm (UInt64.ofNat minLim))
                { target := g1Lbl } { target := hopOrig0Lbl } }
      else F.blocks[b]?.map fun blk => { blk with term := shiftTerm blk.term }
    let g1Blk : Block :=
      { params := [], body := #[.assign lim4Reg (.bin .sub .w64 limArg (.imm (UInt64.ofNat subAmt)))]
        term := .br .ult .w64 (.v lim4Reg) (.imm lim58) { target := hopFastLbl } { target := hopOrig1Lbl }
        cold := false }
    let hopOrig0 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopOrig1 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopFastBlk : Block :=
      { params := [], body := #[], term := .jump { target := fastBase, args := eToC0'.args }, cold := false }
    let mid : List Block := (List.range (c0 - cut1)).filterMap fun d =>
      F.blocks[cut1 + d]?.map fun blk => { blk with term := shiftTerm blk.term }
    let h4Blk : Block :=
      { params := h4Params, body := #[]
        term := .br .ult .w64 (.v (rv renFast iv0)) (.v lim4Reg)
          { target := labFast (shift body0), args := [] }
          { target := hopTailLbl, args := [] }
        cold := false }
    let restFastBlks : List Block := (chain.drop 1).filterMap fun b => F.blocks[b]?.map fun blk =>
      { params := blk.params.map (rv renFast)
        body := blk.body.map (rStmt renFast)
        term := rTerm renFast labFast (shiftTerm blk.term)
        cold := blk.cold }
    let hopTailBlk : Block :=
      { params := [], body := #[], term := .jump { target := shift c0, args := h4Params.map .v }, cold := false }
    let after : List Block := (List.range (n - c0)).filterMap fun d =>
      F.blocks[c0 + d]?.map fun blk => { blk with term := shiftTerm blk.term }
    some { F with
      blocks := (before ++ [g1Blk, hopOrig0, hopOrig1, hopFastBlk] ++ mid ++ [h4Blk] ++ restFastBlks ++ [hopTailBlk] ++ after).toArray }
  else
    let fastBase : Label := c0
    let hopTailLbl : Label := fastBase + fLen
    let shift (l : Label) : Label := if l ≥ c0 then l + fLen + 1 else l
    let shiftEdge (e : Edge) : Edge := { e with target := shift e.target }
    let shiftTerm (t : Term) : Term := t.setEdges (t.edges.map shiftEdge)
    let fastLab : Src.NatMap Label :=
      chain.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert (shift b) (fastBase + i)
    let labFast (l : Label) : Label := fastLab.getD l l
    let eToC0' : Edge := shiftEdge eToC0
    let g1Lbl : Label := n + fLen + 1
    let hopOrig0Lbl : Label := n + fLen + 2
    let hopOrig1Lbl : Label := n + fLen + 3
    let hopFastLbl : Label := n + fLen + 4
    let before : List Block := (List.range c0).filterMap fun b =>
      F.blocks[b]?.map fun blk => { blk with term := shiftTerm blk.term }
    let h4Blk : Block :=
      { params := h4Params, body := #[]
        term := .br .ult .w64 (.v (rv renFast iv0)) (.v lim4Reg)
          { target := labFast (shift body0), args := [] }
          { target := hopTailLbl, args := [] }
        cold := false }
    let restFastBlks : List Block := (chain.drop 1).filterMap fun b => F.blocks[b]?.map fun blk =>
      { params := blk.params.map (rv renFast)
        body := blk.body.map (rStmt renFast)
        term := rTerm renFast labFast (shiftTerm blk.term)
        cold := blk.cold }
    let hopTailBlk : Block :=
      { params := [], body := #[], term := .jump { target := shift c0, args := h4Params.map .v }, cold := false }
    let after : List Block := (List.range (n - c0)).filterMap fun d =>
      let orig := c0 + d
      if orig == ph then
        F.blocks[orig]?.map fun blk =>
          { blk with
              term := .br .uge .w64 limArg (.imm (UInt64.ofNat minLim))
                { target := g1Lbl } { target := hopOrig0Lbl } }
      else F.blocks[orig]?.map fun blk => { blk with term := shiftTerm blk.term }
    let g1Blk : Block :=
      { params := [], body := #[.assign lim4Reg (.bin .sub .w64 limArg (.imm (UInt64.ofNat subAmt)))]
        term := .br .ult .w64 (.v lim4Reg) (.imm lim58) { target := hopFastLbl } { target := hopOrig1Lbl }
        cold := false }
    let hopOrig0 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopOrig1 : Block := { params := [], body := #[], term := .jump eToC0', cold := true }
    let hopFastBlk : Block :=
      { params := [], body := #[], term := .jump { target := fastBase, args := eToC0'.args }, cold := false }
    some { F with
      blocks := (before ++ [h4Blk] ++ restFastBlks ++ [hopTailBlk] ++ after ++ [g1Blk, hopOrig0, hopOrig1, hopFastBlk]).toArray }

/-- Apply `stripMine4OneLoop` + `gvnFunc` to up to 2 qualifying 4×-unrolled loops in `F`,
returning `some (G, pl)` only when `checkFuncWithPlan F G pl` accepts the result. -/
def stripMine4Func (F : Func) : Option (Func × Lir.Opt.FuncPlan) :=
  if trivialStub F || F.blocks.size > maxFuncBlocks then none
  else
    let rec go : Nat → Func → Func
      | 0, cur => cur
      | fuel + 1, cur =>
          match (loopHeaders cur).findSome? (fun h =>
            match stripMine4OneLoop cur h with
            | none => none
            | some cand =>
                let cur' := gvnFunc cand
                if cur' != cur && cur'.blocks.size ≤ maxFuncBlocks then some cur' else none) with
          | some cur' => go fuel cur'
          | none => cur
    let G := go 2 F
    if G == F then none
    else
      let pl := inferFuncPlan F G
      if checkFuncWithPlan F G pl then some (G, pl) else none

end IxCC.Lir.Opt.TagUnswitch
