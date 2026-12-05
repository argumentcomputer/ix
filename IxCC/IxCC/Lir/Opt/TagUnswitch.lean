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

Limits: call-free loops of at most `maxLoopBlocks` blocks whose header region has at most
`maxRegionBlocks` blocks, at most `maxGuards` arrays per loop, and a function grows to at most
`2 · size + maxGrowth` blocks.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.TagUnswitch

open IxCC.Lir (VReg Label Arg Addr Base Rhs LimbOp Stmt Edge Term Block Func Program)
open IxCC.Lir.Opt (naturalLoopNodes defBlockMap nextFreshVReg insertPreheader gvnFunc
  checkFuncWithPlan inferFuncPlan isTrivialStub maxLocalOptBlocks)

def maxLoopBlocks : Nat := 32
def maxRegionBlocks : Nat := 96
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

/-- The loop headers of `F`, innermost (highest label) first. -/
def loopHeaders (F : Func) : List Label :=
  let n := F.blocks.size
  let doms := F.dominators
  let preds := F.preds
  ((List.range n).filter fun h =>
    h > 0 && (preds[h]?.getD []).any fun b => Lir.Func.dominates doms h b).reverse

/-- Unswitch the loop at header `h`, which must have a dedicated preheader. Errors: `some
loopNodes` when the loop qualifies but has no dedicated preheader, `none` when it does not
qualify. Blocks are only appended, except the preheader's terminator. -/
def unswitchCore (F : Func) (h : Label) : Except (Option Src.NatSet) Func := do
  let n := F.blocks.size
  if h == 0 || h ≥ n then throw none
  let doms := F.dominators
  let preds := F.preds
  let backSrcs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
  if backSrcs.isEmpty then throw none
  let loopNodes := naturalLoopNodes n preds h backSrcs
  let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
  if loopList.length > maxLoopBlocks then throw none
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
    if region.length > maxRegionBlocks then throw none
    let k := arrs.length
    let gLabel (i : Nat) : Label := if i == 0 then ph else n + i - 1
    let hopOrig (i : Nat) : Label := n + k - 1 + i
    let hopFast : Label := n + 2 * k - 1
    let fastBase : Label := n + 2 * k
    let fastLab : Src.NatMap Label :=
      region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b (fastBase + i)
    let lab (l : Label) : Label := fastLab.getD l l
    let defs := (region.flatMap fun b => match F.blocks[b]? with
      | some blk => blk.defs
      | none => []).eraseDups
    let (ren, _) := defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), nextFreshVReg F))
      fun (m, fr) v => (m.insert v fr, fr + 1)
    let guard (i : Nat) : Term :=
      .br .tz .w64 (.v (arrs.getD i 0)) (.imm 1)
        { target := if i + 1 < k then gLabel (i + 1) else hopFast }
        { target := hopOrig i }
    let ph' : Block := { phBlk with term := guard 0 }
    let gBlocks : List Block := (List.range (k - 1)).map fun j =>
      { params := [], body := #[], term := guard (j + 1), cold := phBlk.cold }
    let oBlocks : List Block := (List.range k).map fun _ =>
      { params := [], body := #[], term := .jump eToH, cold := true }
    let fBlock : Block :=
      { params := [], body := #[], term := .jump { eToH with target := lab h }, cold := phBlk.cold }
    let fast : List Block := region.filterMap fun b => F.blocks[b]?.map fun blk =>
      { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
        term := rTerm ren lab blk.term, cold := blk.cold }
    return { F with blocks := (F.blocks.set! ph ph') ++ gBlocks.toArray ++ oBlocks.toArray ++
      #[fBlock] ++ fast.toArray }

/-- `unswitchCore`, inserting a dedicated preheader first when the loop qualifies but lacks one. -/
def unswitchAt (F : Func) (h : Label) : Option Func :=
  match unswitchCore F h with
  | .ok G => some G
  | .error none => none
  | .error (some loopNodes) =>
    let (F', _) := insertPreheader F h loopNodes
    match unswitchCore F' (h + 1) with
    | .ok G => some G
    | .error _ => none

/-- Unswitch every qualifying loop of `F` (innermost first), fold the decided tests with
`gvnFunc`, and keep the result only if the proved validator accepts it against `F`. -/
def unswitchFunc (F : Func) : Func :=
  if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then F
  else
    let n := F.blocks.size
    let G := (loopHeaders F).foldl (init := F) fun cur h =>
      if cur.blocks.size > 2 * n + maxGrowth then cur else (unswitchAt cur h).getD cur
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
