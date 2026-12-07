import IxCC.Xv.Semantics
import IxCC.Xv.WellFormed

/-!
# Certified Post-Selection Carry-Chain Fusion (`CarryChain`)

Fuses consecutive 64-bit carry/borrow chains produced by `addCarry64` and
`subBorrow64` into a single `Inst.chain` (up to `X86.maxChain = 16` rows):

```
  .chain (p1 ++ [(setb, [c], [])])
  [hoist...]        -- optional loads / pure ops independent of chain1
  [sink...]         -- optional pure stores independent of z and p2
  .zero z
  .chain ((cmp .w64 .MR, [], [.r z, .r c]) :: p2)
```
rewrites to:
```
  [hoist...]
  .chain (p1 ++ p2)
  [sink...]
```
when `c` and `z` are dead outside this window, `p2` starts with `adc` or `sbb`
(which reads only `CF` and overwrites all flags), `p1 ++ p2` stays within
`X86.maxChain` and the allocator/placer register budget (`≤ 11` slots, no fixed
regs, no memory operands, `chainRowsOk`, `flagsOk`, distinct defs disjoint from
uses).

Because `chainRowsOk` guarantees both chains have zero memory operands, hoisting
`hoist` before `chain1` and sinking `sink` after `chain2` preserves the exact
relative order of every memory operation without alias assumptions. Iterating
this rule within each call-free segment collapses 2..4+ limb carry/borrow
sequences into one `.chain`, eliminating intermediate `setb` + `xor z, z` +
`cmp z, c` stalls.
-/

namespace IxCC.Xv.Select.CarryChain

open IxCC.Lir (VReg)
open IxCC.Xv

/-- The 64-bit register-register `cmp` row used to reload `CF` from a carry flag. -/
abbrev cmpMR64 : X86.Op := { mn := .cmp, w := .w64, form := .MR }

/-- Whether a row starts a carry/borrow continuation that reads only `CF` and
overwrites all flags (`adc` or `sbb`). -/
def isCarryContOp (o : X86.Op) : Bool :=
  o.mn == .adc || o.mn == .sbb

/-- Number of scratch registers a bound operand consumes in `Placer`. -/
def boundNeed : Bound VReg → Nat
  | .input _ (.r _) | .output .. | .tied .. => 1
  | .input _ (.m a) | .memory _ a => a.regs.length
  | .input _ (.i _) | .fixedUse .. | .fixedDef .. | .fixedTied .. => 0

/-- Whether every row in `parts` is a valid non-SIMD, stack-free, fixed-free,
memory-free chain row and the combined chain satisfies `Inst.check` and stays
within `X86.maxChain` and scratch budget `≤ 11` (leaving allocator headroom). -/
def chainSpliceOk (parts : List (X86.Op × List VReg × List (XArg VReg))) : Bool :=
  match bindParts parts with
  | none => false
  | some bp =>
      let bs := bp.flatMap (·.2)
      let defs := parts.flatMap (·.2.1)
      let uses := parts.flatMap (fun p => xargsRegs p.2.2)
      Inst.flagsOk (.chain parts) &&
      chainRowsOk parts &&
      parts.all (fun p => (X86.desc p.1).vecSem.isNone && (X86.desc p.1).implicit.isEmpty) &&
      (bs.filterMap Bound.fixed?).isEmpty &&
      (bs.map boundNeed).sum ≤ 11 &&
      distinct defs &&
      !(defs.any uses.contains)

/-- Split `parts` into `(init, c)` if its last row is `setb c`. -/
def splitTrailingSetb : List (X86.Op × List VReg × List (XArg VReg)) →
    Option (List (X86.Op × List VReg × List (XArg VReg)) × VReg)
  | [] => none
  | [(o, [c], [])] =>
      if o == X86.Op.setccM .unsignedLt then some ([], c) else none
  | p :: rest =>
      match splitTrailingSetb rest with
      | some (init, c) => some (p :: init, c)
      | none => none

/-- Check whether `parts1` and `[.zero z, .chain parts2]` can be spliced into a
single `.chain (p1 ++ p2)` eliminating `c` and `z`. -/
def trySplice (parts1 : List (X86.Op × List VReg × List (XArg VReg))) (z : VReg)
    (parts2 : List (X86.Op × List VReg × List (XArg VReg))) :
    Option (List (X86.Op × List VReg × List (XArg VReg)) × VReg) :=
  match splitTrailingSetb parts1, parts2 with
  | some (p1, c), (oCmp, [], [.r z', .r c']) :: p2 =>
      if oCmp == cmpMR64 && z == z' && c == c' && z != c && !p1.isEmpty then
        match p2 with
        | (q0, _, _) :: _ =>
            let p1Defs := p1.flatMap (·.2.1)
            let p2Uses := p2.flatMap (fun p => xargsRegs p.2.2)
            if isCarryContOp q0 && !p1Defs.contains c &&
                !p2Uses.contains c && !p2Uses.contains z &&
                chainSpliceOk parts1 && chainSpliceOk parts2 && chainSpliceOk (p1 ++ p2) then
              some (p1 ++ p2, c)
            else none
        | [] => none
      else none
  | _, _ => none

/-- Disjointness of two register lists. -/
def regsDisjoint (xs ys : List VReg) : Bool :=
  xs.all fun x => !ys.contains x

/-- Whether an instruction is a pure register/memory-access instruction
(`.op`, `.move`, `.zero`) that can safely commute past a memory-free `.chain`. -/
def isSimpleInst : Inst VReg → Bool
  | .op .. | .move .. | .zero .. => true
  | _ => false

/-- Whether `i` is a pure store (`.op` with `defs = []`, so it leaves the
register environment unchanged). -/
def isPureStore : Inst VReg → Bool
  | .op _ [] _ => true
  | _ => false

/-- Whether `i` can be hoisted before a memory-free chain `c1` (does not read
`c1.defs` and does not write `c1.uses ++ c1.defs`). -/
def canHoistBefore (c1Uses c1Defs : List VReg) (i : Inst VReg) : Bool :=
  isSimpleInst i &&
  !isPureStore i &&
  regsDisjoint i.uses c1Defs &&
  regsDisjoint i.defs (c1Uses ++ c1Defs)

/-- Result of matching one carry-chain fusion window starting at `.chain parts1`. -/
structure FuseMatch where
  hoist : List (Inst VReg)
  fused : List (X86.Op × List VReg × List (XArg VReg))
  sink : List (Inst VReg)
  after : List (Inst VReg)
  deadCarry : VReg
  deadZero : VReg
  parts2 : List (X86.Op × List VReg × List (XArg VReg))

/-- Scan a bounded window after `.chain parts1` collecting:
- `hoist`: non-store simple instructions independent of `c1`,
- `sink`: pure stores (`defs = []`),
terminated by `.zero z :: .chain parts2 :: after` where `trySplice` succeeds and
`sink` does not read `z`, `c`, or any definition of `parts2`. -/
def scanWindow (parts1 : List (X86.Op × List VReg × List (XArg VReg)))
    (c1Uses c1Defs : List VReg) :
    Nat → Bool → List (Inst VReg) → List (Inst VReg) → List (Inst VReg) →
    Option FuseMatch
  | 0, _, _, _, _ => none
  | _ + 1, _, hoistRev, sinkRev, .zero z :: .chain parts2 :: after =>
      match trySplice parts1 z parts2 with
      | some (fused, c) =>
          let sink := sinkRev.reverse
          let p2Defs := parts2.flatMap (·.2.1)
          let sinkUses := sink.flatMap Inst.uses
          if regsDisjoint sinkUses (z :: c :: p2Defs) &&
             regsDisjoint (after.flatMap Inst.uses) [c, z] then
            some { hoist := hoistRev.reverse, fused, sink, after,
                   deadCarry := c, deadZero := z, parts2 }
          else none
      | none => none
  | limit + 1, inSink, hoistRev, sinkRev, i :: rest =>
      if !inSink && canHoistBefore c1Uses c1Defs i then
        scanWindow parts1 c1Uses c1Defs limit false (i :: hoistRev) sinkRev rest
      else if isPureStore i then
        scanWindow parts1 c1Uses c1Defs limit true hoistRev (i :: sinkRev) rest
      else none
  | _ + 1, _, _, _, [] => none

/-- Perform a single fusion step at the first matching window in a call-free segment. -/
def fuseStep : List (Inst VReg) → Option (List (Inst VReg) × List VReg)
  | [] => none
  | .chain parts1 :: rest =>
      let c1 : Inst VReg := .chain parts1
      match scanWindow parts1 c1.uses c1.defs 12 false [] [] rest with
      | some m =>
          some (m.hoist ++ (.chain m.fused :: m.sink) ++ m.after, [m.deadCarry, m.deadZero])
      | none =>
          (fuseStep rest).map fun (r', d) => (.chain parts1 :: r', d)
  | i :: rest =>
      (fuseStep rest).map fun (r', d) => (i :: r', d)

/-- Iteratively apply `fuseStep` on a call-free segment up to `fuel` times. -/
def fuseSegFuel : Nat → List (Inst VReg) → List (Inst VReg) × List VReg
  | 0, is => (is, [])
  | fuel + 1, is =>
      match fuseStep is with
      | some (is', dead) =>
          let (out, more) := fuseSegFuel fuel is'
          (out, dead ++ more)
      | none => (is, [])

/-- True iff `i` is a `.call` instruction. -/
def isCallInst : Inst VReg → Bool
  | .call .. => true
  | _ => false

/-- Partition a block body into alternating call-free segments and singleton
`[.call ..]` segments, applying `fuseSegFuel` to each call-free segment. -/
def fuseRuns : List (Inst VReg) → List (Inst VReg) → List (List (Inst VReg) × List (Inst VReg) × List VReg)
  | accRev, [] =>
      if accRev.isEmpty then []
      else
        let seg := accRev.reverse
        let (tgt, dead) := fuseSegFuel seg.length seg
        [(seg, tgt, dead)]
  | accRev, i :: rest =>
      if isCallInst i then
        let prefixSeg :=
          if accRev.isEmpty then []
          else
            let seg := accRev.reverse
            let (tgt, dead) := fuseSegFuel seg.length seg
            [(seg, tgt, dead)]
        prefixSeg ++ [([i], [i], [])] ++ fuseRuns [] rest
      else
        fuseRuns (i :: accRev) rest

/-- Rewrite a block body with carry-chain fusion, returning `(newBody, deadRegs)`. -/
def fuseBody (is : List (Inst VReg)) : List (Inst VReg) × List VReg :=
  let segs := fuseRuns [] is
  ((segs.map fun s => s.2.1).flatten, segs.flatMap fun s => s.2.2)

/-- Whether a block reads none of the registers in `dead`. -/
def blockAvoids (dead : List VReg) (b : Block VReg) : Bool :=
  b.body.toList.all (fun i => i.uses.all fun x => !dead.contains x) &&
    (b.term.uses ++ b.term.edgeUses).all fun x => !dead.contains x

/-- Fast syntactic check: a function can only benefit if some block contains a
`.chain` instruction. -/
def hasChainCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    b.body.toList.any fun
      | .chain _ => true
      | _ => false

/-- Optimize a function by fusing consecutive carry/borrow chains; falls back
to `f` unchanged if no splice fired or any eliminated temporary is read
elsewhere in `f`. -/
def optFunc (f : Func VReg) : Func VReg :=
  if !hasChainCandidate f then f
  else
    let pairs := f.blocks.toList.map fun b =>
      let (body', dead) := fuseBody b.body.toList
      ({ b with body := body'.toArray }, dead)
    let dead := pairs.flatMap (·.2)
    if dead.isEmpty then f
    else
      let blocks := pairs.map (·.1)
      if blocks.all (blockAvoids dead) then { f with blocks := blocks.toArray }
      else f

/-- Optimize every function of an Xv program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.CarryChain
