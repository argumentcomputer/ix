import IxCC.Xv.Semantics
import IxCC.Xv.WellFormed
import IxCC.Xv.Select.IsaTarget

/-!
# Certified Post-Selection Carry-Chain Fusion (`CarryChain`)

Fuses consecutive 64-bit carry/borrow chains produced by `addCarry64` and
`subBorrow64` into a single `Inst.chain` (up to `X86.maxChain = 64` rows):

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
within `X86.maxChain = 64` and scratch budget `≤ 11` (leaving 3 GPRs headroom
out of `Xv.scratch.length = 14`; `≤ 12` is also `Placer`-sound). -/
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

/-- Maximum instruction window scanned when fusing carry/ADX chains (`X86.maxChain = 64`). -/
def scanWindowLimit : Nat := X86.maxChain

/-- Whether an `XArg` accesses memory. -/
def isMemArg : XArg VReg → Bool
  | .m _ => true
  | _ => false

/-- Whether an instruction is a pure register/memory-access instruction
(`.op`, `.move`, `.zero`) that can safely commute past a memory-free `.chain`. -/
def isSimpleInst : Inst VReg → Bool
  | .op .. | .move .. | .zero .. => true
  | _ => false

/-- Whether an instruction is a stack-free `.op` load (writes ≥ 1 register and reads a `.m` operand,
including load-form `mulx`). -/
def isMemLoad : Inst VReg → Bool
  | .op o (_ :: _) args => (X86.desc o).stack == .none && args.any isMemArg
  | _ => false

/-- Whether an instruction is a `mulx` widening multiply row. -/
def isMulxInst : Inst VReg → Bool
  | .op o _ _ => o.mn == .mulx
  | _ => false

/-- Whether an instruction is a memory-free, stack-free, non-SIMD defining instruction
(e.g. register-only `mulx`, `.move`, `.zero`, or register-only ALU `.op`) that can safely
hoist past earlier pure stores when its defs are disjoint from those stores' uses. -/
def isRegOnlyHoist : Inst VReg → Bool
  | .move .. | .zero .. => true
  | .op o (_ :: _) args =>
      (X86.desc o).stack == .none && (X86.desc o).vecSem.isNone && args.all fun a => !isMemArg a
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
      else if inSink && isRegOnlyHoist i && canHoistBefore c1Uses c1Defs i &&
              regsDisjoint i.defs (sinkRev.flatMap Inst.uses) then
        scanWindow parts1 c1Uses c1Defs limit true (i :: hoistRev) sinkRev rest
      else if isPureStore i then
        scanWindow parts1 c1Uses c1Defs limit true hoistRev (i :: sinkRev) rest
      else none
  | _ + 1, _, _, _, [] => none

/-- Perform a single fusion step at the first matching window in a call-free segment. -/
def fuseStep : List (Inst VReg) → Option (List (Inst VReg) × List VReg)
  | [] => none
  | .chain parts1 :: rest =>
      let c1 : Inst VReg := .chain parts1
      match scanWindow parts1 c1.uses c1.defs scanWindowLimit false [] [] rest with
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

/-! ## ADX Dual-Carry Chain Fusion (`IsaTarget.v3`) -/

/-- `test r/m64, imm32` row clearing both `CF := 0` and `OF := 0` in one instruction. -/
abbrev testMI64 : X86.Op := { mn := .test, w := .w64, form := .MI }
/-- `adcx r64, r/m64` (CF-only carry chain, leaves `OF` unchanged). -/
abbrev adcxRM64 : X86.Op := X86.Op.adcxRM .w64
/-- `adox r64, r/m64` (OF-only carry chain, leaves `CF` unchanged). -/
abbrev adoxRM64 : X86.Op := X86.Op.adoxRM .w64
abbrev addMR64 : X86.Op := { mn := .add, w := .w64, form := .MR }
abbrev addRM64 : X86.Op := { mn := .add, w := .w64, form := .RM }
abbrev adcMR64 : X86.Op := { mn := .adc, w := .w64, form := .MR }
abbrev adcRM64 : X86.Op := { mn := .adc, w := .w64, form := .RM }
abbrev adcMI8_64 : X86.Op := { mn := .adc, w := .w64, form := .MI8 }

/-- Convert one 64-bit `add`/`adc` chain row to `targetOp` (`adcxRM64` or `adoxRM64`).
When `zeroReg? = some z`, also converts `adc r64, 0` (`MI8`) into `targetOp r64, z`. -/
def convertAdxRow (isFirst : Bool) (targetOp : X86.Op) (zeroReg? : Option VReg)
    (part : X86.Op × List VReg × List (XArg VReg)) :
    Option (X86.Op × List VReg × List (XArg VReg)) :=
  match part with
  | (o, [dst], [.r a, .r b]) =>
      let ok := if isFirst then (o == addMR64 || o == addRM64)
                else (o == adcMR64 || o == adcRM64)
      if ok then some (targetOp, [dst], [.r a, .r b]) else none
  | (o, [dst], [.r a, .i 0]) =>
      if !isFirst && o == adcMI8_64 then
        zeroReg?.map fun z => (targetOp, [dst], [.r a, .r z])
      else none
  | _ => none

/-- Convert a 64-bit `add`+`adc*` chain (with optional trailing `setb`) to an
`adcx` or `adox` sequence plus optional trailing `setb` (only allowed on the CF/`adcx` lane). -/
def convertAdxChain (targetOp : X86.Op) (allowTrail : Bool) (zeroReg? : Option VReg)
    (parts : List (X86.Op × List VReg × List (XArg VReg))) :
    Option (List (X86.Op × List VReg × List (XArg VReg)) ×
            Option (X86.Op × List VReg × List (XArg VReg))) :=
  let (core, trail) :=
    match splitTrailingSetb parts with
    | some (init, c) => (init, some (X86.Op.setccM .unsignedLt, [c], []))
    | none => (parts, none)
  if !allowTrail && trail.isSome then none
  else
    match core with
    | first :: rest =>
        if rest.isEmpty && trail.isNone then none
        else do
          let r0 ← convertAdxRow true targetOp zeroReg? first
          let rs ← rest.mapM (convertAdxRow false targetOp zeroReg?)
          pure (r0 :: rs, trail)
    | [] => none

/-- Interleave two chains row-by-row so `adcx` (CF) and `adox` (OF) execute in parallel. -/
def interleaveParts {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleaveParts xs ys

/-- Ensure every defining row's tied first operand does not appear in any later
row's uses, guaranteeing `Validate.Check.seqLocsOk` after register allocation. -/
def tiedNoLaterUse : List (X86.Op × List VReg × List (XArg VReg)) → Bool
  | [] => true
  | (_, defs, args) :: rest =>
      let ok := match defs, args with
        | _ :: _, .r a :: _ => rest.all fun later => !(xargsRegs later.2.2).contains a
        | _, _ => true
      ok && tiedNoLaterUse rest

/-- Fuse two data-independent 64-bit carry chains into a single interleaved ADX
dual-carry `.chain` seeded by `testMI64` (`CF := 0, OF := 0`). If one chain ends
with `setb`, that chain is assigned to the `CF` (`adcx`) lane and the other to
the `OF` (`adox`) lane so `setb` reads `CF` at the end. -/
def tryDualAdx (zeroReg? : Option VReg)
    (p1 p2 : List (X86.Op × List VReg × List (XArg VReg))) :
    Option (List (X86.Op × List VReg × List (XArg VReg))) :=
  let t1Some := (splitTrailingSetb p1).isSome
  let t2Some := (splitTrailingSetb p2).isSome
  if t1Some && t2Some then none
  else
    let (cfParts, ofParts) := if t2Some then (p2, p1) else (p1, p2)
    do
      let (a1, t1) ← convertAdxChain adcxRM64 true zeroReg? cfParts
      let (a2, _) ← convertAdxChain adoxRM64 false zeroReg? ofParts
      let seedReg ← match a1 with
        | (_, [_], [.r r, .r _]) :: _ => some r
        | _ => none
      let fused := (testMI64, [], [.r seedReg, .i 0]) :: interleaveParts a1 a2 ++ t1.toList
      let d1 := p1.flatMap (·.2.1)
      let u1 := p1.flatMap (fun p => xargsRegs p.2.2)
      let d2 := p2.flatMap (·.2.1)
      let u2 := p2.flatMap (fun p => xargsRegs p.2.2)
      let zeroOk := match zeroReg? with
        | none => true
        | some z => !d1.contains z && !d2.contains z
      if zeroOk && regsDisjoint d1 u2 && regsDisjoint d2 u1 && regsDisjoint d1 d2 &&
         chainSpliceOk p1 && chainSpliceOk p2 && chainSpliceOk fused &&
         tiedNoLaterUse fused then
        some fused
      else none

/-- Result of matching one ADX dual-carry fusion window starting at `.chain parts1`. -/
structure AdxMatch where
  mid : List (Inst VReg)
  hoist : List (Inst VReg)
  fused : List (X86.Op × List VReg × List (XArg VReg))
  sink : List (Inst VReg)
  after : List (Inst VReg)
  parts2 : List (X86.Op × List VReg × List (XArg VReg))

/-- Scan past a bounded prefix of non-store simple instructions (loads, `mulx`, moves, ALU ops)
that do not overwrite `z`, locating `.chain p1` seeded by an earlier `.zero z`. -/
def scanAdxZeroPrefix (z : VReg) : Nat → List (Inst VReg) → List (Inst VReg) →
    Option (List (Inst VReg) × List (X86.Op × List VReg × List (XArg VReg)) × List (Inst VReg))
  | 0, _, _ => none
  | _ + 1, preRev, .chain p1 :: rest => some (preRev.reverse, p1, rest)
  | lim + 1, preRev, i :: rest =>
      if isSimpleInst i && !isPureStore i && !i.defs.contains z then
        scanAdxZeroPrefix z lim (i :: preRev) rest
      else none
  | _ + 1, _, [] => none

/-- Scan a bounded window after `.chain parts1` collecting:
- `mid`: the exact un-reordered intervening instructions,
- `hoist`: non-store simple instructions independent of `c1` (memory loads, `mulx`, moves, ALU ops),
  including memory-free `isRegOnlyHoist` instructions (e.g. register-only `mulx`) after earlier pure
  stores whose uses are disjoint from `i.defs`,
- `sink`: pure stores (`defs = []`),
terminated by `.chain parts2 :: after` where `tryDualAdx zeroReg? parts1 parts2` succeeds,
`hoist` does not overwrite `zeroReg?`, and `sink` does not read any definition of `parts2`. -/
def scanAdxWindow (zeroReg? : Option VReg)
    (parts1 : List (X86.Op × List VReg × List (XArg VReg)))
    (c1Uses c1Defs : List VReg) :
    Nat → Bool → List (Inst VReg) → List (Inst VReg) → List (Inst VReg) → List (Inst VReg) →
    Option AdxMatch
  | 0, _, _, _, _, _ => none
  | _ + 1, _, midRev, hoistRev, sinkRev, .chain parts2 :: after =>
      match tryDualAdx zeroReg? parts1 parts2 with
      | some fused =>
          let hoist := hoistRev.reverse
          let sink := sinkRev.reverse
          let p2Defs := parts2.flatMap (·.2.1)
          let sinkUses := sink.flatMap Inst.uses
          let hoistZeroOk := match zeroReg? with
            | none => true
            | some z => !(hoist.flatMap Inst.defs).contains z
          if hoistZeroOk && regsDisjoint sinkUses p2Defs then
            some { mid := midRev.reverse, hoist, fused, sink, after, parts2 }
          else none
      | none => none
  | limit + 1, inSink, midRev, hoistRev, sinkRev, i :: rest =>
      if !inSink && canHoistBefore c1Uses c1Defs i then
        scanAdxWindow zeroReg? parts1 c1Uses c1Defs limit false (i :: midRev) (i :: hoistRev) sinkRev rest
      else if inSink && isRegOnlyHoist i && canHoistBefore c1Uses c1Defs i &&
              regsDisjoint i.defs (sinkRev.flatMap Inst.uses) then
        scanAdxWindow zeroReg? parts1 c1Uses c1Defs limit true (i :: midRev) (i :: hoistRev) sinkRev rest
      else if isPureStore i then
        scanAdxWindow zeroReg? parts1 c1Uses c1Defs limit true (i :: midRev) hoistRev (i :: sinkRev) rest
      else none
  | _ + 1, _, _, _, _, [] => none

/-- Perform one bounded-window ADX dual-carry fusion step at the head of `xs`,
returning `(consumedSrc, emittedTgt, remaining)` or `none` when `xs = []`. -/
def optAdxStep : List (Inst VReg) →
    Option (List (Inst VReg) × List (Inst VReg) × List (Inst VReg))
  | [] => none
  | .zero z :: rest =>
      match scanAdxZeroPrefix z scanWindowLimit [] rest with
      | some (pre, p1, rest1) =>
          let c1 : Inst VReg := .chain p1
          match scanAdxWindow (some z) p1 c1.uses c1.defs scanWindowLimit false [] [] [] rest1 with
          | some m =>
              some (.zero z :: pre ++ (.chain p1 :: m.mid ++ [.chain m.parts2]),
                    .zero z :: pre ++ (m.hoist ++ (.chain m.fused :: m.sink)),
                    m.after)
          | none =>
              some ([.zero z], [.zero z], rest)
      | none =>
          some ([.zero z], [.zero z], rest)
  | .chain p1 :: rest =>
      let c1 : Inst VReg := .chain p1
      match scanAdxWindow none p1 c1.uses c1.defs scanWindowLimit false [] [] [] rest with
      | some m =>
          some (.chain p1 :: m.mid ++ [.chain m.parts2],
                m.hoist ++ (.chain m.fused :: m.sink),
                m.after)
      | none =>
          some ([.chain p1], [.chain p1], rest)
  | i :: rest => some ([i], [i], rest)

/-- Fuel-bounded driver for `optAdxBody` consuming one `optAdxStep` chunk at a time. -/
def optAdxBodyGo : Nat → List (Inst VReg) → List (Inst VReg)
  | 0, xs => xs
  | n + 1, xs =>
      match optAdxStep xs with
      | none => []
      | some (_, tgt, rest) => tgt ++ optAdxBodyGo n rest

/-- Rewrite carry chains inside a block body into interleaved ADX `adcx`/`adox`
dual-carry chains, hoisting independent simple instructions and sinking pure
stores across bounded windows (up to `scanWindowLimit = 64` instructions). -/
def optAdxBody (xs : List (Inst VReg)) : List (Inst VReg) :=
  optAdxBodyGo xs.length xs

/-- Apply ADX dual-carry fusion to every block of a function. -/
def optAdxFunc (f : Func VReg) : Func VReg :=
  if !hasChainCandidate f then f
  else { f with blocks := f.blocks.map fun b => { b with body := (optAdxBody b.body.toList).toArray } }

/-- Apply ADX dual-carry fusion to every function of an Xv program. -/
def optAdxProgram (p : VProgram) : VProgram :=
  { p with funcs := p.funcs.map optAdxFunc }

/-- ISA-gated carry-chain optimizer: portable `optProgram` on `.base` (x86-64-v1),
and `optProgram` followed by ADX `adcx`/`adox` dual-carry fusion on `.v3`. -/
def optProgramWith (isa : IsaTarget) (p : VProgram) : VProgram :=
  if isa.allowsBmi2 then optAdxProgram (optProgram p) else optProgram p

end IxCC.Xv.Select.CarryChain
