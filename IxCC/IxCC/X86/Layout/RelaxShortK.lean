import IxCC.X86.CompactK
import IxCC.X86.Layout.RelaxShort

/-!
# Kernel-evaluable short `rel8` relaxation and block/loop alignment (`IxCC.X86.Layout.RelaxShortK`)

Pure `List` / `OffsetTree` / `NatMap` structural-and-fuel-recursive twin of
`X86.Layout.RelaxShort.{planCompact, planForProgram, planForLayout, runWith}`
for use on the kernel-audited `Recheck.run` / `RcReplay.run` / `Backend` path
(zero `Array` loops, zero `ByteArray` copies, zero `WellFounded.fix`, zero
`Std.HashMap`).
-/

namespace IxCC.X86.Layout

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream IxCC.X86.StreamCompact

private def fits8AtK (nextOffset targetOffset : Nat) : Bool :=
  Encode.fitsSigned8 ((targetOffset : Int) - (nextOffset : Int))

private def instrListSizeK : List Instr → Nat
  | [] => 0
  | i :: rest => instructionSizeK i + instrListSizeK rest

private def blockBodySizeK (block : Block) : Nat :=
  instrListSizeK block.instructions.toList

private def blockSlotSizeK (enc : BlockEnc) (block : Block) : Nat :=
  enc.padBefore + (blockBodySizeK block + terminatorSizeWith enc block.terminator)

private def defaultEncsK : Nat → List BlockEnc
  | 0 => []
  | n + 1 => ({} : BlockEnc) :: defaultEncsK n

private def scanPlanKAux : List Block → List BlockEnc → Nat → List Nat → List Nat → List Nat × List Nat
  | [], _, _, startsRev, bodiesRev => (startsRev.reverse, bodiesRev.reverse)
  | block :: blocks, encs, cursor, startsRev, bodiesRev =>
      let (enc, restEncs) := match encs with
        | e :: es => (e, es)
        | [] => ({}, [])
      let start := cursor + enc.padBefore
      let bodySz := blockBodySizeK block
      let slotSz := enc.padBefore + (bodySz + terminatorSizeWith enc block.terminator)
      scanPlanKAux blocks restEncs (cursor + slotSz) (start :: startsRev) (bodySz :: bodiesRev)

private def shrinkBlockNoAlignK (startTree : OffsetTree) (block : Block) (enc : BlockEnc)
    (start bodyBytes : Nat) : BlockEnc :=
  let termOff := start + bodyBytes
  match block.terminator with
  | .jump target | .tailCall target =>
      let jmpS :=
        if enc.jmpShort then true
        else
          match startTree.get? target.toNat with
          | some tgt => fits8AtK (termOff + 2) tgt
          | none => false
      { jccShort := false, jmpShort := jmpS, padBefore := 0 }
  | .branch producer args _ yes no .rel32 =>
      let pSize := (Encode.encodeList producer args).length
      let jccS :=
        if enc.jccShort then true
        else
          match startTree.get? yes.toNat with
          | some tgt => fits8AtK (termOff + pSize + 2) tgt
          | none => false
      let jccLen := if jccS then 2 else 6
      let jmpS :=
        if enc.jmpShort then true
        else
          match startTree.get? no.toNat with
          | some tgt => fits8AtK (termOff + pSize + jccLen + 2) tgt
          | none => false
      { jccShort := jccS, jmpShort := jmpS, padBefore := 0 }
  | .branch producer args _ yes _ .fall =>
      let pSize := (Encode.encodeList producer args).length
      let jccS :=
        if enc.jccShort then true
        else
          match startTree.get? yes.toNat with
          | some tgt => fits8AtK (termOff + pSize + 2) tgt
          | none => false
      { jccShort := jccS, jmpShort := false, padBefore := 0 }
  | .ret => { jccShort := false, jmpShort := false, padBefore := 0 }

private def shrinkStepNoAlignKAux (startTree : OffsetTree) :
    List Block → List BlockEnc → List Nat → List Nat → Bool → List BlockEnc → List BlockEnc × Bool
  | [], _, _, _, changed, accRev => (accRev.reverse, changed)
  | block :: blocks, enc :: encs, start :: starts, bodySz :: bodies, changed, accRev =>
      let enc' := shrinkBlockNoAlignK startTree block enc start bodySz
      shrinkStepNoAlignKAux startTree blocks encs starts bodies (changed || enc' != enc) (enc' :: accRev)
  | _, _, _, _, changed, accRev => (accRev.reverse, changed)

private def shrinkStepNoAlignK (blocks : List Block) (encs : List BlockEnc) : List BlockEnc × Bool :=
  let (starts, bodies) := scanPlanKAux blocks encs 0 [] []
  shrinkStepNoAlignKAux (OffsetTree.ofList starts) blocks encs starts bodies false []

private def relaxShortNoAlignLoopK (blocks : List Block) : Nat → List BlockEnc → List BlockEnc
  | 0, encs => encs
  | fuel + 1, encs =>
      let (encs', changed) := shrinkStepNoAlignK blocks encs
      if changed then relaxShortNoAlignLoopK blocks fuel encs' else encs'

/-- Kernel-evaluable monotonic short `rel8` relaxation without alignment padding. -/
def relaxShortNoAlignK (program : Program) (maxIters : Nat := 16) : EncodingPlan :=
  let blocks := program.blocks.toList
  { blocks := (relaxShortNoAlignLoopK blocks maxIters (defaultEncsK blocks.length)).toArray }

private def markBackEdge (n src : Nat) (t : BlockId) (m : NatMap Bool) : NatMap Bool :=
  let ti := t.toNat
  if ti < n && ti ≤ src then m.insert ti true else m

private def loopHeaderMapKAux (n : Nat) : Nat → List Block → NatMap Bool → NatMap Bool
  | _, [], acc => acc
  | src, block :: rest, acc =>
      let acc' := match block.terminator with
        | .jump t | .tailCall t => markBackEdge n src t acc
        | .branch _ _ _ yes no _ => markBackEdge n src no (markBackEdge n src yes acc)
        | .ret => acc
      loopHeaderMapKAux n (src + 1) rest acc'

private def callTargetsInInstrs (n : Nat) : List Instr → NatMap Bool → NatMap Bool
  | [], acc => acc
  | .call t :: rest, acc =>
      let acc' := if t.toNat < n then acc.insert t.toNat true else acc
      callTargetsInInstrs n rest acc'
  | _ :: rest, acc => callTargetsInInstrs n rest acc

private def callEntryMapKAux (n : Nat) : List Block → NatMap Bool → NatMap Bool
  | [], acc => acc
  | block :: rest, acc => callEntryMapKAux n rest (callTargetsInInstrs n block.instructions.toList acc)

private def callEntryMapK (program : Program) : NatMap Bool :=
  let n := program.blocks.size
  let init : NatMap Bool := if program.entry.toNat < n then (∅ : NatMap Bool).insert program.entry.toNat true else ∅
  callEntryMapKAux n program.blocks.toList init

private def insertPosList (n : Nat) (pos : NatMap Nat) : List Nat → NatMap Bool → NatMap Bool
  | [], acc => acc
  | r :: rest, acc =>
      let acc' := match pos.get? r with
        | some idx => if idx < n then acc.insert idx true else acc
        | none => acc
      insertPosList n pos rest acc'

private def insertGroupEntries (n : Nat) (pos : NatMap Nat) : List Group → NatMap Bool → NatMap Bool
  | [], acc => acc
  | g :: rest, acc =>
      let acc' := match g.entry with
        | some e =>
          match pos.get? e with
          | some idx => if idx < n then acc.insert idx true else acc
          | none => acc
        | none => acc
      insertGroupEntries n pos rest acc'

private def entryMapForLayoutK (program : Program) (shape : Shape) (pos : NatMap Nat) : NatMap Bool :=
  let n := program.blocks.size
  insertGroupEntries n pos shape.groups (insertPosList n pos shape.roots (callEntryMapK program))

private def alignLoopKAux (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → Nat → List Block → List BlockEnc → List BlockEnc → List BlockEnc
  | _, _, [], _, accRev => accRev.reverse
  | i, cursor, block :: blocks, encs, accRev =>
      let (enc, restEncs) := match encs with
        | e :: es => (e, es)
        | [] => ({}, [])
      let pad := if aligned i then padForAlign cursor alignBytes else 0
      let enc' : BlockEnc := { enc with padBefore := pad }
      let nextCursor := cursor + blockSlotSizeK enc' block
      alignLoopKAux aligned alignBytes (i + 1) nextCursor blocks restEncs (enc' :: accRev)

private def computeAlignmentK (blocks : List Block) (aligned : Nat → Bool) (alignBytes : Nat)
    (encs : List BlockEnc) : List BlockEnc :=
  alignLoopKAux aligned alignBytes 0 0 blocks encs []

private def relaxBlockGeneralK (startTree : OffsetTree) (block : Block) (enc : BlockEnc)
    (start bodyBytes : Nat) : BlockEnc :=
  let termOff := start + bodyBytes
  match block.terminator with
  | .jump target | .tailCall target =>
      let jmpS := match startTree.get? target.toNat with
        | some tgt => fits8AtK (termOff + 2) tgt
        | none => false
      { enc with jccShort := false, jmpShort := jmpS }
  | .branch producer args _ yes no .rel32 =>
      let pSize := (Encode.encodeList producer args).length
      let jccS := match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      let jccLen := if jccS then 2 else 6
      let jmpS := match startTree.get? no.toNat with
        | some tgt => fits8AtK (termOff + pSize + jccLen + 2) tgt
        | none => false
      { enc with jccShort := jccS, jmpShort := jmpS }
  | .branch producer args _ yes _ .fall =>
      let pSize := (Encode.encodeList producer args).length
      let jccS := match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      { enc with jccShort := jccS, jmpShort := false }
  | .ret => { enc with jccShort := false, jmpShort := false }

private def relaxGeneralKAux (startTree : OffsetTree) :
    List Block → List BlockEnc → List Nat → List Nat → List BlockEnc → List BlockEnc
  | [], _, _, _, accRev => accRev.reverse
  | block :: blocks, enc :: encs, start :: starts, bodySz :: bodies, accRev =>
      let enc' := relaxBlockGeneralK startTree block enc start bodySz
      relaxGeneralKAux startTree blocks encs starts bodies (enc' :: accRev)
  | _, _, _, _, accRev => accRev.reverse

private def widenBlockK (startTree : OffsetTree) (block : Block) (enc : BlockEnc)
    (start bodyBytes : Nat) : BlockEnc :=
  let termOff := start + bodyBytes
  match block.terminator with
  | .jump target | .tailCall target =>
      let jmpS := enc.jmpShort && match startTree.get? target.toNat with
        | some tgt => fits8AtK (termOff + 2) tgt
        | none => false
      { enc with jmpShort := jmpS }
  | .branch producer args _ yes no .rel32 =>
      let pSize := (Encode.encodeList producer args).length
      let jccS := enc.jccShort && match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      let jccLen := if jccS then 2 else 6
      let jmpS := enc.jmpShort && match startTree.get? no.toNat with
        | some tgt => fits8AtK (termOff + pSize + jccLen + 2) tgt
        | none => false
      { enc with jccShort := jccS, jmpShort := jmpS }
  | .branch producer args _ yes _ .fall =>
      let pSize := (Encode.encodeList producer args).length
      let jccS := enc.jccShort && match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      { enc with jccShort := jccS }
  | .ret => enc

private def widenKAux (startTree : OffsetTree) :
    List Block → List BlockEnc → List Nat → List Nat → Bool → List BlockEnc → List BlockEnc × Bool
  | [], _, _, _, changed, accRev => (accRev.reverse, changed)
  | block :: blocks, enc :: encs, start :: starts, bodySz :: bodies, changed, accRev =>
      let enc' := widenBlockK startTree block enc start bodySz
      widenKAux startTree blocks encs starts bodies (changed || enc' != enc) (enc' :: accRev)
  | _, _, _, _, changed, accRev => (accRev.reverse, changed)

private def relaxAlignPhase1K (blocks : List Block) (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → List BlockEnc → List BlockEnc
  | 0, encs => encs
  | fuel + 1, encs =>
      let (starts, bodies) := scanPlanKAux blocks encs 0 [] []
      let shrunk := relaxGeneralKAux (OffsetTree.ofList starts) blocks encs starts bodies []
      let next := computeAlignmentK blocks aligned alignBytes shrunk
      if next == encs then next
      else relaxAlignPhase1K blocks aligned alignBytes fuel next

private def relaxAlignPhase2K (blocks : List Block) (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → List BlockEnc → List BlockEnc
  | 0, encs => encs
  | fuel + 1, encs =>
      let (starts, bodies) := scanPlanKAux blocks encs 0 [] []
      let (widened, changed) := widenKAux (OffsetTree.ofList starts) blocks encs starts bodies false []
      if changed then
        let next := computeAlignmentK blocks aligned alignBytes widened
        relaxAlignPhase2K blocks aligned alignBytes fuel next
      else encs

/-- Kernel-evaluable compact & aligned `EncodingPlan` computation. -/
def planCompactK (program : Program) (aligned : Nat → Bool) (opts : LayoutOpts := {}) : EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !opts.relaxShort && !wantAlign then
    EncodingPlan.default program.blocks.size
  else if opts.relaxShort && !wantAlign then
    relaxShortNoAlignK program
  else if !opts.relaxShort && wantAlign then
    let blocks := program.blocks.toList
    { blocks := (computeAlignmentK blocks aligned opts.alignBytes (defaultEncsK blocks.length)).toArray }
  else
    let blocks := program.blocks.toList
    let base := relaxShortNoAlignLoopK blocks 16 (defaultEncsK blocks.length)
    let init := computeAlignmentK blocks aligned opts.alignBytes base
    let p1 := relaxAlignPhase1K blocks aligned opts.alignBytes 8 init
    let p2 := relaxAlignPhase2K blocks aligned opts.alignBytes (2 * blocks.length + 1) p1
    { blocks := (computeAlignmentK blocks aligned opts.alignBytes p2).toArray }

/-- Kernel-evaluable `EncodingPlan` directly from a linearized program. -/
def planForProgramK (program : Program) (opts : LayoutOpts := {}) : EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !wantAlign then
    planCompactK program (fun _ => false) opts
  else
    let loops : NatMap Bool := if opts.alignLoops then loopHeaderMapKAux program.blocks.size 0 program.blocks.toList ∅ else ∅
    let entries : NatMap Bool := if opts.alignEntries then callEntryMapK program else ∅
    planCompactK program (fun i => (opts.alignLoops && (loops.get? i).getD false) || (opts.alignEntries && (entries.get? i).getD false)) opts

/-- Kernel-evaluable `EncodingPlan` from a linearized program, its `Shape`, and `pos`. -/
def planForLayoutK (program : Program) (shape : Shape) (pos : NatMap Nat) (opts : LayoutOpts := {}) :
    EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !wantAlign then
    planCompactK program (fun _ => false) opts
  else
    let loops : NatMap Bool := if opts.alignLoops then loopHeaderMapKAux program.blocks.size 0 program.blocks.toList ∅ else ∅
    let entries : NatMap Bool := if opts.alignEntries then entryMapForLayoutK program shape pos else ∅
    planCompactK program (fun i => (opts.alignLoops && (loops.get? i).getD false) || (opts.alignEntries && (entries.get? i).getD false)) opts

/-- Kernel-evaluable checked block layout followed by optional short `rel8` relaxation
and block/loop alignment. -/
def runWithK (p : Program) (s : Shape) (o : Order) (opts : LayoutOpts := {}) :
    Except String (Program × NatMap Nat × EncodingPlan) := do
  let (prog, pos) ← Layout.run p s o
  let plan := planForLayoutK prog s pos opts
  pure (prog, pos, plan)

/-- `Layout.runWithK` emits the exact same laid-out program and block map as `Layout.run`. -/
theorem runWithK_eq_run {p q : Program} {s : Shape} {o : Order} {opts : LayoutOpts}
    {pos : NatMap Nat} {plan : EncodingPlan}
    (h : Layout.runWithK p s o opts = .ok (q, pos, plan)) :
    Layout.run p s o = .ok (q, pos) := by
  unfold Layout.runWithK at h
  cases hr : Layout.run p s o with
  | error e => simp [hr, bind, Except.bind] at h
  | ok res =>
    rcases res with ⟨prog, pmap⟩
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    rfl

end IxCC.X86.Layout
