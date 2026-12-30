import IxCC.X86.CompactK
import IxCC.X86.Layout.RelaxShort

/-!
# Kernel-evaluable short `rel8` relaxation and block/loop alignment (`IxCC.X86.Layout.RelaxShortK`)

Pure `List` / `OffsetTree` / `NatMap` structural-and-fuel-recursive twin of
`X86.Layout.RelaxShort.{planCompact, planForProgram, planForLayout, runWith}`
for use on the kernel-audited `Recheck.run` / `RcReplay.runUnified` / `Backend` path
(zero `Array` loops, zero `ByteArray` copies, zero `WellFounded.fix`, zero
`Std.HashMap`).
-/

namespace IxCC.X86.Layout

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream IxCC.X86.StreamCompact

private def fits8AtK (nextOffset targetOffset : Nat) : Bool :=
  Encode.fitsSigned8 ((targetOffset : Int) - (nextOffset : Int))

private def instrListSizeKAux : List Instr → Nat → Nat
  | [], acc => acc
  | i :: rest, acc => instrListSizeKAux rest (acc + instructionSizeK i)

private def blockBodySizeK (block : Block) : Nat :=
  instrListSizeKAux block.instructions.toList 0

/-- Precomputed per-block size metadata: avoids re-encoding instructions or
branch producers across `rel8` relaxation and alignment iterations. -/
private structure BlockMetaK where
  bodySize : Nat
  term : Terminator
  prodSize : Nat
  canFall : Bool

private def termProdSizeK : Terminator → Nat
  | .branch producer args _ _ _ _ => (Encode.encodeList producer args).length
  | _ => 0

private def terminatorSizeFastK (enc : BlockEnc) (prodSize : Nat) : Terminator → Nat
  | .jump _ => if enc.jmpFall then 0 else if enc.jmpShort then 2 else 5
  | .tailCall _ => if enc.jmpShort then 2 else 5
  | .branch _ _ _ _ _ .rel32 =>
      prodSize + (if enc.jccShort then 2 else 6) + (if enc.jmpShort then 2 else 5)
  | .branch _ _ _ _ _ .fall =>
      prodSize + (if enc.jccShort then 2 else 6)
  | .ret => 1
  | .externBlob k => k.size

private def precomputeMetaKAux (n : Nat) : Nat → List Block → List BlockMetaK → List BlockMetaK
  | _, [], accRev => accRev.reverse
  | i, b :: bs, accRev =>
      let canFall :=
        match b.terminator with
        | .jump target => !b.instructions.isEmpty && target.toNat == i + 1 && target.toNat < n
        | _ => false
      let m : BlockMetaK :=
        { bodySize := blockBodySizeK b
          term := b.terminator
          prodSize := termProdSizeK b.terminator
          canFall }
      precomputeMetaKAux n (i + 1) bs (m :: accRev)

private def precomputeMetaK (blocks : List Block) : List BlockMetaK :=
  precomputeMetaKAux blocks.length 0 blocks []

private def defaultEncsKAux : Nat → List BlockEnc → List BlockEnc
  | 0, acc => acc
  | n + 1, acc => defaultEncsKAux n (({} : BlockEnc) :: acc)

private def defaultEncsK (n : Nat) : List BlockEnc :=
  defaultEncsKAux n []

private def scanPlanKAux : List BlockMetaK → List BlockEnc → Nat → List Nat → List Nat
  | [], _, _, startsRev => startsRev.reverse
  | m :: metas, encs, cursor, startsRev =>
      let (enc, restEncs) := match encs with
        | e :: es => (e, es)
        | [] => ({}, [])
      let start := cursor + enc.padBefore
      let slotSz := enc.padBefore + (m.bodySize + terminatorSizeFastK enc m.prodSize m.term)
      scanPlanKAux metas restEncs (cursor + slotSz) (start :: startsRev)

private def shrinkBlockNoAlignK (startTree : OffsetTree) (m : BlockMetaK) (enc : BlockEnc)
    (start : Nat) : BlockEnc :=
  let termOff := start + m.bodySize
  match m.term with
  | .jump target =>
      let jmpF := m.canFall
      let jmpS :=
        if jmpF then false
        else if enc.jmpShort then true
        else
          match startTree.get? target.toNat with
          | some tgt => fits8AtK (termOff + 2) tgt
          | none => false
      { jccShort := false, jmpShort := jmpS, jmpFall := jmpF, padBefore := 0 }
  | .tailCall target =>
      let jmpS :=
        if enc.jmpShort then true
        else
          match startTree.get? target.toNat with
          | some tgt => fits8AtK (termOff + 2) tgt
          | none => false
      { jccShort := false, jmpShort := jmpS, jmpFall := false, padBefore := 0 }
  | .branch _ _ _ yes no .rel32 =>
      let pSize := m.prodSize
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
  | .branch _ _ _ yes _ .fall =>
      let pSize := m.prodSize
      let jccS :=
        if enc.jccShort then true
        else
          match startTree.get? yes.toNat with
          | some tgt => fits8AtK (termOff + pSize + 2) tgt
          | none => false
      { jccShort := jccS, jmpShort := false, padBefore := 0 }
  | .ret | .externBlob _ => { jccShort := false, jmpShort := false, padBefore := 0 }

private def shrinkStepNoAlignKAux (startTree : OffsetTree) :
    List BlockMetaK → List BlockEnc → List Nat → Bool → List BlockEnc → List BlockEnc × Bool
  | [], _, _, changed, accRev => (accRev.reverse, changed)
  | m :: metas, enc :: encs, start :: starts, changed, accRev =>
      let enc' := shrinkBlockNoAlignK startTree m enc start
      shrinkStepNoAlignKAux startTree metas encs starts (changed || enc' != enc) (enc' :: accRev)
  | _, _, _, changed, accRev => (accRev.reverse, changed)

private def shrinkStepNoAlignK (metas : List BlockMetaK) (encs : List BlockEnc) :
    List BlockEnc × Bool :=
  let starts := scanPlanKAux metas encs 0 []
  shrinkStepNoAlignKAux (OffsetTree.ofList starts) metas encs starts false []

private def relaxShortNoAlignLoopK (metas : List BlockMetaK) : Nat → List BlockEnc → List BlockEnc
  | 0, encs => encs
  | fuel + 1, encs =>
      let (encs', changed) := shrinkStepNoAlignK metas encs
      if changed then relaxShortNoAlignLoopK metas fuel encs' else encs'

/-- Kernel-evaluable monotonic short `rel8` relaxation without alignment padding. -/
def relaxShortNoAlignK (program : Program) (maxIters : Nat := 16) : EncodingPlan :=
  let metas := precomputeMetaK program.blocks.toList
  { blocks := (relaxShortNoAlignLoopK metas maxIters (defaultEncsK metas.length)).toArray }

private def callTargetsInInstrs (n : Nat) : List Instr → NatMap Bool → NatMap Bool
  | [], acc => acc
  | .call t :: rest, acc =>
      let acc' := if t.toNat < n then acc.insert t.toNat true else acc
      callTargetsInInstrs n rest acc'
  | _ :: rest, acc => callTargetsInInstrs n rest acc

private def callEntryMapKAux (n : Nat) : List Block → NatMap Bool → NatMap Bool
  | [], acc => acc
  | block :: rest, acc =>
      callEntryMapKAux n rest (callTargetsInInstrs n block.instructions.toList acc)

private def callEntryMapK (program : Program) : NatMap Bool :=
  let n := program.blocks.size
  let init : NatMap Bool :=
    if program.entry.toNat < n then (∅ : NatMap Bool).insert program.entry.toNat true else ∅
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

private def entryMapForLayoutK (program : Program) (shape : Shape) (pos : NatMap Nat) :
    NatMap Bool :=
  let n := program.blocks.size
  insertGroupEntries n pos shape.groups (insertPosList n pos shape.roots (callEntryMapK program))

private def alignLoopKAux (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → Nat → List BlockMetaK → List BlockEnc → List BlockEnc → List BlockEnc
  | _, _, [], _, accRev => accRev.reverse
  | i, cursor, m :: metas, encs, accRev =>
      let (enc, restEncs) := match encs with
        | e :: es => (e, es)
        | [] => ({}, [])
      let pad := if aligned i then padForAlign cursor alignBytes else 0
      let enc' : BlockEnc := { enc with padBefore := pad }
      let nextCursor :=
        cursor + (enc'.padBefore + (m.bodySize + terminatorSizeFastK enc' m.prodSize m.term))
      alignLoopKAux aligned alignBytes (i + 1) nextCursor metas restEncs (enc' :: accRev)

private def computeAlignmentK (metas : List BlockMetaK) (aligned : Nat → Bool) (alignBytes : Nat)
    (encs : List BlockEnc) : List BlockEnc :=
  alignLoopKAux aligned alignBytes 0 0 metas encs []

private def relaxBlockGeneralK (aligned : Nat → Bool) (alignBytes : Nat) (startTree : OffsetTree)
    (i : Nat) (m : BlockMetaK) (enc : BlockEnc) (start : Nat) : BlockEnc :=
  let termOff := start + m.bodySize
  match m.term with
  | .jump target =>
      let jmpF := m.canFall && !skipFallForAlign aligned alignBytes (i + 1) termOff
      let jmpS :=
        if jmpF then false
        else
          match startTree.get? target.toNat with
          | some tgt => fits8AtK (termOff + 2) tgt
          | none => false
      { enc with jccShort := false, jmpShort := jmpS, jmpFall := jmpF }
  | .tailCall target =>
      let jmpS := match startTree.get? target.toNat with
        | some tgt => fits8AtK (termOff + 2) tgt
        | none => false
      { enc with jccShort := false, jmpShort := jmpS, jmpFall := false }
  | .branch _ _ _ yes no .rel32 =>
      let pSize := m.prodSize
      let jccS := match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      let jccLen := if jccS then 2 else 6
      let jmpS := match startTree.get? no.toNat with
        | some tgt => fits8AtK (termOff + pSize + jccLen + 2) tgt
        | none => false
      { enc with jccShort := jccS, jmpShort := jmpS }
  | .branch _ _ _ yes _ .fall =>
      let pSize := m.prodSize
      let jccS := match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      { enc with jccShort := jccS, jmpShort := false }
  | .ret | .externBlob _ => { enc with jccShort := false, jmpShort := false }

private def relaxGeneralKAux (aligned : Nat → Bool) (alignBytes : Nat) (startTree : OffsetTree) :
    Nat → List BlockMetaK → List BlockEnc → List Nat → List BlockEnc → List BlockEnc
  | _, [], _, _, accRev => accRev.reverse
  | i, m :: metas, enc :: encs, start :: starts, accRev =>
      let enc' := relaxBlockGeneralK aligned alignBytes startTree i m enc start
      relaxGeneralKAux aligned alignBytes startTree (i + 1) metas encs starts (enc' :: accRev)
  | _, _, _, _, accRev => accRev.reverse

private def widenBlockK (startTree : OffsetTree) (m : BlockMetaK) (enc : BlockEnc)
    (start : Nat) : BlockEnc :=
  let termOff := start + m.bodySize
  match m.term with
  | .jump target =>
      if enc.jmpFall then enc
      else
        let jmpS := enc.jmpShort && match startTree.get? target.toNat with
          | some tgt => fits8AtK (termOff + 2) tgt
          | none => false
        { enc with jmpShort := jmpS }
  | .tailCall target =>
      let jmpS := enc.jmpShort && match startTree.get? target.toNat with
        | some tgt => fits8AtK (termOff + 2) tgt
        | none => false
      { enc with jmpShort := jmpS }
  | .branch _ _ _ yes no .rel32 =>
      let pSize := m.prodSize
      let jccS := enc.jccShort && match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      let jccLen := if jccS then 2 else 6
      let jmpS := enc.jmpShort && match startTree.get? no.toNat with
        | some tgt => fits8AtK (termOff + pSize + jccLen + 2) tgt
        | none => false
      { enc with jccShort := jccS, jmpShort := jmpS }
  | .branch _ _ _ yes _ .fall =>
      let pSize := m.prodSize
      let jccS := enc.jccShort && match startTree.get? yes.toNat with
        | some tgt => fits8AtK (termOff + pSize + 2) tgt
        | none => false
      { enc with jccShort := jccS }
  | .ret | .externBlob _ => enc

private def widenKAux (startTree : OffsetTree) :
    List BlockMetaK → List BlockEnc → List Nat → Bool → List BlockEnc → List BlockEnc × Bool
  | [], _, _, changed, accRev => (accRev.reverse, changed)
  | m :: metas, enc :: encs, start :: starts, changed, accRev =>
      let enc' := widenBlockK startTree m enc start
      widenKAux startTree metas encs starts (changed || enc' != enc) (enc' :: accRev)
  | _, _, _, changed, accRev => (accRev.reverse, changed)

private def relaxAlignPhase1K (metas : List BlockMetaK) (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → List BlockEnc → List BlockEnc
  | 0, encs => encs
  | fuel + 1, encs =>
      let starts := scanPlanKAux metas encs 0 []
      let shrunk :=
        relaxGeneralKAux aligned alignBytes (OffsetTree.ofList starts) 0 metas encs starts []
      let next := computeAlignmentK metas aligned alignBytes shrunk
      if next == encs then next
      else relaxAlignPhase1K metas aligned alignBytes fuel next

private def relaxAlignPhase2K (metas : List BlockMetaK) (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → List BlockEnc → List BlockEnc
  | 0, encs => encs
  | fuel + 1, encs =>
      let starts := scanPlanKAux metas encs 0 []
      let (widened, changed) := widenKAux (OffsetTree.ofList starts) metas encs starts false []
      if changed then
        let next := computeAlignmentK metas aligned alignBytes widened
        relaxAlignPhase2K metas aligned alignBytes fuel next
      else encs

/-- Kernel-evaluable compact & aligned `EncodingPlan` computation. -/
def planCompactK (program : Program) (aligned : Nat → Bool) (opts : LayoutOpts := {}) :
    EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !opts.relaxShort && !wantAlign then
    EncodingPlan.default program.blocks.size
  else if opts.relaxShort && !wantAlign then
    relaxShortNoAlignK program
  else if !opts.relaxShort && wantAlign then
    let metas := precomputeMetaK program.blocks.toList
    { blocks :=
        (computeAlignmentK metas aligned opts.alignBytes (defaultEncsK metas.length)).toArray }
  else
    let metas := precomputeMetaK program.blocks.toList
    let base := relaxShortNoAlignLoopK metas 16 (defaultEncsK metas.length)
    let init := computeAlignmentK metas aligned opts.alignBytes base
    let p1 := relaxAlignPhase1K metas aligned opts.alignBytes 8 init
    let p2 := relaxAlignPhase2K metas aligned opts.alignBytes (2 * metas.length + 1) p1
    { blocks := (computeAlignmentK metas aligned opts.alignBytes p2).toArray }

/-- Kernel-evaluable `EncodingPlan` directly from a linearized program. -/
def planForProgramK (program : Program) (opts : LayoutOpts := {}) : EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !wantAlign then
    planCompactK program (fun _ => false) opts
  else
    let loops : NatMap Bool := if opts.alignLoops then loopHeaderMapK program else ∅
    let entries : NatMap Bool := if opts.alignEntries then callEntryMapK program else ∅
    planCompactK program
      (fun i => (opts.alignLoops && (loops.get? i).getD false) ||
        (opts.alignEntries && (entries.get? i).getD false)) opts

/-- Kernel-evaluable `EncodingPlan` from a linearized program, its `Shape`, and `pos`. -/
def planForLayoutK (program : Program) (shape : Shape) (pos : NatMap Nat)
    (opts : LayoutOpts := {}) :
    EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !wantAlign then
    planCompactK program (fun _ => false) opts
  else
    let loops : NatMap Bool := if opts.alignLoops then loopHeaderMapK program else ∅
    let entries : NatMap Bool :=
      if opts.alignEntries then entryMapForLayoutK program shape pos else ∅
    planCompactK program
      (fun i => (opts.alignLoops && (loops.get? i).getD false) ||
        (opts.alignEntries && (entries.get? i).getD false)) opts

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
