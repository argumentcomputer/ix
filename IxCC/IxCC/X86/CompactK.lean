import IxCC.X86.Compact

/-!
# Kernel-evaluable compact x86-64 encoder and stream validator (`IxCC.X86.CompactK`)

Kernel-reducible list-based twins of `EncodeCompact.encodeWith` and
`StreamCompact.checkWith`:

1. `EncodeCompact.encodeKWith`: builds chunks, block offsets, fixups, and the
   final text byte list purely over `List UInt8` (patching `rel32` via
   `Encode.patchK` and `rel8` via `List.set`) before wrapping into
   `Encode.Output.ofLists`. Avoids quadratic `ByteArray` appends/copies in the
   Lean kernel.
2. `StreamCompact.checkWithStreamK`: single-pass `O(n log n)` linear stream
   validator walking `output.text.data.toList` once in order via `Stream.decodesK`
   (15-byte list window + `Decode.oneFast`) and `Stream.OffsetTree` for both
   slot offsets (fall-through) and entry offsets (jumps, branches, calls).
   `checkWithStreamK_eq` proves `checkWithStreamK = checkWith`.
3. `StreamCompact.encodeKWith`: composes `EncodeCompact.encodeKWith` with
   `checkWithStreamK` and `checkWith_sound`, returning `StreamCompact.Certified`.
-/

namespace IxCC.X86.EncodeCompact

open IxCC.X86 IxCC.X86.Encode IxCC.X86.Compact

/-- A compact chunk over lists (no intermediate `ByteArray` appends). -/
structure ChunkK where
  bytes : List UInt8 := []
  fixups : List Fixup := []
  deriving Inhabited

def ChunkK.append (left right : ChunkK) : ChunkK :=
  { bytes := left.bytes ++ right.bytes
    fixups := left.fixups ++ right.fixups.map fun fixup =>
      { fixup with offset := left.bytes.length + fixup.offset } }

def ChunkK.ofEncodeK (c : Encode.ChunkK) : ChunkK :=
  { bytes := c.bytes
    fixups := c.fixups.map fun f => { offset := f.offset, width := .rel32, target := f.target } }

def rel32K (o : Op) (target : FixupTarget) : ChunkK :=
  ChunkK.ofEncodeK (Encode.rel32K o target)

def rel8K (o : Op) (target : FixupTarget) : ChunkK :=
  let encoded := encodeList o [.imm 0]
  { bytes := encoded
    fixups := [{ offset := encoded.length - 1, width := .rel8, target }] }

def encodeTerminatorKWith (enc : BlockEnc) : Terminator → ChunkK
  | .jump target =>
      if enc.jmpFall then ⟨[], []⟩
      else if enc.jmpShort then rel8K Op.jmpRel8 (.block target)
      else rel32K Op.jmpRel32 (.block target)
  | .tailCall target =>
      if enc.jmpShort then rel8K Op.jmpRel8 (.block target)
      else rel32K Op.jmpRel32 (.block target)
  | .branch producer args condition ifTrue ifFalse .rel32 =>
      let jcc := if enc.jccShort then rel8K (Op.jccRel8 condition) (.block ifTrue)
        else rel32K (Op.jccRel32 condition) (.block ifTrue)
      let jmp := if enc.jmpShort then rel8K Op.jmpRel8 (.block ifFalse)
        else rel32K Op.jmpRel32 (.block ifFalse)
      (ChunkK.mk (encodeList producer args) []).append (jcc.append jmp)
  | .branch producer args condition ifTrue _ .fall =>
      let jcc := if enc.jccShort then rel8K (Op.jccRel8 condition) (.block ifTrue)
        else rel32K (Op.jccRel32 condition) (.block ifTrue)
      (ChunkK.mk (encodeList producer args) []).append jcc
  | .ret => ⟨encodeList Op.retZO [], []⟩

private def appendRevBytes : List UInt8 → List UInt8 → List UInt8
  | [], acc => acc
  | b :: bs, acc => appendRevBytes bs (b :: acc)

private def prependShiftedFixups (base : Nat) : List Encode.Fixup → List Fixup → List Fixup
  | [], acc => acc
  | f :: fs, acc =>
      prependShiftedFixups base fs ({ offset := base + f.offset, width := .rel32, target := f.target } :: acc)

private def prependShiftedCompactFixups (base : Nat) : List Fixup → List Fixup → List Fixup
  | [], acc => acc
  | f :: fs, acc =>
      prependShiftedCompactFixups base fs ({ f with offset := base + f.offset } :: acc)

private def encodeInstrsKAux : List Instr → Nat → List UInt8 → List Fixup →
    Nat × List UInt8 × List Fixup
  | [], len, bytesRev, fixupsRev => (len, bytesRev, fixupsRev)
  | instr :: rest, len, bytesRev, fixupsRev =>
      let c := Encode.encodeInstrK instr
      encodeInstrsKAux rest (len + c.bytes.length)
        (appendRevBytes c.bytes bytesRev)
        (prependShiftedFixups len c.fixups fixupsRev)

/-- Linear `O(blockBytes)` compact block encoder using reversed byte/fixup accumulators. -/
def encodeBlockKWith (enc : BlockEnc) (block : Block) : ChunkK :=
  let pad := nopPadList enc.padBefore
  let (len1, bytesRev1, fixupsRev1) :=
    encodeInstrsKAux block.instructions.toList pad.length (appendRevBytes pad []) []
  let term := encodeTerminatorKWith enc block.terminator
  let bytesRev2 := appendRevBytes term.bytes bytesRev1
  let fixupsRev2 := prependShiftedCompactFixups len1 term.fixups fixupsRev1
  { bytes := bytesRev2.reverse, fixups := fixupsRev2.reverse }

/-- Tail-recursive slot offset computation for `chunks`. -/
private def layoutSlotsKAux : List ChunkK → Nat → List Nat → List Nat
  | [], _, accRev => accRev.reverse
  | chunk :: chunks, cursor, accRev =>
      layoutSlotsKAux chunks (cursor + chunk.bytes.length) (cursor :: accRev)

/-- Slot offset of each chunk. -/
def layoutSlotsK (chunks : List ChunkK) (cursor : Nat) : List Nat :=
  layoutSlotsKAux chunks cursor []

/-- Tail-recursive per-block entry offset (`slot + padBefore`) aligned with `chunks`. -/
private def blockStartsKAux : List Nat → List BlockEnc → List Nat → List Nat
  | [], _, accRev => accRev.reverse
  | slot :: slots, enc :: encs, accRev => blockStartsKAux slots encs ((slot + enc.padBefore) :: accRev)
  | slot :: slots, [], accRev => blockStartsKAux slots [] (slot :: accRev)

/-- Per-block entry offset (`slot + padBefore`) aligned with `chunks`. -/
def blockStartsK (slots : List Nat) (encs : List BlockEnc) : List Nat :=
  blockStartsKAux slots encs []

/-- Split off `n` bytes from `xs`, pushing them in reverse onto `accRev` in `O(n)`. -/
private def splitAtRevK : Nat → List UInt8 → List UInt8 → List UInt8 × List UInt8
  | 0, xs, accRev => (accRev, xs)
  | _, [], accRev => (accRev, [])
  | n + 1, x :: xs, accRev => splitAtRevK n xs (x :: accRev)

/-- Single-pass `O(chunkBytes + fixups * log B)` compact fixup resolver for one chunk:
patches sorted non-overlapping `rel32`/`rel8` fixups directly while emitting reversed text
bytes onto `outRev`, avoiding `O(F * N)` full-buffer `List.set` and list flattening. -/
private def patchChunkLinearK (starts : Stream.OffsetTree) (base : Nat) :
    Nat → List UInt8 → List Fixup → List UInt8 → List Relocation →
    Except Encode.Error (List UInt8 × List Relocation)
  | _, restBytes, [], outRev, relocsRev =>
      .ok (appendRevBytes restBytes outRev, relocsRev)
  | pos, bytes, fixup :: fixups, outRev, relocsRev =>
      let absOff := base + fixup.offset
      match fixup.target with
      | .intrinsic intrinsic =>
          patchChunkLinearK starts base pos bytes fixups outRev
            ({ offset := absOff, symbol := intrinsicSymbol intrinsic } :: relocsRev)
      | .block target =>
          match starts.get? target.toNat with
          | none => .error (.missingBlock target)
          | some targetOffset =>
              if fixup.offset < pos then
                .error (.invalidPatch absOff (base + pos + bytes.length))
              else
                let (prefixRev, afterSkip) := splitAtRevK (fixup.offset - pos) bytes outRev
                match fixup.width with
                | .rel32 =>
                    match afterSkip with
                    | _ :: _ :: _ :: _ :: tail =>
                        let afterPatch := absOff + 4
                        let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
                        if fitsSigned32 displacement then
                          patchChunkLinearK starts base (fixup.offset + 4) tail fixups
                            (appendRevBytes (Encode.signed32List displacement) prefixRev) relocsRev
                        else .error (.displacementOutOfRange afterPatch targetOffset)
                    | _ => .error (.invalidPatch absOff (base + pos + bytes.length))
                | .rel8 =>
                    match afterSkip with
                    | _ :: tail =>
                        let afterPatch := absOff + 1
                        let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
                        if fitsSigned8 displacement then
                          patchChunkLinearK starts base (fixup.offset + 1) tail fixups
                            (signed8Byte displacement :: prefixRev) relocsRev
                        else .error (.displacementOutOfRange afterPatch targetOffset)
                    | _ => .error (.invalidPatch absOff (base + pos + bytes.length))

/-- Linear `O(N + F log B)` resolution across all chunks, emitting one reversed byte list. -/
private def resolveChunksKAux (starts : Stream.OffsetTree) :
    List ChunkK → List Nat → List UInt8 → List Relocation →
    Except Encode.Error (List UInt8 × List Relocation)
  | [], _, outRev, relocsRev => .ok (outRev.reverse, relocsRev.reverse)
  | _, [], outRev, relocsRev => .ok (outRev.reverse, relocsRev.reverse)
  | chunk :: chunks, base :: bases, outRev, relocsRev =>
      match patchChunkLinearK starts base 0 chunk.bytes chunk.fixups outRev relocsRev with
      | .error e => .error e
      | .ok (outRev', relocsRev') => resolveChunksKAux starts chunks bases outRev' relocsRev'

private def planListForAux (plan : EncodingPlan) : Nat → List Block → List BlockEnc → List BlockEnc
  | _, [], accRev => accRev.reverse
  | i, _ :: rest, accRev => planListForAux plan (i + 1) rest (plan.at i :: accRev)

/-- Extract the per-block `BlockEnc` list for `blocks` from `plan`. -/
def planListFor (plan : EncodingPlan) (start : Nat) (blocks : List Block) : List BlockEnc :=
  planListForAux plan start blocks []

private def encodeChunksKAux : List Block → List BlockEnc → List ChunkK → List ChunkK
  | [], _, accRev | _, [], accRev => accRev.reverse
  | b :: bs, e :: es, accRev => encodeChunksKAux bs es (encodeBlockKWith e b :: accRev)

/-- Kernel-evaluable linear `O(N + F log B)` list-based compact encoder
(`rel8` jumps/branches and canonical NOP pads). -/
def encodeKWith (checked : Checked) (plan : EncodingPlan) : Except Encode.Error Encode.Output := do
  let blocks := checked.program.blocks.toList
  let encs := planListFor plan 0 blocks
  if encs.any (fun e => e.padBefore == 1) then
    throw .malformedControl
  let chunks := encodeChunksKAux blocks encs []
  let slotOffsets := layoutSlotsK chunks 0
  let blockOffsets := blockStartsK slotOffsets encs
  let startTree := Stream.OffsetTree.ofList blockOffsets
  let (text, relocations) ← resolveChunksKAux startTree chunks slotOffsets [] []
  pure (Output.ofLists text blockOffsets relocations)

end IxCC.X86.EncodeCompact

namespace IxCC.X86.StreamCompact

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream

/-! ## Single-pass kernel-reducible linear compact stream validator (`checkWithStreamK`) -/

/-- Cached per-block scan record for `checkWithStreamK`. -/
structure CompactBlockScanK where
  block : Block
  enc : BlockEnc
  instrSizes : List Nat
  bodySize : Nat
  slotSize : Nat

/-- Tail-recursive single-pass scan of all blocks under `plan`: computes slot
offsets, entry offsets, cached per-block records, total text size, and expected
runtime relocations. -/
def scanCompactBlocksKAux (plan : EncodingPlan) : Nat → Nat → List Block →
    List Nat → List Nat → List CompactBlockScanK → List Encode.Relocation →
    List Nat × List Nat × List CompactBlockScanK × Nat × List Encode.Relocation
  | _, cursor, [], slotsRev, startsRev, scansRev, relocsRev =>
      (slotsRev.reverse, startsRev.reverse, scansRev.reverse, cursor, relocsRev.reverse)
  | idx, cursor, block :: rest, slotsRev, startsRev, scansRev, relocsRev =>
      let enc := plan.at idx
      let start := cursor + enc.padBefore
      let (bodySz, instrSizes, relocsRev') := scanBodyK start block.instructions.toList 0 [] relocsRev
      let slotSz := enc.padBefore + (bodySz + terminatorSizeWith enc block.terminator)
      scanCompactBlocksKAux plan (idx + 1) (cursor + slotSz) rest
        (cursor :: slotsRev) (start :: startsRev)
        (⟨block, enc, instrSizes, bodySz, slotSz⟩ :: scansRev) relocsRev'

/-- Context carried across the linear byte-list walk. -/
structure CompactWalkK where
  slotTree : OffsetTree
  startTree : OffsetTree
  numBlocks : Nat
  externals : ExternalTargets

def CompactWalkK.Fits (w : CompactWalkK) (program : Program) (plan : EncodingPlan) : Prop :=
  w.numBlocks = program.blocks.size ∧
    (∀ i, w.slotTree.get? i = (slotSizesWith program plan |> fun _ =>
      if i < program.blocks.size then some (slotOffsetWith program plan i) else none)) ∧
    (∀ i, w.startTree.get? i = (if i < program.blocks.size then some (blockStartWith program plan i) else none))

def targets32StreamK (w : CompactWalkK) (rest : List UInt8) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) : Bool :=
  match w.startTree.get? target.toNat with
  | none => false
  | some targetOffset =>
      Encode.fitsSigned32 ((targetOffset : Int) - (offset + length)) &&
        decodesK rest (operation (displacement (offset + length) targetOffset)) length

def targets8StreamK (w : CompactWalkK) (rest : List UInt8) (offset : Nat)
    (operation : UInt8 → Decode.Operation) (target : BlockId) : Bool :=
  match w.startTree.get? target.toNat with
  | none => false
  | some targetOffset =>
      Encode.fitsSigned8 ((targetOffset : Int) - (offset + 2)) &&
        decodesK rest (operation (displacement8 (offset + 2) targetOffset)) 2

def fallsStreamK (w : CompactWalkK) (offset : Nat) (target : BlockId) : Bool :=
  match w.slotTree.get? target.toNat with
  | none => false
  | some slot => slot == offset

def nopLengthsStreamK : List UInt8 → List Nat → Bool
  | _, [] => true
  | rest, len :: lens =>
      decodesK rest (nopOperation len) len && nopLengthsStreamK (rest.drop len) lens

def nopPadStreamK (rest : List UInt8) (pad : Nat) : Bool :=
  decide (pad ≠ 1) && nopLengthsStreamK rest (nopLengths pad)

def instrStreamK (w : CompactWalkK) (rest : List UInt8) (offset size : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => targets32StreamK w rest offset .call 5 target
  | .callRuntime intrinsic =>
      match w.externals intrinsic with
      | none => decodesK rest (.call 0) 5
      | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
          decodesK rest (.call (externalDisplacement (offset + 5) target)) 5
  | .fused producer pargs consumer cargs =>
      let psize := (Encode.encodeList producer pargs).length
      decodesK rest (.op producer pargs) psize &&
        decodesK (rest.drop psize) (.op consumer cargs) (Encode.encodeList consumer cargs).length
  | .chain first parts => rowsMatchK rest (first :: parts)
  | _ => decodesK rest (Encode.instructionOperation instruction) size

def termStreamK (w : CompactWalkK) (enc : BlockEnc) (rest : List UInt8) (offset : Nat) : Terminator → Bool
  | .jump target =>
      if enc.jmpFall then fallsStreamK w offset target
      else if enc.jmpShort then targets8StreamK w rest offset .jump8 target
      else targets32StreamK w rest offset .jump 5 target
  | .tailCall target =>
      if enc.jmpShort then targets8StreamK w rest offset .jump8 target
      else targets32StreamK w rest offset .jump 5 target
  | .ret => decodesK rest .ret 1
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeList producer args).length
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8StreamK w (rest.drop size) (offset + size) (.branch8 condition) yes
        else targets32StreamK w (rest.drop size) (offset + size) (.branch condition) 6 yes
      let jmpOk := if enc.jmpShort then
          targets8StreamK w (rest.drop (size + jccLen)) (offset + size + jccLen) .jump8 no
        else targets32StreamK w (rest.drop (size + jccLen)) (offset + size + jccLen) .jump 5 no
      decodesK rest (.op producer args) size && jccOk && jmpOk
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeList producer args).length
      let jccLen := if enc.jccShort then 2 else 6
      let jccOk := if enc.jccShort then targets8StreamK w (rest.drop size) (offset + size) (.branch8 condition) yes
        else targets32StreamK w (rest.drop size) (offset + size) (.branch condition) 6 yes
      decodesK rest (.op producer args) size && jccOk && fallsStreamK w (offset + size + jccLen) no

def bodyStreamK (w : CompactWalkK) (enc : BlockEnc) (terminator : Terminator) :
    List Instr → List Nat → List UInt8 → Nat → Bool
  | [], _, rest, offset => termStreamK w enc rest offset terminator
  | instr :: instrs, sz :: sizes, rest, offset =>
      instrStreamK w rest offset sz instr &&
        bodyStreamK w enc terminator instrs sizes (rest.drop sz) (offset + sz)
  | _ :: _, [], _, _ => false

def blocksStreamK (w : CompactWalkK) : List CompactBlockScanK → List UInt8 → Nat → Bool
  | [], _, _ => true
  | scan :: scans, rest, slot =>
      let pad := scan.enc.padBefore
      nopPadStreamK rest pad &&
        (!scan.enc.jmpFall || !scan.block.instructions.isEmpty) &&
        bodyStreamK w scan.enc scan.block.terminator scan.block.instructions.toList scan.instrSizes
          (rest.drop pad) (slot + pad) &&
        blocksStreamK w scans (rest.drop scan.slotSize) (slot + scan.slotSize)

/-- Kernel-reducible `O(n log n)` linear compact stream validator (`checkWithStreamK_eq`). -/
def checkWithStreamK (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) : Bool :=
  let blocks := program.blocks.toList
  let (slots, starts, scans, total, relocs) := scanCompactBlocksKAux plan 0 0 blocks [] [] [] []
  decide (total < UInt64.size) && output.text.size == total &&
    output.blockOffsets.toList == starts && output.relocations.toList == relocs &&
    blocksStreamK ⟨OffsetTree.ofList slots, OffsetTree.ofList starts, blocks.length, externals⟩
      scans output.text.data.toList 0

/-! ## Equivalence proof `checkWithStreamK = checkWith` -/

private def bodyRelocsWithSpec (base offset : Nat) : List Instr → List Encode.Relocation
  | [] => []
  | instruction :: rest =>
    let tail := bodyRelocsWithSpec base (offset + instructionSize instruction) rest
    match instruction with
    | .callRuntime intrinsic =>
      { offset := base + offset + 1, symbol := Encode.intrinsicSymbol intrinsic, addend := -4 } :: tail
    | _ => tail

private theorem scanBodyK_spec' (base : Nat) :
    ∀ (instrs : List Instr) (size : Nat) (sizesRev : List Nat) (relocsRev : List Encode.Relocation),
      scanBodyK base instrs size sizesRev relocsRev =
        (size + (instrs.map instructionSize).sum,
          sizesRev.reverse ++ instrs.map instructionSize,
          (bodyRelocsWithSpec base size instrs).reverse ++ relocsRev)
  | [], size, sizesRev, relocsRev => by simp [scanBodyK, bodyRelocsWithSpec]
  | instruction :: rest, size, sizesRev, relocsRev => by
    simp only [scanBodyK, instructionSizeK_eq, bodyRelocsWithSpec]
    rw [scanBodyK_spec' base rest]
    cases instruction <;>
      simp only [List.map_cons, List.sum_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append, Nat.add_assoc]

private theorem bodyRelocsWithSpec_eq_filterMap (base : Nat) (block : Block) :
    ∀ (j : Nat), j ≤ block.instructions.size →
      bodyRelocsWithSpec base (instructionOffset block j) (block.instructions.toList.drop j) =
        (block.instructions.toList.zipIdx.drop j).filterMap fun (instruction, instructionIndex) =>
          match instruction with
          | .callRuntime intrinsic => some {
              offset := base + instructionOffset block instructionIndex + 1
              symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
          | _ => none := by
  intro j bound
  induction h : block.instructions.size - j generalizing j with
  | zero =>
    have equal : j = block.instructions.size := by omega
    subst equal
    rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp)]
    rfl
  | succ n ih =>
    have small : j < block.instructions.size := by omega
    have found : block.instructions[j]? = some block.instructions.toList[j] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hzip : block.instructions.toList.zipIdx.drop j =
        (block.instructions.toList[j], j) :: block.instructions.toList.zipIdx.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [List.drop_eq_getElem_cons (by simpa using small), hzip]
    simp only [bodyRelocsWithSpec, ← instructionOffset_next found, ih (j + 1) (by omega) (by omega)]
    cases block.instructions.toList[j] <;> rfl

private theorem blockRelocsWith_eq (base : Nat) (block : Block) :
    bodyRelocsWithSpec base 0 block.instructions.toList =
      block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
        match instruction with
        | .callRuntime intrinsic => some {
            offset := base + instructionOffset block instructionIndex + 1
            symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
        | _ => none := by
  have := bodyRelocsWithSpec_eq_filterMap base block 0 (Nat.zero_le _)
  simpa [instructionOffset_zero] using this

private def blockScanSpec (plan : EncodingPlan) (idx : Nat) (block : Block) : CompactBlockScanK :=
  let enc := plan.at idx
  ⟨block, enc, instructionSizes block, (instructionSizes block).sum, blockSlotSizeWith enc block⟩

private theorem scanCompactBlocksKAux_spec (program : Program) (plan : EncodingPlan) :
    ∀ (k : Nat), k ≤ program.blocks.size →
    ∀ (slotsRev startsRev : List Nat) (scansRev : List CompactBlockScanK)
      (relocsRev : List Encode.Relocation),
      scanCompactBlocksKAux plan k (slotOffsetWith program plan k) (program.blocks.toList.drop k)
          slotsRev startsRev scansRev relocsRev =
        (slotsRev.reverse ++ (List.range' k (program.blocks.size - k)).map (slotOffsetWith program plan),
         startsRev.reverse ++ (List.range' k (program.blocks.size - k)).map (blockStartWith program plan),
         scansRev.reverse ++ (program.blocks.toList.zipIdx.drop k).map (fun (b, i) => blockScanSpec plan i b),
         textSizeWith program plan,
         relocsRev.reverse ++ (program.blocks.toList.zipIdx.drop k).flatMap fun (block, blockIndex) =>
           block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
             match instruction with
             | .callRuntime intrinsic => some {
                 offset := blockStartWith program plan blockIndex + instructionOffset block instructionIndex + 1
                 symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
             | _ => none) := by
  intro k bound
  induction h : program.blocks.size - k generalizing k with
  | zero =>
    have equal : k = program.blocks.size := by omega
    subst equal
    intro slotsRev startsRev scansRev relocsRev
    rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp)]
    simp [scanCompactBlocksKAux, slotOffsetWith_end]
  | succ n ih =>
    intro slotsRev startsRev scansRev relocsRev
    have small : k < program.blocks.size := by omega
    have found : program.blocks[k]? = some program.blocks.toList[k] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hzip : program.blocks.toList.zipIdx.drop k =
        (program.blocks.toList[k], k) :: program.blocks.toList.zipIdx.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [List.drop_eq_getElem_cons (by simpa using small)]
    unfold scanCompactBlocksKAux
    dsimp only
    rw [scanBodyK_spec']
    simp only [Nat.zero_add, List.reverse_nil, List.nil_append]
    have hbody : (program.blocks.toList[k].instructions.toList.map instructionSize).sum =
        (instructionSizes program.blocks.toList[k]).sum := rfl
    have hslot : slotOffsetWith program plan k +
        ((plan.at k).padBefore + ((instructionSizes program.blocks.toList[k]).sum +
          terminatorSizeWith (plan.at k) program.blocks.toList[k].terminator)) =
        slotOffsetWith program plan (k + 1) := by
      rw [slotOffsetWith_next found]
      rfl
    have hstart : slotOffsetWith program plan k + (plan.at k).padBefore =
        blockStartWith program plan k := rfl
    rw [hbody, hslot, hstart, ih (k + 1) (by omega) (by omega)]
    rw [hzip]
    simp only [List.range'_succ, List.map_cons, List.flatMap_cons, List.reverse_cons,
      List.reverse_append, List.reverse_reverse, List.append_assoc, List.cons_append,
      List.nil_append, blockRelocsWith_eq, blockScanSpec, instructionSizes, blockSlotSizeWith,
      blockBodySizeWith]

private theorem scanCompactBlocksKAux_start (program : Program) (plan : EncodingPlan) :
    scanCompactBlocksKAux plan 0 0 program.blocks.toList [] [] [] [] =
      ((List.range program.blocks.size).map (slotOffsetWith program plan),
       (blockOffsetsWith program plan).toList,
       program.blocks.toList.zipIdx.map (fun (b, i) => blockScanSpec plan i b),
       textSizeWith program plan,
       (expectedRelocationsWith program plan).toList) := by
  have h := scanCompactBlocksKAux_spec program plan 0 (Nat.zero_le _) [] [] [] []
  simp only [slotOffsetWith_zero, List.drop_zero, List.reverse_nil, List.nil_append,
    Nat.sub_zero, ← List.range_eq_range'] at h
  rw [h]
  simp only [blockOffsetsWith, expectedRelocationsWith, Array.toList_map, List.toList_toArray]
  rfl

private theorem compactWalk_fits (program : Program) (plan : EncodingPlan) (externals : ExternalTargets) :
    CompactWalkK.Fits
      ⟨OffsetTree.ofList ((List.range program.blocks.size).map (slotOffsetWith program plan)),
       OffsetTree.ofList (blockOffsetsWith program plan).toList,
       program.blocks.toList.length, externals⟩ program plan := by
  refine ⟨by simp, fun i => ?_, fun i => ?_⟩
  · rw [OffsetTree.get?_ofList]
    by_cases h : i < program.blocks.size
    · simp [h]
    · simp [h]
  · rw [OffsetTree.get?_ofList]
    simp only [blockOffsetsWith, Array.toList_map]
    by_cases h : i < program.blocks.size
    · simp [h]
    · simp [h]

private theorem targets32StreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (text : ByteArray) (offset : Nat)
    (op : Imm32 → Decode.Operation) (len : Nat) (target : BlockId) :
    targets32StreamK w (text.data.toList.drop offset) offset op len target =
      targets32 program plan text offset op len target := by
  unfold targets32StreamK targets32
  rw [fits.2.2 target.toNat]
  by_cases h : target.toNat < program.blocks.size
  · simp [h, decodesK_eq]
  · simp [h]

private theorem targets8StreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (text : ByteArray) (offset : Nat)
    (op : UInt8 → Decode.Operation) (target : BlockId) :
    targets8StreamK w (text.data.toList.drop offset) offset op target =
      targets8 program plan text offset op target := by
  unfold targets8StreamK targets8
  rw [fits.2.2 target.toNat]
  by_cases h : target.toNat < program.blocks.size
  · simp [h, decodesK_eq]
  · simp [h]

private theorem fallsStreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (offset : Nat) (target : BlockId) :
    fallsStreamK w offset target = fallsWith program plan offset target := by
  unfold fallsStreamK fallsWith
  rw [fits.2.1 target.toNat]
  by_cases h : target.toNat < program.blocks.size
  · simp [h]
  · simp [h]

private theorem nopLengthsStreamK_eq (text : ByteArray) :
    ∀ (offset : Nat) (lens : List Nat),
      nopLengthsStreamK (text.data.toList.drop offset) lens =
        nopLengthsMatch decodes text offset lens
  | _, [] => rfl
  | offset, len :: lens => by
    simp only [nopLengthsStreamK, nopLengthsMatch, decodesK_eq, List.drop_drop,
      nopLengthsStreamK_eq text (offset + len) lens]

private theorem nopPadStreamK_eq (text : ByteArray) (offset pad : Nat) :
    nopPadStreamK (text.data.toList.drop offset) pad = nopPadMatches text offset pad := by
  simp only [nopPadStreamK, nopPadMatches, nopLengthsStreamK_eq]

private theorem instrStreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (text : ByteArray) (offset : Nat) (instruction : Instr) :
    instrStreamK w (text.data.toList.drop offset) offset (instructionSize instruction) instruction =
      instructionMatchesWith program plan text w.externals offset instruction := by
  cases instruction with
  | call target => exact targets32StreamK_eq fits text offset .call 5 target
  | callRuntime intrinsic =>
    unfold instrStreamK instructionMatchesWith
    simp only [decodesK_eq]
    rfl
  | fused producer pargs consumer cargs =>
    unfold instrStreamK instructionMatchesWith
    simp only [List.drop_drop, decodesK_eq, encodeList_length]
  | chain first parts =>
    unfold instrStreamK instructionMatchesWith
    exact rowsMatchK_eq text offset _
  | op o args =>
    unfold instrStreamK instructionMatchesWith
    simp only [decodesK_eq]
  | unwind source =>
    unfold instrStreamK instructionMatchesWith
    simp only [decodesK_eq]

private theorem termStreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (enc : BlockEnc) (text : ByteArray) (offset : Nat)
    (terminator : Terminator) :
    termStreamK w enc (text.data.toList.drop offset) offset terminator =
      terminatorMatchesWith program plan enc text offset terminator := by
  cases terminator with
  | jump target =>
    cases hf : enc.jmpFall
    · cases h : enc.jmpShort
      · simp only [termStreamK, terminatorMatchesWith, hf, h, Bool.false_eq_true, ↓reduceIte]
        exact targets32StreamK_eq fits text offset .jump 5 target
      · simp only [termStreamK, terminatorMatchesWith, hf, h, Bool.false_eq_true, ↓reduceIte]
        exact targets8StreamK_eq fits text offset .jump8 target
    · simp only [termStreamK, terminatorMatchesWith, hf, ↓reduceIte]
      exact fallsStreamK_eq fits offset target
  | tailCall target =>
    cases h : enc.jmpShort
    · simp only [termStreamK, terminatorMatchesWith, h, Bool.false_eq_true, ↓reduceIte]
      exact targets32StreamK_eq fits text offset .jump 5 target
    · simp only [termStreamK, terminatorMatchesWith, h, ↓reduceIte]
      exact targets8StreamK_eq fits text offset .jump8 target
  | ret => exact decodesK_eq text offset .ret 1
  | branch producer args condition yes no reach =>
    cases reach <;> cases enc.jccShort <;> cases enc.jmpShort <;>
      unfold termStreamK terminatorMatchesWith <;>
      simp only [List.drop_drop, ← Nat.add_assoc, encodeList_length,
        decodesK_eq, targets32StreamK_eq fits, targets8StreamK_eq fits, fallsStreamK_eq fits] <;>
      rfl

private theorem bodyStreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (enc : BlockEnc) (text : ByteArray) (block : Block) (start : Nat) :
    ∀ (j : Nat), j ≤ block.instructions.size →
      bodyStreamK w enc block.terminator (block.instructions.toList.drop j)
          ((instructionSizes block).drop j)
          (text.data.toList.drop (start + instructionOffset block j)) (start + instructionOffset block j) =
        ((List.range' j (block.instructions.size - j)).all (fun index =>
          match block.instructions[index]? with
          | none => false
          | some instruction => instructionMatchesWith program plan text w.externals
              (start + instructionOffset block index) instruction) &&
        terminatorMatchesWith program plan enc text
          (start + instructionOffset block block.instructions.size) block.terminator) := by
  intro j bound
  induction h : block.instructions.size - j generalizing j with
  | zero =>
    have equal : j = block.instructions.size := by omega
    subst equal
    rw [List.drop_eq_nil_of_le (by simp)]
    simp only [bodyStreamK, List.range'_zero, List.all_nil, Bool.true_and]
    exact termStreamK_eq fits enc text _ block.terminator
  | succ n ih =>
    have small : j < block.instructions.size := by omega
    have found : block.instructions[j]? = some block.instructions.toList[j] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hsizes : (instructionSizes block).drop j =
        instructionSize block.instructions.toList[j] :: (instructionSizes block).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [instructionSizes]; omega)]
      simp [instructionSizes]
    rw [List.drop_eq_getElem_cons (by simpa using small), hsizes]
    simp only [bodyStreamK, List.range'_succ, List.all_cons]
    rw [instrStreamK_eq fits, List.drop_drop, Nat.add_assoc, ← instructionOffset_next found,
      ih (j + 1) (by omega) (by omega), found]
    simp only [Bool.and_assoc]

private theorem bodyStreamK_start {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (enc : BlockEnc) (text : ByteArray) (block : Block) (start : Nat) :
    bodyStreamK w enc block.terminator block.instructions.toList (instructionSizes block)
        (text.data.toList.drop start) start =
      ((List.range block.instructions.size).all (fun index =>
        match block.instructions[index]? with
        | none => false
        | some instruction => instructionMatchesWith program plan text w.externals
            (start + instructionOffset block index) instruction) &&
      terminatorMatchesWith program plan enc text
        (start + instructionOffset block block.instructions.size) block.terminator) := by
  have := bodyStreamK_eq fits enc text block start 0 (Nat.zero_le _)
  simp only [List.drop_zero, instructionOffset_zero, Nat.add_zero, Nat.sub_zero] at this
  rw [this, List.range_eq_range']

private theorem blocksStreamK_eq {w : CompactWalkK} {program : Program} {plan : EncodingPlan}
    (fits : w.Fits program plan) (output : Encode.Output) :
    ∀ (k : Nat), k ≤ program.blocks.size →
      blocksStreamK w ((program.blocks.toList.zipIdx.drop k).map (fun (b, i) => blockScanSpec plan i b))
          (output.text.data.toList.drop (slotOffsetWith program plan k)) (slotOffsetWith program plan k) =
        (List.range' k (program.blocks.size - k)).all (blockMatchesWith program plan output w.externals) := by
  intro k bound
  induction h : program.blocks.size - k generalizing k with
  | zero =>
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    have small : k < program.blocks.size := by omega
    have found : program.blocks[k]? = some program.blocks.toList[k] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hzip : program.blocks.toList.zipIdx.drop k =
        (program.blocks.toList[k], k) :: program.blocks.toList.zipIdx.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [hzip, List.map_cons]
    simp only [blocksStreamK, List.range'_succ, List.all_cons]
    have hscan : blockScanSpec plan k program.blocks.toList[k] =
        ⟨program.blocks.toList[k], plan.at k, instructionSizes program.blocks.toList[k],
         (instructionSizes program.blocks.toList[k]).sum,
         blockSlotSizeWith (plan.at k) program.blocks.toList[k]⟩ := rfl
    rw [hscan]
    dsimp only
    rw [nopPadStreamK_eq, List.drop_drop, bodyStreamK_start fits,
      List.drop_drop, ← slotOffsetWith_next found, ih (k + 1) (by omega) (by omega)]
    simp only [blockMatchesWith, found, blockStartWith, Bool.and_assoc]
    rfl

/-- The linear kernel-reducible compact validator equals `checkWith`. -/
theorem checkWithStreamK_eq (program : Program) (plan : EncodingPlan) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) :
    checkWithStreamK program plan output externals = checkWith program plan output externals := by
  unfold checkWithStreamK checkWith
  dsimp only
  rw [scanCompactBlocksKAux_start]
  have offsets : (output.blockOffsets.toList == (blockOffsetsWith program plan).toList) =
      (output.blockOffsets == blockOffsetsWith program plan) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Array.toList_inj]
  have relocations : (output.relocations.toList == (expectedRelocationsWith program plan).toList) =
      (output.relocations == expectedRelocationsWith program plan) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Array.toList_inj]
  have walk := blocksStreamK_eq (compactWalk_fits program plan externals) output 0 (Nat.zero_le _)
  simp only [List.drop_zero, slotOffsetWith_zero, Nat.sub_zero, ← List.range_eq_range'] at walk
  simp only [offsets, relocations, walk]

/-- Kernel-evaluable compact encoder + certified stream validation via `checkWithStreamK`
and `checkWith_sound`. -/
def encodeKWith (checked : Checked) (plan : EncodingPlan) :
    Except Stream.Error (Certified checked plan) := do
  let output ← (EncodeCompact.encodeKWith checked plan).mapError Stream.Error.encoder
  if accepted : checkWithStreamK checked.program plan output = true then
    return ⟨output, checkWith_sound ((checkWithStreamK_eq checked.program plan output).symm.trans accepted)⟩
  else throw .invalidStream

end IxCC.X86.StreamCompact
