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
  | .externBlob k => ⟨k.bytesList, []⟩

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

/-! ## Equivalence proof `encodeKWith = encodeWith` -/

private def Chunk.toK (c : Chunk) : ChunkK := ⟨c.bytes.data.toList, c.fixups.toList⟩

private theorem Chunk.toK_append (a b : Chunk) : (a.append b).toK = a.toK.append b.toK := by
  simp only [Chunk.append, ChunkK.append, Chunk.toK, ByteArray.toList_data_append,
    Array.toList_append, Array.toList_map, Encode.size_eq_length]

private theorem Chunk.toK_ofEncode (c : Encode.Chunk) :
    (Chunk.ofEncode c).toK = ChunkK.ofEncodeK c.toK := by
  simp [Chunk.ofEncode, ChunkK.ofEncodeK, Chunk.toK, Encode.Chunk.toK, Array.toList_map]

private theorem rel32Chunk_toK (o : Op) (target : FixupTarget) :
    (rel32Chunk o target).toK = rel32K o target := by
  simp [rel32Chunk, rel32K, Chunk.toK_ofEncode, Encode.rel32_toK]

private theorem rel8Chunk_toK (o : Op) (target : FixupTarget) :
    (rel8Chunk o target).toK = rel8K o target := by
  simp [rel8Chunk, rel8K, Chunk.toK, encodeOp, Encode.bytes, Encode.size_eq_length]

private theorem encodeTerminatorWith_toK (enc : BlockEnc) (t : Terminator) :
    (encodeTerminatorWith enc t).toK = encodeTerminatorKWith enc t := by
  cases t with
  | jump target =>
    unfold encodeTerminatorWith encodeTerminatorKWith
    cases enc.jmpFall
    · cases enc.jmpShort
      · simp [rel32Chunk_toK]
      · simp [rel8Chunk_toK]
    · rfl
  | tailCall target =>
    unfold encodeTerminatorWith encodeTerminatorKWith
    cases enc.jmpShort
    · simp [rel32Chunk_toK]
    · simp [rel8Chunk_toK]
  | ret =>
    simp [encodeTerminatorWith, encodeTerminatorKWith, Chunk.raw, Chunk.toK, encodeOp, Encode.bytes]
  | externBlob k => rfl
  | branch producer args condition ifTrue ifFalse reach =>
    cases reach <;> cases hj : enc.jccShort <;> cases hp : enc.jmpShort <;>
      simp only [encodeTerminatorWith, encodeTerminatorKWith, hj, hp, Bool.false_eq_true,
        ↓reduceIte, Chunk.toK_append, rel32Chunk_toK, rel8Chunk_toK] <;>
      rfl

private theorem appendRevBytes_eq : ∀ (xs acc : List UInt8), appendRevBytes xs acc = xs.reverse ++ acc
  | [], acc => rfl
  | b :: bs, acc => by simp [appendRevBytes, appendRevBytes_eq bs (b :: acc)]

private theorem prependShiftedFixups_eq (base : Nat) :
    ∀ (fs : List Encode.Fixup) (acc : List Fixup),
      prependShiftedFixups base fs acc =
        (fs.map fun f => { offset := base + f.offset, width := .rel32, target := f.target }).reverse ++ acc
  | [], acc => rfl
  | f :: fs, acc => by simp [prependShiftedFixups, prependShiftedFixups_eq base fs]

private theorem prependShiftedCompactFixups_eq (base : Nat) :
    ∀ (fs acc : List Fixup),
      prependShiftedCompactFixups base fs acc =
        (fs.map fun f => { f with offset := base + f.offset }).reverse ++ acc
  | [], acc => rfl
  | f :: fs, acc => by simp [prependShiftedCompactFixups, prependShiftedCompactFixups_eq base fs]

private theorem encodeInstrsKAux_eq :
    ∀ (ins : List Instr) (acc : Chunk),
      encodeInstrsKAux ins acc.bytes.data.toList.length acc.bytes.data.toList.reverse
        acc.fixups.toList.reverse =
      let res := ins.foldl (fun output instruction =>
        output.append (Chunk.ofEncode (encodeInstr instruction))) acc
      (res.bytes.data.toList.length, res.bytes.data.toList.reverse, res.fixups.toList.reverse)
  | [], acc => rfl
  | instr :: rest, acc => by
      simp only [encodeInstrsKAux, List.foldl_cons]
      have hbytes :
          appendRevBytes (encodeInstrK instr).bytes acc.bytes.data.toList.reverse =
            (acc.append (Chunk.ofEncode (encodeInstr instr))).bytes.data.toList.reverse := by
        rw [appendRevBytes_eq, ← Encode.encodeInstr_toK]
        simp only [Chunk.append, Chunk.ofEncode, Encode.Chunk.toK, ByteArray.toList_data_append,
          List.reverse_append]
      have hlen :
          acc.bytes.data.toList.length + (encodeInstrK instr).bytes.length =
            (acc.append (Chunk.ofEncode (encodeInstr instr))).bytes.data.toList.length := by
        rw [← Encode.encodeInstr_toK]
        simp only [Chunk.append, Chunk.ofEncode, Encode.Chunk.toK, ByteArray.toList_data_append,
          List.length_append]
      have hfix :
          prependShiftedFixups acc.bytes.data.toList.length (encodeInstrK instr).fixups
            acc.fixups.toList.reverse =
            (acc.append (Chunk.ofEncode (encodeInstr instr))).fixups.toList.reverse := by
        rw [prependShiftedFixups_eq, ← Encode.encodeInstr_toK]
        simp only [Chunk.append, Chunk.ofEncode, Encode.Chunk.toK, Encode.size_eq_length,
          Array.toList_append, Array.toList_map, List.map_map, Function.comp_def, List.reverse_append]
      rw [hlen, hbytes, hfix]
      exact encodeInstrsKAux_eq rest (acc.append (Chunk.ofEncode (encodeInstr instr)))

private theorem encodeBlockWith_toK (enc : BlockEnc) (block : Block) :
    (encodeBlockWith enc block).toK = encodeBlockKWith enc block := by
  unfold encodeBlockWith encodeBlockKWith
  dsimp only
  have hpadBytes : (Chunk.raw (nopPadBytes enc.padBefore)).bytes.data.toList = nopPadList enc.padBefore := rfl
  have hpadFix : (Chunk.raw (nopPadBytes enc.padBefore)).fixups.toList.reverse = [] := rfl
  simp only [appendRevBytes_eq, List.append_nil, prependShiftedCompactFixups_eq]
  rw [← Array.foldl_toList, ← hpadBytes, ← hpadFix, encodeInstrsKAux_eq]
  dsimp only
  rw [← encodeTerminatorWith_toK]
  simp only [Chunk.toK, Chunk.append, ByteArray.toList_data_append, Array.toList_append,
    Array.toList_map, Encode.size_eq_length, List.reverse_append, List.reverse_reverse]

private def FixupsOk : Nat → Nat → List Fixup → Prop
  | _, _, [] => True
  | pos, len, f :: fs =>
      match f.target with
      | .intrinsic _ => FixupsOk pos len fs
      | .block _ =>
          let w := match f.width with | .rel32 => 4 | .rel8 => 1
          pos ≤ f.offset ∧ f.offset + w ≤ len ∧ FixupsOk (f.offset + w) len fs

private theorem fixupsOk_mono {pos len len' : Nat} {fs : List Fixup}
    (h : FixupsOk pos len fs) (hle : len ≤ len') : FixupsOk pos len' fs := by
  induction fs generalizing pos with
  | nil => trivial
  | cons f fs ih =>
    cases ht : f.target with
    | intrinsic r =>
      simp only [FixupsOk, ht] at h ⊢
      exact ih h
    | block t =>
      simp only [FixupsOk, ht] at h ⊢
      exact ⟨h.1, Nat.le_trans h.2.1 hle, ih h.2.2⟩

private theorem fixupsOk_shift {pos len delta : Nat} {fs : List Fixup}
    (h : FixupsOk pos len fs) :
    FixupsOk (delta + pos) (delta + len) (fs.map fun f => { f with offset := delta + f.offset }) := by
  induction fs generalizing pos with
  | nil => trivial
  | cons f fs ih =>
    cases ht : f.target with
    | intrinsic r =>
      simp only [List.map_cons, FixupsOk, ht] at h ⊢
      exact ih h
    | block t =>
      simp only [List.map_cons, FixupsOk, ht] at h ⊢
      refine ⟨by omega, by omega, ?_⟩
      simpa [Nat.add_assoc] using ih h.2.2

private theorem fixupsOk_weaken_pos {pos pos' len : Nat} {fs : List Fixup}
    (hle : pos' ≤ pos) (h : FixupsOk pos len fs) : FixupsOk pos' len fs := by
  induction fs generalizing pos pos' with
  | nil => trivial
  | cons f fs ih =>
    cases ht : f.target with
    | intrinsic r =>
      simp only [FixupsOk, ht] at h ⊢
      exact ih hle h
    | block t =>
      simp only [FixupsOk, ht] at h ⊢
      exact ⟨Nat.le_trans hle h.1, h.2.1, h.2.2⟩

private theorem fixupsOk_append {pos mid len : Nat} {fs₁ fs₂ : List Fixup}
    (hpm : pos ≤ mid) (hml : mid ≤ len)
    (h1 : FixupsOk pos mid fs₁) (h2 : FixupsOk mid len fs₂) :
    FixupsOk pos len (fs₁ ++ fs₂) := by
  induction fs₁ generalizing pos with
  | nil => exact fixupsOk_weaken_pos hpm h2
  | cons f fs ih =>
    cases ht : f.target with
    | intrinsic r =>
      simp only [List.cons_append, FixupsOk, ht] at h1 ⊢
      exact ih hpm h1
    | block t =>
      simp only [List.cons_append, FixupsOk, ht] at h1 ⊢
      exact ⟨h1.1, Nat.le_trans h1.2.1 hml, ih h1.2.1 h1.2.2⟩

private theorem ChunkK.append_fixupsOk {a b : ChunkK}
    (ha : FixupsOk 0 a.bytes.length a.fixups) (hb : FixupsOk 0 b.bytes.length b.fixups) :
    FixupsOk 0 (a.append b).bytes.length (a.append b).fixups := by
  simp only [ChunkK.append, List.length_append]
  exact fixupsOk_append (Nat.zero_le _) (Nat.le_add_right _ _) ha
    (by simpa using fixupsOk_shift (delta := a.bytes.length) hb)

private theorem len_callRel32 : (encodeList Op.callRel32 [.imm 0]).length = 5 := by decide
private theorem len_jmpRel32 : (encodeList Op.jmpRel32 [.imm 0]).length = 5 := by decide
private theorem len_jmpRel8 : (encodeList Op.jmpRel8 [.imm 0]).length = 2 := by decide
private theorem len_jccRel32 (c : Condition) : (encodeList (Op.jccRel32 c) [.imm 0]).length = 6 := by
  cases c <;> decide
private theorem len_jccRel8 (c : Condition) : (encodeList (Op.jccRel8 c) [.imm 0]).length = 2 := by
  cases c <;> decide

private theorem rel32K_fixupsOk {o : Op} (hlen : 4 ≤ (encodeList o [.imm 0]).length)
    (target : FixupTarget) :
    FixupsOk 0 (rel32K o target).bytes.length (rel32K o target).fixups := by
  cases target with
  | intrinsic r => simp [rel32K, ChunkK.ofEncodeK, Encode.rel32K, FixupsOk]
  | block t =>
    simp only [rel32K, ChunkK.ofEncodeK, Encode.rel32K, List.map_cons, List.map_nil, FixupsOk]
    exact ⟨Nat.zero_le _, by omega, trivial⟩

private theorem rel8K_fixupsOk {o : Op} (hlen : 1 ≤ (encodeList o [.imm 0]).length)
    (target : FixupTarget) :
    FixupsOk 0 (rel8K o target).bytes.length (rel8K o target).fixups := by
  cases target with
  | intrinsic r => simp [rel8K, FixupsOk]
  | block t =>
    simp only [rel8K, FixupsOk]
    exact ⟨Nat.zero_le _, by omega, trivial⟩

private theorem encodeInstrK_fixupsOk (instr : Instr) :
    FixupsOk 0 (ChunkK.ofEncodeK (encodeInstrK instr)).bytes.length
      (ChunkK.ofEncodeK (encodeInstrK instr)).fixups := by
  cases instr with
  | op _ _ | fused _ _ _ _ | chain _ _ | unwind _ =>
    simp [encodeInstrK, ChunkK.ofEncodeK, FixupsOk]
  | call t =>
    exact rel32K_fixupsOk (by rw [len_callRel32]; omega) (.block t)
  | callRuntime r =>
    exact rel32K_fixupsOk (by rw [len_callRel32]; omega) (.intrinsic r)

private theorem encodeTerminatorKWith_fixupsOk (enc : BlockEnc) (t : Terminator) :
    FixupsOk 0 (encodeTerminatorKWith enc t).bytes.length (encodeTerminatorKWith enc t).fixups := by
  cases t with
  | jump target =>
    unfold encodeTerminatorKWith
    cases enc.jmpFall
    · cases enc.jmpShort
      · exact rel32K_fixupsOk (by rw [len_jmpRel32]; omega) (.block target)
      · exact rel8K_fixupsOk (by rw [len_jmpRel8]; omega) (.block target)
    · simp [FixupsOk]
  | tailCall target =>
    unfold encodeTerminatorKWith
    cases enc.jmpShort
    · exact rel32K_fixupsOk (by rw [len_jmpRel32]; omega) (.block target)
    · exact rel8K_fixupsOk (by rw [len_jmpRel8]; omega) (.block target)
  | ret => simp [encodeTerminatorKWith, FixupsOk]
  | externBlob _ => simp [encodeTerminatorKWith, FixupsOk]
  | branch producer args condition ifTrue ifFalse reach =>
    cases reach with
    | rel32 =>
      unfold encodeTerminatorKWith
      apply ChunkK.append_fixupsOk (by simp [FixupsOk])
      apply ChunkK.append_fixupsOk
      · cases enc.jccShort
        · exact rel32K_fixupsOk (by rw [len_jccRel32]; omega) (.block ifTrue)
        · exact rel8K_fixupsOk (by rw [len_jccRel8]; omega) (.block ifTrue)
      · cases enc.jmpShort
        · exact rel32K_fixupsOk (by rw [len_jmpRel32]; omega) (.block ifFalse)
        · exact rel8K_fixupsOk (by rw [len_jmpRel8]; omega) (.block ifFalse)
    | fall =>
      unfold encodeTerminatorKWith
      apply ChunkK.append_fixupsOk (by simp [FixupsOk])
      cases enc.jccShort
      · exact rel32K_fixupsOk (by rw [len_jccRel32]; omega) (.block ifTrue)
      · exact rel8K_fixupsOk (by rw [len_jccRel8]; omega) (.block ifTrue)

private theorem encodeBlockWith_fixupsOk (enc : BlockEnc) (block : Block) :
    FixupsOk 0 (encodeBlockWith enc block).toK.bytes.length (encodeBlockWith enc block).toK.fixups := by
  unfold encodeBlockWith
  dsimp only
  rw [Chunk.toK_append, encodeTerminatorWith_toK]
  apply ChunkK.append_fixupsOk _ (encodeTerminatorKWith_fixupsOk enc block.terminator)
  rw [← Array.foldl_toList]
  have hfold : ∀ (ins : List Instr) (acc : Chunk),
      FixupsOk 0 acc.toK.bytes.length acc.toK.fixups →
      FixupsOk 0
        (ins.foldl (fun output instruction => output.append (Chunk.ofEncode (encodeInstr instruction))) acc).toK.bytes.length
        (ins.foldl (fun output instruction => output.append (Chunk.ofEncode (encodeInstr instruction))) acc).toK.fixups := by
    intro ins
    induction ins with
    | nil => intro acc hacc; exact hacc
    | cons i rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      rw [Chunk.toK_append, Chunk.toK_ofEncode, Encode.encodeInstr_toK]
      exact ChunkK.append_fixupsOk hacc (encodeInstrK_fixupsOk i)
  exact hfold block.instructions.toList _ (by simp [Chunk.raw, Chunk.toK, FixupsOk])

private theorem planListForAux_eq (plan : EncodingPlan) :
    ∀ (start : Nat) (blocks : List Block) (accRev : List BlockEnc),
      planListForAux plan start blocks accRev =
        accRev.reverse ++ (List.range' start blocks.length).map plan.at
  | _, [], accRev => by simp [planListForAux]
  | start, _ :: rest, accRev => by
      simp [planListForAux, planListForAux_eq plan (start + 1) rest, List.range'_succ]

private theorem planListFor_eq (plan : EncodingPlan) (blocks : List Block) :
    planListFor plan 0 blocks = (List.range blocks.length).map plan.at := by
  simp [planListFor, planListForAux_eq, List.range_eq_range']

private theorem encodeChunksKAux_eq :
    ∀ (bs : List Block) (es : List BlockEnc) (accRev : List ChunkK),
      encodeChunksKAux bs es accRev =
        accRev.reverse ++ (bs.zip es).map fun (b, e) => encodeBlockKWith e b
  | [], _, accRev => by simp [encodeChunksKAux]
  | _ :: _, [], accRev => by simp [encodeChunksKAux]
  | b :: bs, e :: es, accRev => by
      simp [encodeChunksKAux, encodeChunksKAux_eq bs es]

private theorem layoutSlotsKAux_eq :
    ∀ (chunks : List ChunkK) (cursor : Nat) (accRev : List Nat),
      layoutSlotsKAux chunks cursor accRev =
        accRev.reverse ++ (chunks.foldl (fun (r : List Nat × Nat) c =>
          (r.1 ++ [r.2], r.2 + c.bytes.length)) ([], cursor)).1
  | [], _, accRev => by simp [layoutSlotsKAux]
  | c :: cs, cursor, accRev => by
      simp only [layoutSlotsKAux, List.foldl_cons, layoutSlotsKAux_eq cs (cursor + c.bytes.length)]
      have hshift : ∀ (l : List ChunkK) (pfx : List Nat) (cur : Nat),
          (l.foldl (fun (r : List Nat × Nat) c => (r.1 ++ [r.2], r.2 + c.bytes.length)) (pfx, cur)).1 =
            pfx ++ (l.foldl (fun (r : List Nat × Nat) c => (r.1 ++ [r.2], r.2 + c.bytes.length)) ([], cur)).1 := by
        intro l
        induction l with
        | nil => intro pfx cur; simp
        | cons x xs ih =>
          intro pfx cur
          simp only [List.foldl_cons, List.nil_append]
          rw [ih (pfx ++ [cur]), ih [cur], List.append_assoc]
      rw [List.nil_append, hshift cs [cursor]]
      simp

private theorem layoutSlots_toList (chunks : Array Chunk) :
    (layoutSlots chunks).toList = layoutSlotsK (chunks.toList.map Chunk.toK) 0 := by
  unfold layoutSlots layoutSlotsK
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, pure_bind]
  change (chunks.foldl (fun r c => (r.1.push r.2, r.2 + c.bytes.size)) (#[], 0)).1.toList = _
  rw [← Array.foldl_toList, layoutSlotsKAux_eq, List.reverse_nil, List.nil_append]
  suffices ∀ (cs : List Chunk) (offsets : Array Nat) (cursor : Nat),
      (cs.foldl (fun r c => (r.1.push r.2, r.2 + c.bytes.size)) (offsets, cursor)).1.toList =
        offsets.toList ++
          ((cs.map Chunk.toK).foldl (fun (r : List Nat × Nat) c =>
            (r.1 ++ [r.2], r.2 + c.bytes.length)) ([], cursor)).1 by
    simpa using this chunks.toList #[] 0
  intro cs
  induction cs with
  | nil => intro offsets cursor; simp
  | cons c cs ih =>
    intro offsets cursor
    simp only [List.foldl_cons, List.map_cons, ih, Array.toList_push, List.nil_append]
    have hshift : ∀ (l : List ChunkK) (pfx : List Nat) (cur : Nat),
        (l.foldl (fun (r : List Nat × Nat) c => (r.1 ++ [r.2], r.2 + c.bytes.length)) (pfx, cur)).1 =
          pfx ++ (l.foldl (fun (r : List Nat × Nat) c => (r.1 ++ [r.2], r.2 + c.bytes.length)) ([], cur)).1 := by
      intro l
      induction l with
      | nil => intro pfx cur; simp
      | cons x xs ih2 =>
        intro pfx cur
        simp only [List.foldl_cons, List.nil_append]
        rw [ih2 (pfx ++ [cur]), ih2 [cur], List.append_assoc]
    rw [hshift (cs.map Chunk.toK) [cursor]]
    simp only [Chunk.toK, Encode.size_eq_length, List.append_assoc, List.singleton_append]

private theorem layoutSlots_size (chunks : Array Chunk) :
    (layoutSlots chunks).size = chunks.size := by
  have h := congrArg List.length (layoutSlots_toList chunks)
  rw [Array.length_toList] at h
  rw [h]
  unfold layoutSlotsK
  suffices ∀ (cs : List ChunkK) (cur : Nat) (acc : List Nat),
      (layoutSlotsKAux cs cur acc).length = acc.length + cs.length by
    simpa using this (chunks.toList.map Chunk.toK) 0 []
  intro cs
  induction cs with
  | nil => intro _ acc; simp [layoutSlotsKAux]
  | cons c cs ih => intro cur acc; simp [layoutSlotsKAux, ih]; omega

private theorem blockStartsKAux_eq :
    ∀ (slots : List Nat) (encs : List BlockEnc) (accRev : List Nat),
      slots.length = encs.length →
      blockStartsKAux slots encs accRev =
        accRev.reverse ++ (slots.zip encs).map fun (s, e) => s + e.padBefore
  | [], [], accRev, _ => by simp [blockStartsKAux]
  | s :: slots, e :: encs, accRev, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [blockStartsKAux, blockStartsKAux_eq slots encs _ hlen]

private theorem concatenateChunks_toList (chunks : Array Chunk) :
    (concatenateChunks chunks).data.toList = (chunks.toList.map Chunk.toK).flatMap (·.bytes) := by
  unfold concatenateChunks
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Chunk) (acc : ByteArray),
      (l.foldl (fun output chunk => output ++ chunk.bytes) acc).data.toList =
        acc.data.toList ++ (l.map Chunk.toK).flatMap (·.bytes) by
    simpa using this chunks.toList ByteArray.empty
  intro l
  induction l with
  | nil => simp
  | cons c cs ih =>
    intro acc
    simp only [List.foldl_cons, ih, ByteArray.toList_data_append, List.map_cons,
      List.flatMap_cons, List.append_assoc, Chunk.toK]

private theorem locatedCompactFixups_toList (chunks : Array Chunk) (slotOffsets : Array Nat) :
    (locatedCompactFixups chunks slotOffsets).toList =
      (List.range chunks.size).flatMap fun i =>
        let base := slotOffsets[i]!
        chunks[i]!.fixups.toList.map fun f => { f with offset := base + f.offset } := by
  unfold locatedCompactFixups
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure]
  change ((List.range chunks.size).foldl (fun b a => Array.foldl
    (fun b f => b.push { f with offset := slotOffsets[a]! + f.offset }) b chunks[a]!.fixups) #[]).toList = _
  have hpush : ∀ (fs : List Fixup) (g : Fixup → Fixup) (acc : Array Fixup),
      (fs.foldl (fun s f => s.push (g f)) acc).toList = acc.toList ++ fs.map g := by
    intro fs g
    induction fs with
    | nil => intro acc; simp
    | cons f fs ih => intro acc; simp [List.foldl_cons]
  suffices ∀ (idxs : List Nat) (acc : Array Fixup),
      (idxs.foldl (fun b a => Array.foldl (fun b f => b.push { f with offset := slotOffsets[a]! + f.offset })
        b chunks[a]!.fixups) acc).toList =
        acc.toList ++ idxs.flatMap fun a =>
          chunks[a]!.fixups.toList.map fun f => { f with offset := slotOffsets[a]! + f.offset } by
    simpa using this (List.range chunks.size) #[]
  intro idxs
  induction idxs with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    rw [List.foldl_cons, ih, ← Array.foldl_toList, hpush]
    simp

private theorem splitAtRevK_spec :
    ∀ (n : Nat) (xs accRev : List UInt8),
      splitAtRevK n xs accRev = ((xs.take n).reverse ++ accRev, xs.drop n)
  | 0, xs, accRev => by simp [splitAtRevK]
  | _ + 1, [], accRev => by simp [splitAtRevK]
  | n + 1, x :: xs, accRev => by simp [splitAtRevK, splitAtRevK_spec n xs (x :: accRev)]

private theorem list_set_append_cons {α : Type} (pfx : List α) (x y : α) (sfx : List α) :
    (pfx ++ x :: sfx).set pfx.length y = pfx ++ y :: sfx := by
  induction pfx with
  | nil => rfl
  | cons a pfx ih => simp [ih]

private theorem patchSigned8_splice (text : ByteArray) (pfx tail : List UInt8) (b0 : UInt8)
    (value : Int) (htext : text.data.toList = pfx ++ b0 :: tail) :
    ∃ text', patchSigned8 text pfx.length value = .ok text' ∧
      text'.data.toList = pfx ++ signed8Byte value :: tail := by
  unfold patchSigned8
  have hsz : text.size = pfx.length + 1 + tail.length := by
    rw [Encode.size_eq_length, htext]; simp; omega
  have hle : pfx.length + 1 ≤ text.size := by omega
  simp only [hle, ↓reduceIte]
  refine ⟨text.set! pfx.length (signed8Byte value), rfl, ?_⟩
  cases text with
  | mk data =>
    simp only [ByteArray.set!, Array.toList_set!]
    simp only at htext
    rw [htext]
    exact list_set_append_cons pfx b0 (signed8Byte value) tail

private theorem signed32List_length (value : Int) : (Encode.signed32List value).length = 4 := by
  simp [Encode.signed32List, Encode.le]

private theorem patchSigned32_splice (text : ByteArray) (pfx tail : List UInt8)
    (b0 b1 b2 b3 : UInt8) (value : Int)
    (htext : text.data.toList = pfx ++ b0 :: b1 :: b2 :: b3 :: tail) :
    ∃ text', patchSigned32 text pfx.length value = .ok text' ∧
      text'.data.toList = pfx ++ Encode.signed32List value ++ tail := by
  have hle : pfx.length + 4 ≤ text.size := by
    rw [Encode.size_eq_length, htext]; simp
  have hpk := Encode.patchK_eq text pfx.length value
  unfold Encode.patchK at hpk
  rw [← Encode.size_eq_length] at hpk
  simp only [hle, ↓reduceIte] at hpk
  cases hp : patchSigned32 text pfx.length value with
  | error e => rw [hp] at hpk; cases hpk
  | ok text' =>
    rw [hp] at hpk
    simp only [Except.map, Except.ok.injEq] at hpk
    refine ⟨text', rfl, ?_⟩
    rw [hpk, htext]
    have hlen := signed32List_length value
    generalize Encode.signed32List value = ps at hlen ⊢
    rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Nat.add_zero]
      rw [list_set_append_cons pfx b0 p0]
      have h1 : pfx ++ p0 :: b1 :: b2 :: b3 :: tail = (pfx ++ [p0]) ++ b1 :: b2 :: b3 :: tail := by simp
      have hl1 : pfx.length + 1 = (pfx ++ [p0]).length := by simp
      rw [h1, hl1, list_set_append_cons]
      have h2 : (pfx ++ [p0]) ++ p1 :: b2 :: b3 :: tail = (pfx ++ [p0, p1]) ++ b2 :: b3 :: tail := by simp
      have hl2 : pfx.length + 2 = (pfx ++ [p0, p1]).length := by simp
      rw [h2, hl2, list_set_append_cons]
      have h3 : (pfx ++ [p0, p1]) ++ p2 :: b3 :: tail = (pfx ++ [p0, p1, p2]) ++ b3 :: tail := by simp
      have hl3 : pfx.length + 3 = (pfx ++ [p0, p1, p2]).length := by simp
      rw [h3, hl3, list_set_append_cons]
      simp
    · simp at hlen

private def resolveStep (blockOffsets : Array Nat) (fixup : Fixup)
    (st : ByteArray × Array Relocation) : Except Encode.Error (ForInStep (ByteArray × Array Relocation)) :=
  match fixup.target with
  | .intrinsic intrinsic =>
      .ok (.yield (st.1, st.2.push { offset := fixup.offset, symbol := intrinsicSymbol intrinsic }))
  | .block target =>
      match blockOffsets[target.toNat]? with
      | some targetOffset =>
        match fixup.width with
        | .rel32 =>
            let afterPatch := fixup.offset + 4
            let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned32 displacement then
              match patchSigned32 st.1 fixup.offset displacement with
              | .error e => .error e
              | .ok text' => .ok (.yield (text', st.2))
            else
              .error (Encode.Error.displacementOutOfRange afterPatch targetOffset)
        | .rel8 =>
            let afterPatch := fixup.offset + 1
            let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
            if fitsSigned8 displacement then
              match patchSigned8 st.1 fixup.offset displacement with
              | .error e => .error e
              | .ok text' => .ok (.yield (text', st.2))
            else
              .error (Encode.Error.displacementOutOfRange afterPatch targetOffset)
      | _ => .error (.missingBlock target)

private theorem forIn_resolveStep_append (blockOffsets : Array Nat) (xs ys : List Fixup)
    (st : ByteArray × Array Relocation) :
    forIn (m := Except Encode.Error) (xs ++ ys) st (resolveStep blockOffsets) =
      (forIn (m := Except Encode.Error) xs st (resolveStep blockOffsets)) >>= fun st' =>
        forIn (m := Except Encode.Error) ys st' (resolveStep blockOffsets) := by
  induction xs generalizing st with
  | nil => simp [bind, Except.bind, pure, Except.pure]
  | cons f fs ih =>
    simp only [List.cons_append, List.forIn_cons]
    have hstep : ∀ s, (∃ e, resolveStep blockOffsets f s = .error e) ∨
        (∃ s', resolveStep blockOffsets f s = .ok (.yield s')) := by
      intro s
      unfold resolveStep
      split
      · exact .inr ⟨_, rfl⟩
      · split
        · split
          · dsimp only
            split
            · split
              · exact .inl ⟨_, rfl⟩
              · exact .inr ⟨_, rfl⟩
            · exact .inl ⟨_, rfl⟩
          · dsimp only
            split
            · split
              · exact .inl ⟨_, rfl⟩
              · exact .inr ⟨_, rfl⟩
            · exact .inl ⟨_, rfl⟩
        · exact .inl ⟨_, rfl⟩
    rcases hstep st with ⟨e, he⟩ | ⟨st', hs⟩
    · simp [he, bind, Except.bind]
    · simp only [hs, bind, Except.bind]
      exact ih st'

private theorem patchChunkLinearK_eq (starts : Stream.OffsetTree) (blockOffsets : Array Nat)
    (hstarts : ∀ i, starts.get? i = blockOffsets[i]?) (base : Nat) (suffix : List UInt8) :
    ∀ (fixups : List Fixup) (pos : Nat) (bytes outRev : List UInt8)
      (relocsRev : List Relocation) (text : ByteArray) (relocs : Array Relocation),
      outRev.length = base + pos →
      text.data.toList = outRev.reverse ++ bytes ++ suffix →
      relocs.toList = relocsRev.reverse →
      FixupsOk pos (pos + bytes.length) fixups →
      match patchChunkLinearK starts base pos bytes fixups outRev relocsRev,
            forIn (m := Except Encode.Error) (fixups.map fun f => { f with offset := base + f.offset })
              (text, relocs) (resolveStep blockOffsets) with
      | .error e1, .error e2 => e1 = e2
      | .ok (outRev', relocsRev'), .ok (text', relocs') =>
          outRev'.length = base + pos + bytes.length ∧
          text'.data.toList = outRev'.reverse ++ suffix ∧
          relocs'.toList = relocsRev'.reverse
      | _, _ => False
  | [], pos, bytes, outRev, relocsRev, text, relocs, hlen, htext, hrel, _ => by
      simp only [patchChunkLinearK, List.map_nil, List.forIn_nil, pure, Except.pure,
        appendRevBytes_eq, List.length_append, List.length_reverse, List.reverse_append,
        List.reverse_reverse, hlen, htext]
      exact ⟨by omega, by simp, hrel⟩
  | fixup :: fixups, pos, bytes, outRev, relocsRev, text, relocs, hlen, htext, hrel, hok => by
      simp only [patchChunkLinearK, List.map_cons, List.forIn_cons]
      cases ht : fixup.target with
      | intrinsic intrinsic =>
        simp only [FixupsOk, ht] at hok
        simp only [resolveStep, bind, Except.bind]
        exact patchChunkLinearK_eq starts blockOffsets hstarts base suffix fixups pos bytes outRev
          ({ offset := base + fixup.offset, symbol := intrinsicSymbol intrinsic } :: relocsRev)
          text (relocs.push { offset := base + fixup.offset, symbol := intrinsicSymbol intrinsic })
          hlen htext (by simp [Array.toList_push, hrel]) hok
      | block target =>
        simp only [FixupsOk, ht] at hok
        simp only [resolveStep, hstarts target.toNat]
        cases hto : blockOffsets[target.toNat]? with
        | none => rfl
        | some targetOffset =>
          have hge : pos ≤ fixup.offset := hok.1
          have hnotlt : ¬ fixup.offset < pos := Nat.not_lt.mpr hge
          simp only [hnotlt, ↓reduceIte, splitAtRevK_spec]
          cases hw : fixup.width with
          | rel32 =>
            simp only [hw] at hok
            have hdroplen : 4 ≤ (bytes.drop (fixup.offset - pos)).length := by
              simp; omega
            rcases hdrop : bytes.drop (fixup.offset - pos) with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩⟩
            · simp [hdrop] at hdroplen
            · simp [hdrop] at hdroplen
            · simp [hdrop] at hdroplen
            · simp [hdrop] at hdroplen
            · dsimp only
              by_cases hfit : fitsSigned32 (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 4)) = true
              · simp only [hfit, ↓reduceIte]
                have hsplit : bytes = bytes.take (fixup.offset - pos) ++ b0 :: b1 :: b2 :: b3 :: tail := by
                  rw [← hdrop, List.take_append_drop]
                have hpfxLen : (outRev.reverse ++ bytes.take (fixup.offset - pos)).length = base + fixup.offset := by
                  simp [hlen]; omega
                have htext2 : text.data.toList =
                    (outRev.reverse ++ bytes.take (fixup.offset - pos)) ++ b0 :: b1 :: b2 :: b3 :: (tail ++ suffix) := by
                  have hrew : outRev.reverse ++ bytes ++ suffix =
                      outRev.reverse ++ (bytes.take (fixup.offset - pos) ++ b0 :: b1 :: b2 :: b3 :: tail) ++ suffix :=
                    congrArg (fun x => outRev.reverse ++ x ++ suffix) hsplit
                  rw [htext, hrew]
                  simp [List.append_assoc]
                obtain ⟨text', hpatch, htext'⟩ := patchSigned32_splice text
                  (outRev.reverse ++ bytes.take (fixup.offset - pos)) (tail ++ suffix) b0 b1 b2 b3
                  (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 4)) htext2
                rw [hpfxLen] at hpatch
                simp only [hpatch, bind, Except.bind]
                have htaillen : pos + bytes.length = (fixup.offset + 4) + tail.length := by
                  have := congrArg List.length hsplit
                  simp at this
                  omega
                have hres := patchChunkLinearK_eq starts blockOffsets hstarts base suffix fixups
                  (fixup.offset + 4) tail
                  (appendRevBytes (Encode.signed32List (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 4)))
                    ((bytes.take (fixup.offset - pos)).reverse ++ outRev))
                  relocsRev text' relocs
                  (by simp [appendRevBytes_eq, signed32List_length, hlen]; omega)
                  (by rw [htext']; simp [appendRevBytes_eq, List.append_assoc])
                  hrel (htaillen ▸ hok.2.2)
                cases h1 : patchChunkLinearK starts base (fixup.offset + 4) tail fixups
                    (appendRevBytes (Encode.signed32List (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 4)))
                      ((bytes.take (fixup.offset - pos)).reverse ++ outRev)) relocsRev <;>
                  cases h2 : forIn (m := Except Encode.Error)
                    (fixups.map fun f => { f with offset := base + f.offset })
                    (text', relocs) (resolveStep blockOffsets) <;>
                  simp only [h1, h2] at hres ⊢
                · exact hres
                · exact ⟨by omega, hres.2.1, hres.2.2⟩
              · simp only [hfit, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
          | rel8 =>
            simp only [hw] at hok
            have hdroplen : 1 ≤ (bytes.drop (fixup.offset - pos)).length := by
              simp; omega
            rcases hdrop : bytes.drop (fixup.offset - pos) with _ | ⟨b0, tail⟩
            · simp [hdrop] at hdroplen
            · dsimp only
              by_cases hfit : fitsSigned8 (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 1)) = true
              · simp only [hfit, ↓reduceIte]
                have hsplit : bytes = bytes.take (fixup.offset - pos) ++ b0 :: tail := by
                  rw [← hdrop, List.take_append_drop]
                have hpfxLen : (outRev.reverse ++ bytes.take (fixup.offset - pos)).length = base + fixup.offset := by
                  simp [hlen]; omega
                have htext2 : text.data.toList =
                    (outRev.reverse ++ bytes.take (fixup.offset - pos)) ++ b0 :: (tail ++ suffix) := by
                  have hrew : outRev.reverse ++ bytes ++ suffix =
                      outRev.reverse ++ (bytes.take (fixup.offset - pos) ++ b0 :: tail) ++ suffix :=
                    congrArg (fun x => outRev.reverse ++ x ++ suffix) hsplit
                  rw [htext, hrew]
                  simp [List.append_assoc]
                obtain ⟨text', hpatch, htext'⟩ := patchSigned8_splice text
                  (outRev.reverse ++ bytes.take (fixup.offset - pos)) (tail ++ suffix) b0
                  (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 1)) htext2
                rw [hpfxLen] at hpatch
                simp only [hpatch, bind, Except.bind]
                have htaillen : pos + bytes.length = (fixup.offset + 1) + tail.length := by
                  have := congrArg List.length hsplit
                  simp at this
                  omega
                have hres := patchChunkLinearK_eq starts blockOffsets hstarts base suffix fixups
                  (fixup.offset + 1) tail
                  (signed8Byte (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 1)) ::
                    ((bytes.take (fixup.offset - pos)).reverse ++ outRev))
                  relocsRev text' relocs
                  (by simp [hlen]; omega)
                  (by rw [htext']; simp [List.append_assoc])
                  hrel (htaillen ▸ hok.2.2)
                cases h1 : patchChunkLinearK starts base (fixup.offset + 1) tail fixups
                    (signed8Byte (Int.ofNat targetOffset - Int.ofNat (base + fixup.offset + 1)) ::
                      ((bytes.take (fixup.offset - pos)).reverse ++ outRev)) relocsRev <;>
                  cases h2 : forIn (m := Except Encode.Error)
                    (fixups.map fun f => { f with offset := base + f.offset })
                    (text', relocs) (resolveStep blockOffsets) <;>
                  simp only [h1, h2] at hres ⊢
                · exact hres
                · exact ⟨by omega, hres.2.1, hres.2.2⟩
              · simp only [hfit, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]

private def BasesMatch : List ChunkK → List Nat → Nat → Prop
  | [], [], _ => True
  | c :: cs, b :: bs, cur => b = cur ∧ BasesMatch cs bs (cur + c.bytes.length)
  | _, _, _ => False

private theorem basesMatch_layoutSlotsK (cs : List ChunkK) (cur : Nat) :
    BasesMatch cs (layoutSlotsK cs cur) cur := by
  unfold layoutSlotsK
  induction cs generalizing cur with
  | nil => simp [layoutSlotsKAux, BasesMatch]
  | cons c cs ih =>
    rw [layoutSlotsKAux_eq, List.reverse_nil, List.nil_append]
    simp only [List.foldl_cons, List.nil_append]
    have hshift : ∀ (l : List ChunkK) (pfx : List Nat) (k : Nat),
        (l.foldl (fun (r : List Nat × Nat) c => (r.1 ++ [r.2], r.2 + c.bytes.length)) (pfx, k)).1 =
          pfx ++ (l.foldl (fun (r : List Nat × Nat) c => (r.1 ++ [r.2], r.2 + c.bytes.length)) ([], k)).1 := by
      intro l
      induction l with
      | nil => intro pfx k; simp
      | cons x xs ih2 =>
        intro pfx k
        simp only [List.foldl_cons, List.nil_append]
        rw [ih2 (pfx ++ [k]), ih2 [k], List.append_assoc]
    rw [hshift cs [cur], List.singleton_append]
    refine ⟨rfl, ?_⟩
    have ih' := ih (cur + c.bytes.length)
    rw [layoutSlotsKAux_eq, List.reverse_nil, List.nil_append] at ih'
    exact ih'

private theorem resolveChunksKAux_eq (starts : Stream.OffsetTree) (blockOffsets : Array Nat)
    (hstarts : ∀ i, starts.get? i = blockOffsets[i]?) :
    ∀ (chunks : List ChunkK) (bases : List Nat) (outRev : List UInt8)
      (relocsRev : List Relocation) (text : ByteArray) (relocs : Array Relocation),
      BasesMatch chunks bases outRev.length →
      (∀ c ∈ chunks, FixupsOk 0 c.bytes.length c.fixups) →
      text.data.toList = outRev.reverse ++ chunks.flatMap (·.bytes) →
      relocs.toList = relocsRev.reverse →
      match resolveChunksKAux starts chunks bases outRev relocsRev,
            forIn (m := Except Encode.Error)
              ((chunks.zip bases).flatMap fun (c, base) =>
                c.fixups.map fun f => { f with offset := base + f.offset })
              (text, relocs) (resolveStep blockOffsets) with
      | .error e1, .error e2 => e1 = e2
      | .ok (textL, relocsL), .ok (text', relocs') =>
          text'.data.toList = textL ∧ relocs'.toList = relocsL
      | _, _ => False
  | [], [], outRev, relocsRev, text, relocs, _, _, htext, hrel => by
      simp [resolveChunksKAux, pure, Except.pure, htext, hrel]
  | _ :: _, [], _, _, _, _, hbm, _, _, _ => False.elim hbm
  | [], _ :: _, _, _, _, _, hbm, _, _, _ => False.elim hbm
  | c :: cs, b :: bs, outRev, relocsRev, text, relocs, hbm, hok, htext, hrel => by
      rcases hbm with ⟨rfl, hbm'⟩
      simp only [resolveChunksKAux, List.zip_cons_cons, List.flatMap_cons]
      rw [forIn_resolveStep_append]
      have hchunk := patchChunkLinearK_eq starts blockOffsets hstarts outRev.length
        (cs.flatMap (·.bytes)) c.fixups 0 c.bytes outRev relocsRev text relocs
        (by omega) (by simpa [List.flatMap_cons, List.append_assoc] using htext) hrel
        (by simpa using hok c (by simp))
      cases hp1 : patchChunkLinearK starts outRev.length 0 c.bytes c.fixups outRev relocsRev with
      | error e1 =>
        cases hp2 : forIn (m := Except Encode.Error)
            (c.fixups.map fun f => { f with offset := outRev.length + f.offset })
            (text, relocs) (resolveStep blockOffsets) with
        | error e2 =>
          simp only [hp1, hp2] at hchunk
          simpa [bind, Except.bind] using hchunk
        | ok _ =>
          simp [hp1, hp2] at hchunk
      | ok res1 =>
        rcases res1 with ⟨outRev', relocsRev'⟩
        cases hp2 : forIn (m := Except Encode.Error)
            (c.fixups.map fun f => { f with offset := outRev.length + f.offset })
            (text, relocs) (resolveStep blockOffsets) with
        | error e2 =>
          simp [hp1, hp2] at hchunk
        | ok res2 =>
          rcases res2 with ⟨text', relocs'⟩
          simp only [hp1, hp2] at hchunk
          simp only [bind, Except.bind]
          have hlen' : outRev'.length = outRev.length + c.bytes.length := by omega
          exact resolveChunksKAux_eq starts blockOffsets hstarts cs bs outRev' relocsRev'
            text' relocs' (hlen' ▸ hbm') (fun x hx => hok x (by simp [hx]))
            hchunk.2.1 hchunk.2.2

/-- The kernel-reducible list compact encoder produces the exact same result as `encodeWith`. -/
theorem encodeKWith_eq (checked : Checked) (plan : EncodingPlan) :
    encodeKWith checked plan = encodeWith checked plan := by
  unfold encodeKWith encodeWith
  dsimp only
  have hblocksLen : checked.program.blocks.toList.length = checked.program.blocks.size :=
    Array.length_toList
  have hencs : planListFor plan 0 checked.program.blocks.toList =
      (List.range checked.program.blocks.size).map plan.at := by
    rw [planListFor_eq, hblocksLen]
  rw [hencs]
  have hany : ((List.range checked.program.blocks.size).map plan.at).any (fun e => e.padBefore == 1) =
      (List.range checked.program.blocks.size).any (fun index => (plan.at index).padBefore == 1) := by
    simp [List.any_map, Function.comp_def]
  rw [hany]
  by_cases hbad : ((List.range checked.program.blocks.size).any fun index => (plan.at index).padBefore == 1) = true
  · simp [hbad, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    let chunksArr : Array Chunk := (List.range checked.program.blocks.size).toArray.map fun index =>
      encodeBlockWith (plan.at index) checked.program.blocks[index]!
    have hchunksSize : chunksArr.size = checked.program.blocks.size := by
      simp [chunksArr]
    have hchunksEq : encodeChunksKAux checked.program.blocks.toList
        ((List.range checked.program.blocks.size).map plan.at) [] =
        chunksArr.toList.map Chunk.toK := by
      rw [encodeChunksKAux_eq, List.reverse_nil, List.nil_append]
      apply List.ext_getElem
      · simp [chunksArr]
      · intro i hi1 hi2
        have hi : i < checked.program.blocks.size := by simp at hi1; omega
        simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList, List.getElem_range,
          chunksArr, Array.getElem_map, List.getElem_toArray, getElem!_def,
          Array.getElem?_eq_getElem hi, encodeBlockWith_toK]
    have hslotsEq : layoutSlotsK (chunksArr.toList.map Chunk.toK) 0 = (layoutSlots chunksArr).toList :=
      (layoutSlots_toList chunksArr).symm
    have hslotsLen : (layoutSlots chunksArr).size = checked.program.blocks.size := by
      rw [layoutSlots_size, hchunksSize]
    let blockOffsetsArr : Array Nat := (List.range checked.program.blocks.size).toArray.map fun index =>
      (layoutSlots chunksArr)[index]! + (plan.at index).padBefore
    have hboEq : blockStartsK (layoutSlotsK (chunksArr.toList.map Chunk.toK) 0)
        ((List.range checked.program.blocks.size).map plan.at) = blockOffsetsArr.toList := by
      rw [hslotsEq, blockStartsK, blockStartsKAux_eq _ _ [] (by simp [hslotsLen]),
        List.reverse_nil, List.nil_append]
      apply List.ext_getElem
      · simp [blockOffsetsArr, hslotsLen]
      · intro i hi1 hi2
        have hi : i < checked.program.blocks.size := by simp [blockOffsetsArr] at hi2; omega
        have hiS : i < (layoutSlots chunksArr).size := by omega
        simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList, List.getElem_range,
          blockOffsetsArr, Array.getElem_map, List.getElem_toArray, getElem!_def,
          Array.getElem?_eq_getElem hiS]
    rw [hchunksEq, hboEq]
    have hstarts : ∀ i, (Stream.OffsetTree.ofList blockOffsetsArr.toList).get? i = blockOffsetsArr[i]? := by
      intro i
      rw [Stream.OffsetTree.get?_ofList, Array.getElem?_toList]
    have hfixOk : ∀ c ∈ chunksArr.toList.map Chunk.toK, FixupsOk 0 c.bytes.length c.fixups := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨ch, hch, rfl⟩
      simp only [chunksArr, Array.toList_map, List.mem_map] at hch
      rcases hch with ⟨idx, _, rfl⟩
      exact encodeBlockWith_fixupsOk (plan.at idx) checked.program.blocks[idx]!
    have hlocEq : (locatedCompactFixups chunksArr (layoutSlots chunksArr)).toList =
        ((chunksArr.toList.map Chunk.toK).zip (layoutSlotsK (chunksArr.toList.map Chunk.toK) 0)).flatMap
          fun (c, base) => c.fixups.map fun f => { f with offset := base + f.offset } := by
      rw [locatedCompactFixups_toList, hslotsEq]
      have hzip : ((chunksArr.toList.map Chunk.toK).zip (layoutSlots chunksArr).toList) =
          (List.range chunksArr.size).map fun i => (chunksArr[i]!.toK, (layoutSlots chunksArr)[i]!) := by
        apply List.ext_getElem
        · simp [layoutSlots_size]
        · intro i hi1 hi2
          have hi : i < chunksArr.size := by simp at hi2; omega
          have hiS : i < (layoutSlots chunksArr).size := by rw [layoutSlots_size]; exact hi
          simp [getElem!_def, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiS]
      rw [hzip, List.flatMap_map]
      rfl
    have hres := resolveChunksKAux_eq (Stream.OffsetTree.ofList blockOffsetsArr.toList) blockOffsetsArr
      hstarts (chunksArr.toList.map Chunk.toK) (layoutSlotsK (chunksArr.toList.map Chunk.toK) 0)
      [] [] (concatenateChunks chunksArr) #[]
      (basesMatch_layoutSlotsK _ 0) hfixOk
      (by simp [concatenateChunks_toList]) rfl
    rw [← hlocEq] at hres
    simp only [throw, throwThe, MonadExceptOf.throw]
    have hforInEq : ∀ (xs : List Fixup) (init : ByteArray × Array Relocation)
        (f g : Fixup → ByteArray × Array Relocation →
          Except Encode.Error (ForInStep (ByteArray × Array Relocation))),
        (∀ fx st, f fx st = g fx st) →
        forIn (m := Except Encode.Error) xs init f = forIn (m := Except Encode.Error) xs init g := by
      intro xs init f g hfg
      rw [funext fun fx => funext fun st => hfg fx st]
    rw [← Array.forIn_toList, hforInEq _ _ _ (resolveStep blockOffsetsArr) (by
      intro fx st
      unfold resolveStep
      dsimp only [blockOffsetsArr, chunksArr]
      cases fx.target with
      | intrinsic _ => rfl
      | block t =>
        dsimp only
        cases hbo : (Array.map (fun index =>
            (layoutSlots (Array.map (fun index => encodeBlockWith (plan.at index) checked.program.blocks[index]!)
              (List.range checked.program.blocks.size).toArray))[index]! + (plan.at index).padBefore)
          (List.range checked.program.blocks.size).toArray)[t.toNat]? with
        | none => rfl
        | some toff =>
          cases fx.width with
          | rel32 =>
            dsimp only
            split
            · cases patchSigned32 st.1 fx.offset (Int.ofNat toff - Int.ofNat (fx.offset + 4)) <;> rfl
            · rfl
          | rel8 =>
            dsimp only
            split
            · cases patchSigned8 st.1 fx.offset (Int.ofNat toff - Int.ofNat (fx.offset + 1)) <;> rfl
            · rfl)]
    cases h1 : resolveChunksKAux (Stream.OffsetTree.ofList blockOffsetsArr.toList)
        (chunksArr.toList.map Chunk.toK) (layoutSlotsK (chunksArr.toList.map Chunk.toK) 0) [] [] with
    | error e1 =>
      cases h2 : forIn (m := Except Encode.Error)
          (locatedCompactFixups chunksArr (layoutSlots chunksArr)).toList
          (concatenateChunks chunksArr, (#[] : Array Relocation))
          (resolveStep blockOffsetsArr) with
      | error e2 =>
        simp only [h1, h2] at hres
        rw [hres]
      | ok _ => simp [h1, h2] at hres
    | ok res1 =>
      rcases res1 with ⟨textL, relocsL⟩
      cases h2 : forIn (m := Except Encode.Error)
          (locatedCompactFixups chunksArr (layoutSlots chunksArr)).toList
          (concatenateChunks chunksArr, (#[] : Array Relocation))
          (resolveStep blockOffsetsArr) with
      | error e2 => simp [h1, h2] at hres
      | ok res2 =>
        rcases res2 with ⟨text', relocs'⟩
        simp only [h1, h2] at hres
        simp only [Output.ofLists, Except.ok.injEq]
        rcases hres with ⟨ht, hr⟩
        cases text' with
        | mk td =>
          cases td with
          | mk tl =>
            cases relocs' with
            | mk rl =>
              dsimp only at ht hr
              subst ht hr
              rfl

/-- Compiled code runs the `ByteArray`-backed `encodeWith` in place of `encodeKWith`. -/
@[csimp] theorem encodeKWith_csimp : @encodeKWith = @encodeWith :=
  funext fun checked => funext fun plan => encodeKWith_eq checked plan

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
  | .externBlob k => bytesMatchRestK rest k.bytesList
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
  | externBlob k => exact bytesMatchRestK_eq text offset k.bytesList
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

/-- Compiled code runs the `ByteArray`- and `Array`-backed `checkWithIndexed` in place of
`checkWithStreamK`. -/
@[csimp] theorem checkWithStreamK_csimp : @checkWithStreamK = @checkWithIndexed := by
  funext program plan output externals
  exact (checkWithStreamK_eq program plan output externals).trans
    (checkWithIndexed_eq program plan output externals).symm

/-- Kernel-evaluable compact encoder + certified stream validation via `checkWithStreamK`
and `checkWith_sound`. -/
def encodeKWith (checked : Checked) (plan : EncodingPlan) :
    Except Stream.Error (Certified checked plan) := do
  let output ← (EncodeCompact.encodeKWith checked plan).mapError Stream.Error.encoder
  if accepted : checkWithStreamK checked.program plan output = true then
    return ⟨output, checkWith_sound ((checkWithStreamK_eq checked.program plan output).symm.trans accepted)⟩
  else throw .invalidStream

end IxCC.X86.StreamCompact
