import IxCC.X86.StreamRun
import IxCC.X86.StreamTrace
import IxCC.X86.StreamK

/-!
# Direct Soundness of the Raw x86-64 Encoder (`IxCC.X86.Encode.encode`)

`IxCC.X86.Stream.encode` discharges stream soundness by post-hoc translation
validation (`Stream.checkIndexed`), leaving direct callers of the raw encoder
`IxCC.X86.Encode.encode` without an unconditional whole-stream certificate
(`x86-v0-e0-encoder`).

This module closes that gap directly by proving whole-stream decode-after-encode
soundness and `Stream.Valid` refinement for raw `IxCC.X86.Encode.encode` (and
`Encode.encodeK`, `Program.encode`):

1. **Unconditional structural and decode soundness** (no premises beyond
   `Encode.encode checked = .ok output`):
   - `encode_textLength`: `output.text.size = Stream.textSize checked.program`
   - `encode_offsets`: `output.blockOffsets = Stream.blockOffsets checked.program`
   - `encode_relocations`: `output.relocations = Stream.expectedRelocations checked.program`
   - `encode_instructionMatches`: every instruction at its canonical byte offset
     decodes back to the exact operation (with resolved rel32 targets for direct
     calls, zero placeholder for runtime calls, and multi-row decoding for
     `fused` and `chain`)
   - `encode_terminatorMatches`: every terminator at its canonical byte offset
     decodes back to the exact operation(s) and resolved rel32 targets (for
     `.fall` branches, when the false edge targets `blockIndex + 1`).
2. **Whole-stream `Stream.Valid` certificate** (`encode_valid`, `encodeK_valid`,
   `Program.encode_valid`): under `FallValid checked.program` and
   `Stream.textSize checked.program < UInt64.size`, raw `Encode.encode`
   produces a `Stream.Valid` output unconditionally. Both hypotheses are exact:
   `Checked` does not constrain `Reach.fall` targets to `blockIndex + 1`, and a
   branch-free `Checked` program with `< 2^32` blocks of `< 2^32` instructions
   can exceed `2^64` bytes.
3. **Validator completeness & `Stream.encode` agreement** (`encode_check_true`,
   `encode_checkIndexed_true`, `stream_encode_of_raw`): `Stream.check`,
   `Stream.checkIndexed`, and `Stream.encode` always accept raw `Encode.encode`
   output under `FallValid` and `textSize < UInt64.size`.
4. **Byte-level execution soundness** (`encode_linear_step`,
   `encode_run_to_return`, `encode_run_with_calls`): direct simulation of typed
   `X86` runs by `ByteEval` on raw `Encode.encode` output without re-validation.
-/

namespace IxCC.X86.Encode

open IxCC.X86

/-! ## Fall-through layout validity -/

/-- Every `Reach.fall` branch's false edge targets the immediately following block. -/
def FallValid (program : Program) : Prop :=
  ∀ (blockIndex : Nat) (block : Block), program.blocks[blockIndex]? = some block →
    ∀ producer args condition yes no,
      block.terminator = .branch producer args condition yes no .fall →
        no.toNat = blockIndex + 1

/-- No branch terminator uses `Reach.fall` (every branch emits explicit `rel32`). -/
def NoFall (program : Program) : Prop :=
  ∀ (blockIndex : Nat) (block : Block), program.blocks[blockIndex]? = some block →
    ∀ producer args condition yes no reach,
      block.terminator = .branch producer args condition yes no reach →
        reach = .rel32

theorem NoFall.fallValid {program : Program} (h : NoFall program) : FallValid program := by
  intro bi block hblk p a c y n hterm
  have hrel := h bi block hblk p a c y n .fall hterm
  cases hrel

/-- Decidable check for `FallValid`. -/
def fallValid (program : Program) : Bool :=
  (List.range program.blocks.size).all fun bi =>
    match program.blocks[bi]? with
    | none => false
    | some block =>
      match block.terminator with
      | .branch _ _ _ _ no .fall => no.toNat == bi + 1
      | _ => true

theorem fallValid_sound {program : Program} (h : fallValid program = true) : FallValid program := by
  intro bi block hblk p a c y n hterm
  have hlt : bi < program.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hcell := List.all_eq_true.mp h bi (List.mem_range.mpr hlt)
  simpa [hblk, hterm] using hcell

/-! ## List-chunk fixup structure and spacing -/

/-- Shift every fixup offset in a list by `base`. -/
def shiftFixups (base : Nat) (fixups : List Fixup) : List Fixup :=
  fixups.map fun f => { f with offset := base + f.offset }

/-- Collect all fixups of a sequence of chunks, placed at consecutive byte offsets starting at `base`. -/
def concatFixups : Nat → List ChunkK → List Fixup
  | _, [] => []
  | base, c :: cs => shiftFixups base c.fixups ++ concatFixups (base + c.bytes.length) cs

/-- `FixupsSpaced lo fs hi` holds when every 4-byte fixup range `[f.offset, f.offset + 4)`
in `fs` lies inside `[lo, hi)` and appears in strictly non-overlapping ascending order. -/
def FixupsSpaced : Nat → List Fixup → Nat → Prop
  | lo, [], hi => lo ≤ hi
  | lo, f :: fs, hi => lo ≤ f.offset ∧ FixupsSpaced (f.offset + 4) fs hi

/-- The runtime relocations emitted by a list of fixups, in order. -/
def intrinsicRelocations (fixups : List Fixup) : List Relocation :=
  fixups.filterMap fun f =>
    match f.target with
    | .intrinsic i => some { offset := f.offset, symbol := intrinsicSymbol i }
    | .block _ => none

private theorem shiftFixups_nil (base : Nat) : shiftFixups base [] = [] := rfl

private theorem shiftFixups_cons (base : Nat) (f : Fixup) (fs : List Fixup) :
    shiftFixups base (f :: fs) = { f with offset := base + f.offset } :: shiftFixups base fs := rfl

private theorem shiftFixups_append (base : Nat) (fs1 fs2 : List Fixup) :
    shiftFixups base (fs1 ++ fs2) = shiftFixups base fs1 ++ shiftFixups base fs2 := by
  simp [shiftFixups]

private theorem shiftFixups_shiftFixups (a b : Nat) (fs : List Fixup) :
    shiftFixups a (shiftFixups b fs) = shiftFixups (a + b) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [shiftFixups_cons, ih, Nat.add_assoc]

private theorem FixupsSpaced.le {lo hi : Nat} {fs : List Fixup} (h : FixupsSpaced lo fs hi) :
    lo ≤ hi := by
  induction fs generalizing lo with
  | nil => exact h
  | cons f fs ih =>
      have h1 := h.1
      have h2 := ih h.2
      omega

private theorem FixupsSpaced.mono {lo lo' hi hi' : Nat} {fs : List Fixup}
    (h : FixupsSpaced lo fs hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    FixupsSpaced lo' fs hi' := by
  induction fs generalizing lo lo' with
  | nil => exact Nat.le_trans hlo (Nat.le_trans h hhi)
  | cons f fs ih => exact ⟨Nat.le_trans hlo h.1, ih h.2 (Nat.le_refl _)⟩

private theorem FixupsSpaced.shift (base : Nat) {lo hi : Nat} {fs : List Fixup}
    (h : FixupsSpaced lo fs hi) :
    FixupsSpaced (base + lo) (shiftFixups base fs) (base + hi) := by
  induction fs generalizing lo with
  | nil =>
      exact Nat.add_le_add_left h base
  | cons f fs ih =>
      refine ⟨Nat.add_le_add_left h.1 base, ?_⟩
      have htail := ih h.2
      have hadd : base + f.offset + 4 = base + (f.offset + 4) := by omega
      rwa [hadd]

private theorem FixupsSpaced.append {lo mid hi : Nat} {fs1 fs2 : List Fixup}
    (h1 : FixupsSpaced lo fs1 mid) (h2 : FixupsSpaced mid fs2 hi) :
    FixupsSpaced lo (fs1 ++ fs2) hi := by
  induction fs1 generalizing lo with
  | nil => exact h2.mono h1 (Nat.le_refl _)
  | cons f fs1 ih => exact ⟨h1.1, ih h1.2⟩

private theorem flatMap_bytes_length (cs : List ChunkK) :
    (cs.flatMap (·.bytes)).length = (cs.map (·.bytes.length)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem concatFixups_append (base : Nat) (cs1 cs2 : List ChunkK) :
    concatFixups base (cs1 ++ cs2) =
      concatFixups base cs1 ++ concatFixups (base + (cs1.flatMap (·.bytes)).length) cs2 := by
  induction cs1 generalizing base with
  | nil => simp [concatFixups]
  | cons c cs1 ih =>
      simp only [List.cons_append, concatFixups, List.flatMap_cons, List.length_append,
        List.append_assoc, ih, Nat.add_assoc]

private theorem shiftFixups_concatFixups (a b : Nat) (cs : List ChunkK) :
    shiftFixups a (concatFixups b cs) = concatFixups (a + b) cs := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
      simp only [concatFixups, shiftFixups_append, shiftFixups_shiftFixups, ih, Nat.add_assoc]

private theorem concatFixups_spaced (base : Nat) (cs : List ChunkK)
    (h : ∀ c ∈ cs, FixupsSpaced 0 c.fixups c.bytes.length) :
    FixupsSpaced base (concatFixups base cs) (base + (cs.flatMap (·.bytes)).length) := by
  induction cs generalizing base with
  | nil =>
      simp [concatFixups, FixupsSpaced]
  | cons c cs ih =>
      simp only [concatFixups, List.flatMap_cons, List.length_append]
      have hc := (h c List.mem_cons_self).shift base
      simp only [Nat.add_zero] at hc
      have hcs := ih (base + c.bytes.length) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [Nat.add_assoc] at hcs
      exact hc.append hcs

private theorem foldl_chunkK_append (cs : List ChunkK) (acc : ChunkK) :
    (cs.foldl ChunkK.append acc).bytes = acc.bytes ++ cs.flatMap (·.bytes) ∧
      (cs.foldl ChunkK.append acc).fixups = acc.fixups ++ concatFixups acc.bytes.length cs := by
  induction cs generalizing acc with
  | nil => simp [concatFixups]
  | cons c cs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, concatFixups]
      obtain ⟨hb, hf⟩ := ih (acc.append c)
      refine ⟨?_, ?_⟩
      · rw [hb]
        simp [ChunkK.append, List.append_assoc]
      · rw [hf]
        simp [ChunkK.append, shiftFixups, List.append_assoc]

private theorem layoutK_length (cs : List ChunkK) (base : Nat) :
    (layoutK cs base).length = cs.length := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih => simp [layoutK, ih]

private theorem layoutK_getElem? (cs : List ChunkK) (base i : Nat) :
    (layoutK cs base)[i]? =
      if i < cs.length then some (base + Stream.prefixSize (cs.map (·.bytes.length)) i) else none := by
  induction cs generalizing base i with
  | nil => simp [layoutK]
  | cons c cs ih =>
      cases i with
      | zero => simp [layoutK, Stream.prefix_zero]
      | succ i =>
          simp only [layoutK, List.getElem?_cons_succ, List.length_cons, Nat.succ_lt_succ_iff,
            List.map_cons, ih]
          split
          · congr 1
            simp only [Stream.prefixSize, List.take_succ_cons, List.sum_cons]
            omega
          · rfl

private theorem locatedFixupsK_eq_concatFixups (cs : List ChunkK) (base : Nat) :
    locatedFixupsK cs (layoutK cs base) = concatFixups base cs := by
  induction cs generalizing base with
  | nil => simp [locatedFixupsK, concatFixups]
  | cons c cs ih =>
      unfold locatedFixupsK
      simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        layoutK, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, concatFixups]
      congr 1
      simpa [locatedFixupsK] using ih (base + c.bytes.length)

/-! ## Concrete control-row bytes, lengths, and fixup spacing -/

private theorem encodeList_callRel32_zero :
    encodeList Op.callRel32 [.imm 0] = [0xe8, 0, 0, 0, 0] := by decide

private theorem encodeList_jmpRel32_zero :
    encodeList Op.jmpRel32 [.imm 0] = [0xe9, 0, 0, 0, 0] := by decide

private theorem encodeList_retZO :
    encodeList Op.retZO [] = [0xc3] := by decide

private theorem encodeList_jccRel32_zero (condition : Condition) :
    encodeList (Op.jccRel32 condition) [.imm 0] = [0x0f, nearOpcode condition, 0, 0, 0, 0] := by
  cases condition <;> decide

private theorem encodeInstrK_bytes_length (instruction : Instr) :
    (encodeInstrK instruction).bytes.length = Stream.instructionSize instruction := by
  rw [← encodeInstr_toK]
  rfl

private theorem encodeTerminatorK_bytes_length (terminator : Terminator) :
    (encodeTerminatorK terminator).bytes.length = Stream.terminatorSize terminator := by
  cases terminator with
  | jump target | tailCall target =>
      simp [encodeTerminatorK, rel32K, encodeList_jmpRel32_zero, Stream.terminatorSize]
  | ret =>
      simp [encodeTerminatorK, encodeList_retZO, Stream.terminatorSize]
  | externBlob k =>
      simp [encodeTerminatorK, Stream.terminatorSize, ExternBlob.size]
  | branch producer args condition yes no reach =>
      cases reach with
      | rel32 =>
          simp [encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
            encodeList_jmpRel32_zero, Stream.terminatorSize, encodeOp]
      | fall =>
          simp [encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
            Stream.terminatorSize, encodeOp]

private theorem encodeInstrK_spaced (instruction : Instr) :
    FixupsSpaced 0 (encodeInstrK instruction).fixups (encodeInstrK instruction).bytes.length := by
  cases instruction with
  | op _ _ | fused _ _ _ _ | chain _ _ | unwind _ =>
      simp [encodeInstrK, FixupsSpaced]
  | call _ | callRuntime _ =>
      simp [encodeInstrK, rel32K, encodeList_callRel32_zero, FixupsSpaced]

private theorem encodeTerminatorK_spaced (terminator : Terminator) :
    FixupsSpaced 0 (encodeTerminatorK terminator).fixups (encodeTerminatorK terminator).bytes.length := by
  cases terminator with
  | jump _ | tailCall _ =>
      simp [encodeTerminatorK, rel32K, encodeList_jmpRel32_zero, FixupsSpaced]
  | ret =>
      simp [encodeTerminatorK, encodeList_retZO, FixupsSpaced]
  | externBlob _ =>
      simp [encodeTerminatorK, FixupsSpaced]
  | branch producer args condition yes no reach =>
      cases reach with
      | rel32 =>
          simp only [encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
            encodeList_jmpRel32_zero, List.length_cons, List.length_nil, List.length_append,
            List.nil_append, List.map_cons, List.map_nil, List.cons_append, FixupsSpaced]
          omega
      | fall =>
          simp only [encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
            List.length_cons, List.length_nil, List.length_append, List.nil_append,
            List.map_cons, List.map_nil, FixupsSpaced]
          omega

private theorem encodeBlockK_decomp (block : Block) :
    (encodeBlockK block).bytes =
        (block.instructions.toList.map encodeInstrK).flatMap (·.bytes) ++
          (encodeTerminatorK block.terminator).bytes ∧
      (encodeBlockK block).fixups =
        concatFixups 0 (block.instructions.toList.map encodeInstrK) ++
          shiftFixups (Stream.instructionOffset block block.instructions.size)
            (encodeTerminatorK block.terminator).fixups := by
  unfold encodeBlockK
  have hmap :
      block.instructions.toList.foldl (fun (output : ChunkK) instruction => output.append (encodeInstrK instruction)) {} =
        (block.instructions.toList.map encodeInstrK).foldl ChunkK.append {} := by
    rw [List.foldl_map]
  rw [hmap]
  obtain ⟨hb, hf⟩ := foldl_chunkK_append (block.instructions.toList.map encodeInstrK) {}
  have hlen : ((block.instructions.toList.map encodeInstrK).flatMap (·.bytes)).length =
      Stream.instructionOffset block block.instructions.size := by
    rw [flatMap_bytes_length, List.map_map, Stream.instructionOffset_end, Stream.instructionSizes]
    congr 1
    apply List.map_congr_left
    intro i _
    exact encodeInstrK_bytes_length i
  constructor
  · simp [ChunkK.append, hb]
  · simp [ChunkK.append, hb, hf, hlen, shiftFixups]

private theorem encodeBlockK_bytes_length (block : Block) :
    (encodeBlockK block).bytes.length = Stream.blockSize block := by
  rw [(encodeBlockK_decomp block).1, List.length_append, flatMap_bytes_length, List.map_map,
    encodeTerminatorK_bytes_length, Stream.blockSize, Stream.instructionSizes]
  congr 2
  apply List.map_congr_left
  intro i _
  exact encodeInstrK_bytes_length i

private theorem encodeBlockK_spaced (block : Block) :
    FixupsSpaced 0 (encodeBlockK block).fixups (encodeBlockK block).bytes.length := by
  obtain ⟨hb, hf⟩ := encodeBlockK_decomp block
  rw [hf, encodeBlockK_bytes_length]
  have hlen : ((block.instructions.toList.map encodeInstrK).flatMap (·.bytes)).length =
      Stream.instructionOffset block block.instructions.size := by
    rw [flatMap_bytes_length, List.map_map, Stream.instructionOffset_end, Stream.instructionSizes]
    congr 1
    apply List.map_congr_left
    intro i _
    exact encodeInstrK_bytes_length i
  have h1 : FixupsSpaced 0 (concatFixups 0 (block.instructions.toList.map encodeInstrK))
      (Stream.instructionOffset block block.instructions.size) := by
    have := concatFixups_spaced 0 (block.instructions.toList.map encodeInstrK) (by
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact encodeInstrK_spaced i)
    simpa [hlen] using this
  have h2 := (encodeTerminatorK_spaced block.terminator).shift
    (Stream.instructionOffset block block.instructions.size)
  rw [Nat.add_zero, encodeTerminatorK_bytes_length] at h2
  rw [Stream.blockSize, ← Stream.instructionOffset_end]
  exact h1.append h2

/-! ## `patchK` and `resolveK` byte-level laws -/

private theorem signed32List_length (value : Int) : (signed32List value).length = 4 := by
  simp [signed32List, le, leNat]

private theorem patchK_facts {text text' : List UInt8} {off : Nat} {val : Int}
    (h : patchK text off val = .ok text') :
    off + 4 ≤ text.length ∧
      text'.length = text.length ∧
      (∀ p, (p < off ∨ off + 4 ≤ p) → text'[p]? = text[p]?) ∧
      (∀ k, k < 4 → text'[off + k]? = (signed32List val)[k]?) := by
  unfold patchK at h
  split at h
  · rename_i hle
    have heq := Except.ok.inj h
    subst text'
    have hfold : (List.range 4).foldl (fun output index =>
        output.set (off + index) ((signed32List val)[index]?.getD 0)) text =
        (((text.set (off + 0) ((signed32List val)[0]?.getD 0)).set
          (off + 1) ((signed32List val)[1]?.getD 0)).set
          (off + 2) ((signed32List val)[2]?.getD 0)).set
          (off + 3) ((signed32List val)[3]?.getD 0) := rfl
    rw [hfold]
    refine ⟨hle, by simp, ?_, ?_⟩
    · intro p hp
      have h0 : off ≠ p := by omega
      have h1 : off + 1 ≠ p := by omega
      have h2 : off + 2 ≠ p := by omega
      have h3 : off + 3 ≠ p := by omega
      simp [List.getElem?_set_ne h3, List.getElem?_set_ne h2, List.getElem?_set_ne h1,
        List.getElem?_set_ne h0]
    · intro k hk
      have hslen := signed32List_length val
      have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hkcases with rfl | rfl | rfl | rfl
      · simp only [Nat.add_zero]
        rw [List.getElem?_set_ne (show off + 3 ≠ off by omega),
          List.getElem?_set_ne (show off + 2 ≠ off by omega),
          List.getElem?_set_ne (show off + 1 ≠ off by omega),
          List.getElem?_set_self (by omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [List.getElem?_set_ne (show off + 3 ≠ off + 1 by omega),
          List.getElem?_set_ne (show off + 2 ≠ off + 1 by omega),
          List.getElem?_set_self (by simp; omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [List.getElem?_set_ne (show off + 3 ≠ off + 2 by omega),
          List.getElem?_set_self (by simp; omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [List.getElem?_set_self (by simp; omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
  · cases h

private theorem resolveK_length {offsets : List Nat} {fs : List Fixup}
    {text0 text : List UInt8} {rels0 rels : List Relocation}
    (h : resolveK offsets fs text0 rels0 = .ok (text, rels)) :
    text.length = text0.length := by
  induction fs generalizing text0 rels0 with
  | nil =>
      cases h
      rfl
  | cons f fs ih =>
      unfold resolveK at h
      cases ht : f.target with
      | intrinsic i =>
          simp only [ht] at h
          exact ih h
      | block target =>
          simp only [ht] at h
          cases ho : offsets[target.toNat]? with
          | none => simp [ho] at h
          | some targetOffset =>
              simp only [ho] at h
              split at h
              · split at h
                · rename_i text1 hp
                  exact (ih h).trans (patchK_facts hp).2.1
                · cases h
              · cases h

private theorem resolveK_relocations {offsets : List Nat} {fs : List Fixup}
    {text0 text : List UInt8} {rels0 rels : List Relocation}
    (h : resolveK offsets fs text0 rels0 = .ok (text, rels)) :
    rels = rels0 ++ intrinsicRelocations fs := by
  induction fs generalizing text0 rels0 with
  | nil =>
      cases h
      simp [intrinsicRelocations]
  | cons f fs ih =>
      unfold resolveK at h
      cases ht : f.target with
      | intrinsic i =>
          simp only [ht] at h
          rw [ih h]
          simp [intrinsicRelocations, ht, List.append_assoc]
      | block target =>
          simp only [ht] at h
          cases ho : offsets[target.toNat]? with
          | none => simp [ho] at h
          | some targetOffset =>
              simp only [ho] at h
              split at h
              · split at h
                · rw [ih h]
                  simp [intrinsicRelocations, ht]
                · cases h
              · cases h

private theorem resolveK_append {offsets : List Nat} {fs1 fs2 : List Fixup}
    {text0 text : List UInt8} {rels0 rels : List Relocation}
    (h : resolveK offsets (fs1 ++ fs2) text0 rels0 = .ok (text, rels)) :
    ∃ text1 rels1,
      resolveK offsets fs1 text0 rels0 = .ok (text1, rels1) ∧
      resolveK offsets fs2 text1 rels1 = .ok (text, rels) := by
  induction fs1 generalizing text0 rels0 with
  | nil =>
      exact ⟨text0, rels0, rfl, h⟩
  | cons f fs1 ih =>
      simp only [List.cons_append] at h
      rw [resolveK] at h
      cases ht : f.target with
      | intrinsic i =>
          simp only [ht] at h
          obtain ⟨t1, r1, h1, h2⟩ := ih h
          refine ⟨t1, r1, ?_, h2⟩
          rw [resolveK]
          simpa [ht] using h1
      | block target =>
          simp only [ht] at h
          cases ho : offsets[target.toNat]? with
          | none => simp [ho] at h
          | some targetOffset =>
              simp only [ho] at h
              split at h
              · rename_i hfit
                split at h
                · rename_i text1 hp
                  obtain ⟨t1, r1, h1, h2⟩ := ih h
                  refine ⟨t1, r1, ?_, h2⟩
                  rw [resolveK]
                  simp only [ht, ho, hfit, ite_true]
                  rw [hp]
                  exact h1
                · cases h
              · cases h

private theorem resolveK_outside {offsets : List Nat} {lo hi : Nat} {fs : List Fixup}
    {text0 text : List UInt8} {rels0 rels : List Relocation}
    (hsp : FixupsSpaced lo fs hi)
    (h : resolveK offsets fs text0 rels0 = .ok (text, rels))
    {p : Nat} (hp : p < lo ∨ hi ≤ p) :
    text[p]? = text0[p]? := by
  induction fs generalizing lo text0 rels0 with
  | nil =>
      cases h
      rfl
  | cons f fs ih =>
      unfold resolveK at h
      have hhi : f.offset + 4 ≤ hi := hsp.2.le
      have hp' : p < f.offset + 4 ∨ hi ≤ p := by
        rcases hp with hlt | hge
        · left; have := hsp.1; omega
        · right; exact hge
      cases ht : f.target with
      | intrinsic i =>
          simp only [ht] at h
          exact ih hsp.2 h hp'
      | block target =>
          simp only [ht] at h
          cases ho : offsets[target.toNat]? with
          | none => simp [ho] at h
          | some targetOffset =>
              simp only [ho] at h
              split at h
              · split at h
                · rename_i text1 hp'k
                  have hstep := (patchK_facts hp'k).2.2.1 p (by
                    rcases hp with hlt | hge
                    · left; have := hsp.1; omega
                    · right; omega)
                  exact (ih hsp.2 h hp').trans hstep
                · cases h
              · cases h

/-! ## Slice helpers -/

private theorem slice_eq_of_getElem? {α : Type} {l1 l2 : List α} {off len : Nat}
    (h : ∀ k < len, l1[off + k]? = l2[off + k]?) :
    (l1.drop off).take len = (l2.drop off).take len := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h k ‹_›
  · rfl

private theorem slice_middle {α : Type} (xs ys zs : List α) :
    ((xs ++ ys ++ zs).drop xs.length).take ys.length = ys := by
  simp [List.append_assoc]

private theorem slice_sub {α : Type} {l xs ys : List α} {off : Nat}
    (h : (l.drop off).take (xs.length + ys.length) = xs ++ ys) :
    (l.drop off).take xs.length = xs ∧
      (l.drop (off + xs.length)).take ys.length = ys := by
  constructor
  · have h1 := congrArg (List.take xs.length) h
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left] at h1
    exact h1
  · have h2 := congrArg (List.drop xs.length) h
    rw [List.drop_take, List.drop_drop, List.drop_left] at h2
    simpa [Nat.add_sub_cancel_left] using h2

private theorem slice_sub_len {α : Type} {l xs ys : List α} {off n m : Nat}
    (hn : xs.length = n) (hm : ys.length = m)
    (h : (l.drop off).take (n + m) = xs ++ ys) :
    (l.drop off).take n = xs ∧
      (l.drop (off + n)).take m = ys := by
  subst hn; subst hm; exact slice_sub h

private theorem slice_after_patchK {text1 text2 : List UInt8} {off : Nat} {pfx : List UInt8}
    {val : Int}
    (hslice : (text1.drop off).take (pfx.length + 4) = pfx ++ [0, 0, 0, 0])
    (hpatch : patchK text1 (off + pfx.length) val = .ok text2) :
    (text2.drop off).take (pfx.length + 4) = pfx ++ signed32List val := by
  obtain ⟨hle, hlen, hout, hin⟩ := patchK_facts hpatch
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < pfx.length + 4
  · rw [ite_eq_left hk]
    by_cases hkp : k < pfx.length
    · rw [hout (off + k) (Or.inl (by omega))]
      have h1 := congrArg (fun l => l[k]?) hslice
      simp only [List.getElem?_take, ite_eq_left hk, List.getElem?_drop] at h1
      rw [h1, List.getElem?_append_left hkp, List.getElem?_append_left hkp]
    · have hge : pfx.length ≤ k := by omega
      have hsub : k - pfx.length < 4 := by omega
      have hadd : off + k = (off + pfx.length) + (k - pfx.length) := by omega
      rw [hadd, hin (k - pfx.length) hsub, List.getElem?_append_right hge]
  · rw [ite_eq_right hk]
    have hslen := signed32List_length val
    rw [List.getElem?_eq_none (by simp [hslen]; omega)]

/-! ## Program-level layout, relocations, and slice/fixup splits -/

private theorem chunks_map_length (program : Program) :
    (program.blocks.toList.map encodeBlockK).map (·.bytes.length) = Stream.blockSizes program := by
  rw [List.map_map, Stream.blockSizes]
  apply List.map_congr_left
  intro b _
  exact encodeBlockK_bytes_length b

private theorem text0_length (program : Program) :
    ((program.blocks.toList.map encodeBlockK).flatMap (·.bytes)).length = Stream.textSize program := by
  rw [flatMap_bytes_length, chunks_map_length]
  rfl

private theorem offsets_eq_blockOffsets (program : Program) :
    layoutK (program.blocks.toList.map encodeBlockK) 0 = (Stream.blockOffsets program).toList := by
  apply List.ext_getElem?
  intro i
  rw [layoutK_getElem?, chunks_map_length]
  simp only [Stream.blockOffsets, Array.toList_map, List.getElem?_map,
    List.length_map, Array.length_toList, Nat.zero_add]
  by_cases h : i < program.blocks.size
  · simp [h, Stream.blockOffset]
  · simp [h]

private theorem offsets_getElem? (program : Program) (i : Nat) :
    (layoutK (program.blocks.toList.map encodeBlockK) 0)[i]? =
      if i < program.blocks.size then some (Stream.blockOffset program i) else none := by
  rw [layoutK_getElem?, chunks_map_length]
  simp [Stream.blockOffset]

private theorem intrinsicRelocations_append (fs1 fs2 : List Fixup) :
    intrinsicRelocations (fs1 ++ fs2) = intrinsicRelocations fs1 ++ intrinsicRelocations fs2 := by
  simp [intrinsicRelocations, List.filterMap_append]

private theorem intrinsicRelocations_shift (base : Nat) (fs : List Fixup) :
    intrinsicRelocations (shiftFixups base fs) =
      (intrinsicRelocations fs).map fun r => { r with offset := base + r.offset } := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [shiftFixups_cons, intrinsicRelocations, List.filterMap_cons]
      cases f.target with
      | intrinsic i =>
          show { offset := base + f.offset, symbol := intrinsicSymbol i } ::
              intrinsicRelocations (shiftFixups base fs) =
            { offset := base + f.offset, symbol := intrinsicSymbol i } ::
              (intrinsicRelocations fs).map fun r => { r with offset := base + r.offset }
          rw [ih]
      | block _ => exact ih

private theorem intrinsicRelocations_terminator (t : Terminator) :
    intrinsicRelocations (encodeTerminatorK t).fixups = [] := by
  cases t with
  | jump _ | tailCall _ | ret | externBlob _ => rfl
  | branch _ _ _ _ _ reach =>
      cases reach <;> rfl

private theorem intrinsicRelocations_instr (i : Instr) :
    intrinsicRelocations (encodeInstrK i).fixups =
      match i with
      | .callRuntime r => [{ offset := 1, symbol := intrinsicSymbol r, addend := -4 }]
      | _ => [] := by
  cases i with
  | op _ _ | fused _ _ _ _ | chain _ _ | unwind _ | call _ => rfl
  | callRuntime r =>
      simp [encodeInstrK, rel32K, encodeList_callRel32_zero, intrinsicRelocations]

private theorem intrinsicRelocations_instrs (instrs : List Instr) (base : Nat) :
    intrinsicRelocations (concatFixups base (instrs.map encodeInstrK)) =
      (instrs.zipIdx).filterMap fun (instruction, idx) =>
        match instruction with
        | .callRuntime intrinsic =>
            some { offset := base + Stream.prefixSize (instrs.map Stream.instructionSize) idx + 1
                   symbol := intrinsicSymbol intrinsic, addend := -4 }
        | _ => none := by
  induction instrs generalizing base with
  | nil => rfl
  | cons i is ih =>
      simp only [List.map_cons, concatFixups, intrinsicRelocations_append,
        intrinsicRelocations_shift, intrinsicRelocations_instr, encodeInstrK_bytes_length,
        List.zipIdx_cons, List.filterMap_cons, Stream.prefix_zero, Nat.add_zero]
      have htail :
          ((is.zipIdx 1).filterMap fun (instruction, idx) =>
            match instruction with
            | .callRuntime intrinsic =>
                some ({ offset := base + Stream.prefixSize (Stream.instructionSize i :: is.map Stream.instructionSize) idx + 1
                        symbol := intrinsicSymbol intrinsic, addend := -4 } : Relocation)
            | _ => none) =
          ((is.zipIdx 0).filterMap fun (instruction, idx) =>
            match instruction with
            | .callRuntime intrinsic =>
                some ({ offset := (base + Stream.instructionSize i) + Stream.prefixSize (is.map Stream.instructionSize) idx + 1
                        symbol := intrinsicSymbol intrinsic, addend := -4 } : Relocation)
            | _ => none) := by
        rw [List.zipIdx_succ, List.filterMap_map]
        congr 1
        funext ⟨inst, idx⟩
        cases inst <;> simp [Stream.prefixSize, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      rw [htail, ← ih (base + Stream.instructionSize i)]
      cases i <;> simp

private theorem intrinsicRelocations_blocks (blocks : List Block) (base : Nat) :
    intrinsicRelocations (concatFixups base (blocks.map encodeBlockK)) =
      (blocks.zipIdx).flatMap fun (block, bi) =>
        block.instructions.toList.zipIdx.filterMap fun (instruction, idx) =>
          match instruction with
          | .callRuntime intrinsic =>
              some { offset := base + Stream.prefixSize (blocks.map Stream.blockSize) bi +
                       Stream.instructionOffset block idx + 1
                     symbol := intrinsicSymbol intrinsic, addend := -4 }
          | _ => none := by
  induction blocks generalizing base with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, concatFixups, intrinsicRelocations_append,
        intrinsicRelocations_shift, encodeBlockK_bytes_length, List.zipIdx_cons, List.flatMap_cons,
        Stream.prefix_zero, Nat.add_zero]
      have hhead :
          (intrinsicRelocations (encodeBlockK b).fixups).map (fun r => { r with offset := base + r.offset }) =
            b.instructions.toList.zipIdx.filterMap fun (instruction, idx) =>
              match instruction with
              | .callRuntime intrinsic =>
                  some { offset := base + Stream.instructionOffset b idx + 1
                         symbol := intrinsicSymbol intrinsic, addend := -4 }
              | _ => none := by
        rw [(encodeBlockK_decomp b).2, intrinsicRelocations_append, intrinsicRelocations_shift,
          intrinsicRelocations_terminator, List.map_nil, List.append_nil,
          ← intrinsicRelocations_shift, shiftFixups_concatFixups, Nat.add_zero,
          intrinsicRelocations_instrs]
        rfl
      have htail :
          ((bs.zipIdx 1).flatMap fun (block, bi) =>
            block.instructions.toList.zipIdx.filterMap fun (instruction, idx) =>
              match instruction with
              | .callRuntime intrinsic =>
                  some ({ offset := base + Stream.prefixSize (Stream.blockSize b :: bs.map Stream.blockSize) bi +
                            Stream.instructionOffset block idx + 1
                          symbol := intrinsicSymbol intrinsic, addend := -4 } : Relocation)
              | _ => none) =
          ((bs.zipIdx 0).flatMap fun (block, bi) =>
            block.instructions.toList.zipIdx.filterMap fun (instruction, idx) =>
              match instruction with
              | .callRuntime intrinsic =>
                  some ({ offset := (base + Stream.blockSize b) + Stream.prefixSize (bs.map Stream.blockSize) bi +
                            Stream.instructionOffset block idx + 1
                          symbol := intrinsicSymbol intrinsic, addend := -4 } : Relocation)
              | _ => none) := by
        rw [List.zipIdx_succ, List.flatMap_map]
        congr 1
        funext ⟨blk, bi⟩
        dsimp only [Function.comp_def]
        congr 1
        funext ⟨inst, idx⟩
        cases inst <;> simp [Stream.prefixSize, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      rw [hhead, htail, ih (base + Stream.blockSize b)]

private theorem intrinsicRelocations_program (program : Program) :
    intrinsicRelocations
      (locatedFixupsK (program.blocks.toList.map encodeBlockK)
        (layoutK (program.blocks.toList.map encodeBlockK) 0)) =
      (Stream.expectedRelocations program).toList := by
  rw [locatedFixupsK_eq_concatFixups, intrinsicRelocations_blocks]
  simp only [Stream.expectedRelocations, Stream.blockOffset, Stream.blockSizes,
    List.toList_toArray, Nat.zero_add]
  rfl

/-- Split a list at a valid index `i` where `xs[i]? = some x`. -/
private theorem list_split_at {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs = xs.take i ++ x :: xs.drop (i + 1) := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hx : xs[i] = x := (List.getElem?_eq_some_iff.mp h).2
  have hdrop : xs.drop i = x :: xs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, hx]
  calc
    xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
    _ = xs.take i ++ x :: xs.drop (i + 1) := by rw [hdrop]

/-- Split `text0` and `locatedFixupsK` around block `bi`. -/
private theorem block_split {program : Program} {bi : Nat} {block : Block}
    (hblk : program.blocks[bi]? = some block) :
    let chunks := program.blocks.toList.map encodeBlockK
    let off := Stream.blockOffset program bi
    ∃ pre suf fsPre fsSuf,
      chunks.flatMap (·.bytes) = pre ++ (encodeBlockK block).bytes ++ suf ∧
      pre.length = off ∧
      locatedFixupsK chunks (layoutK chunks 0) =
        fsPre ++ shiftFixups off (encodeBlockK block).fixups ++ fsSuf ∧
      FixupsSpaced 0 fsPre off ∧
      FixupsSpaced (off + Stream.blockSize block) fsSuf (Stream.textSize program) := by
  intro chunks off
  have hblkl : program.blocks.toList[bi]? = some block := by simpa using hblk
  have hsplit := list_split_at hblkl
  let bPre := program.blocks.toList.take bi
  let bSuf := program.blocks.toList.drop (bi + 1)
  have hchunks : chunks = bPre.map encodeBlockK ++ encodeBlockK block :: bSuf.map encodeBlockK := by
    have := congrArg (List.map encodeBlockK) hsplit
    simpa [chunks, bPre, bSuf] using this
  have hpreLen : ((bPre.map encodeBlockK).flatMap (·.bytes)).length = off := by
    rw [flatMap_bytes_length, List.map_map]
    have hmap : bPre.map ((fun x => x.bytes.length) ∘ encodeBlockK) =
        (Stream.blockSizes program).take bi := by
      simp only [bPre, Stream.blockSizes, List.map_take, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro b _
      exact encodeBlockK_bytes_length b
    rw [hmap]
    rfl
  refine ⟨(bPre.map encodeBlockK).flatMap (·.bytes),
    (bSuf.map encodeBlockK).flatMap (·.bytes),
    concatFixups 0 (bPre.map encodeBlockK),
    concatFixups (off + Stream.blockSize block) (bSuf.map encodeBlockK),
    ?_, hpreLen, ?_, ?_, ?_⟩
  · rw [hchunks, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · rw [locatedFixupsK_eq_concatFixups, hchunks, concatFixups_append, Nat.zero_add, hpreLen,
      concatFixups, encodeBlockK_bytes_length, List.append_assoc]
  · have hsp := concatFixups_spaced 0 (bPre.map encodeBlockK) (by
      intro c hc
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      exact encodeBlockK_spaced b)
    simpa [hpreLen] using hsp
  · have hsp := concatFixups_spaced (off + Stream.blockSize block) (bSuf.map encodeBlockK) (by
      intro c hc
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      exact encodeBlockK_spaced b)
    have htot : off + Stream.blockSize block + ((bSuf.map encodeBlockK).flatMap (·.bytes)).length =
        Stream.textSize program := by
      have h1 : (chunks.flatMap (·.bytes)).length = Stream.textSize program := text0_length program
      have h2 : (chunks.flatMap (·.bytes)).length =
          off + Stream.blockSize block + ((bSuf.map encodeBlockK).flatMap (·.bytes)).length := by
        rw [hchunks, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
          hpreLen, encodeBlockK_bytes_length]
        omega
      omega
    rwa [htot] at hsp

/-- Split `text0` and `locatedFixupsK` around instruction `(bi, idx)`. -/
private theorem instr_split {program : Program} {bi idx : Nat} {block : Block} {instr : Instr}
    (hblk : program.blocks[bi]? = some block)
    (hinstr : block.instructions[idx]? = some instr) :
    let chunks := program.blocks.toList.map encodeBlockK
    let off := Stream.blockOffset program bi + Stream.instructionOffset block idx
    ∃ pre suf fsPre fsSuf,
      chunks.flatMap (·.bytes) = pre ++ (encodeInstrK instr).bytes ++ suf ∧
      pre.length = off ∧
      locatedFixupsK chunks (layoutK chunks 0) =
        fsPre ++ shiftFixups off (encodeInstrK instr).fixups ++ fsSuf ∧
      FixupsSpaced 0 fsPre off ∧
      FixupsSpaced (off + Stream.instructionSize instr) fsSuf (Stream.textSize program) := by
  intro chunks off
  obtain ⟨bpre, bsuf, bfsPre, bfsSuf, hbytes, hbpreLen, hfix, hspPre, hspSuf⟩ := block_split hblk
  have hinstrl : block.instructions.toList[idx]? = some instr := by simpa using hinstr
  have hsplit := list_split_at hinstrl
  let iPre := block.instructions.toList.take idx
  let iSuf := block.instructions.toList.drop (idx + 1)
  have himap : block.instructions.toList.map encodeInstrK =
      iPre.map encodeInstrK ++ encodeInstrK instr :: iSuf.map encodeInstrK := by
    have := congrArg (List.map encodeInstrK) hsplit
    simpa [iPre, iSuf] using this
  have hipreLen : ((iPre.map encodeInstrK).flatMap (·.bytes)).length =
      Stream.instructionOffset block idx := by
    rw [flatMap_bytes_length, List.map_map]
    have hmap : iPre.map ((fun x => x.bytes.length) ∘ encodeInstrK) =
        (Stream.instructionSizes block).take idx := by
      simp only [iPre, Stream.instructionSizes, List.map_take, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro i _
      exact encodeInstrK_bytes_length i
    rw [hmap]
    rfl
  obtain ⟨hbb, hbf⟩ := encodeBlockK_decomp block
  have hbEnd : Stream.instructionOffset block idx + Stream.instructionSize instr +
      ((iSuf.map encodeInstrK).flatMap (·.bytes)).length =
      Stream.instructionOffset block block.instructions.size := by
    have h1 : ((block.instructions.toList.map encodeInstrK).flatMap (·.bytes)).length =
        Stream.instructionOffset block block.instructions.size := by
      rw [flatMap_bytes_length, List.map_map, Stream.instructionOffset_end, Stream.instructionSizes]
      congr 1
      apply List.map_congr_left
      intro i _
      exact encodeInstrK_bytes_length i
    rw [himap, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
      hipreLen, encodeInstrK_bytes_length] at h1
    omega
  refine ⟨bpre ++ (iPre.map encodeInstrK).flatMap (·.bytes),
    (iSuf.map encodeInstrK).flatMap (·.bytes) ++ (encodeTerminatorK block.terminator).bytes ++ bsuf,
    bfsPre ++ shiftFixups (Stream.blockOffset program bi) (concatFixups 0 (iPre.map encodeInstrK)),
    shiftFixups (Stream.blockOffset program bi)
        (concatFixups (Stream.instructionOffset block idx + Stream.instructionSize instr) (iSuf.map encodeInstrK)) ++
      shiftFixups (Stream.blockOffset program bi + Stream.instructionOffset block block.instructions.size)
        (encodeTerminatorK block.terminator).fixups ++
      bfsSuf,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbytes, hbb, himap, List.flatMap_append, List.flatMap_cons]
    simp [List.append_assoc]
  · simp [List.length_append, hbpreLen, hipreLen, off]
  · rw [hfix, hbf, himap, concatFixups_append, Nat.zero_add, hipreLen, concatFixups,
      encodeInstrK_bytes_length]
    simp only [shiftFixups_append, shiftFixups_shiftFixups, List.append_assoc, off]
  · have hspIpre := concatFixups_spaced 0 (iPre.map encodeInstrK) (by
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact encodeInstrK_spaced i)
    rw [Nat.zero_add, hipreLen] at hspIpre
    have hspIpre' := hspIpre.shift (Stream.blockOffset program bi)
    rw [Nat.add_zero] at hspIpre'
    exact hspPre.append hspIpre'
  · have hspIsuf := concatFixups_spaced
      (Stream.instructionOffset block idx + Stream.instructionSize instr)
      (iSuf.map encodeInstrK) (by
        intro c hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        exact encodeInstrK_spaced i)
    rw [hbEnd] at hspIsuf
    have hspIsuf' := hspIsuf.shift (Stream.blockOffset program bi)
    have hspTerm := (encodeTerminatorK_spaced block.terminator).shift
      (Stream.blockOffset program bi + Stream.instructionOffset block block.instructions.size)
    rw [Nat.add_zero, encodeTerminatorK_bytes_length] at hspTerm
    have hblkEnd :
        Stream.blockOffset program bi + Stream.instructionOffset block block.instructions.size +
          Stream.terminatorSize block.terminator =
          Stream.blockOffset program bi + Stream.blockSize block := by
      rw [Stream.instructionOffset_end, Stream.blockSize, Nat.add_assoc]
    rw [hblkEnd] at hspTerm
    have hadd : Stream.blockOffset program bi +
        (Stream.instructionOffset block idx + Stream.instructionSize instr) =
        off + Stream.instructionSize instr := by omega
    rw [hadd] at hspIsuf'
    exact (hspIsuf'.append hspTerm).append hspSuf

/-- Split `text0` and `locatedFixupsK` around block `bi`'s terminator. -/
private theorem terminator_split {program : Program} {bi : Nat} {block : Block}
    (hblk : program.blocks[bi]? = some block) :
    let chunks := program.blocks.toList.map encodeBlockK
    let off := Stream.blockOffset program bi + Stream.instructionOffset block block.instructions.size
    ∃ pre suf fsPre fsSuf,
      chunks.flatMap (·.bytes) = pre ++ (encodeTerminatorK block.terminator).bytes ++ suf ∧
      pre.length = off ∧
      locatedFixupsK chunks (layoutK chunks 0) =
        fsPre ++ shiftFixups off (encodeTerminatorK block.terminator).fixups ++ fsSuf ∧
      FixupsSpaced 0 fsPre off ∧
      FixupsSpaced (off + Stream.terminatorSize block.terminator) fsSuf (Stream.textSize program) := by
  intro chunks off
  obtain ⟨bpre, bsuf, bfsPre, bfsSuf, hbytes, hbpreLen, hfix, hspPre, hspSuf⟩ := block_split hblk
  obtain ⟨hbb, hbf⟩ := encodeBlockK_decomp block
  have hilen : ((block.instructions.toList.map encodeInstrK).flatMap (·.bytes)).length =
      Stream.instructionOffset block block.instructions.size := by
    rw [flatMap_bytes_length, List.map_map, Stream.instructionOffset_end, Stream.instructionSizes]
    congr 1
    apply List.map_congr_left
    intro i _
    exact encodeInstrK_bytes_length i
  have hblkEnd : off + Stream.terminatorSize block.terminator =
      Stream.blockOffset program bi + Stream.blockSize block := by
    simp only [off, Stream.instructionOffset_end, Stream.blockSize]
    omega
  refine ⟨bpre ++ (block.instructions.toList.map encodeInstrK).flatMap (·.bytes),
    bsuf,
    bfsPre ++ shiftFixups (Stream.blockOffset program bi)
      (concatFixups 0 (block.instructions.toList.map encodeInstrK)),
    bfsSuf,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbytes, hbb]
    simp [List.append_assoc]
  · simp [List.length_append, hbpreLen, hilen, off]
  · rw [hfix, hbf]
    simp [shiftFixups_append, shiftFixups_shiftFixups, List.append_assoc, off]
  · have hspI := concatFixups_spaced 0 (block.instructions.toList.map encodeInstrK) (by
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact encodeInstrK_spaced i)
    rw [Nat.zero_add, hilen] at hspI
    have hspI' := hspI.shift (Stream.blockOffset program bi)
    rw [Nat.add_zero] at hspI'
    exact hspPre.append hspI'
  · rwa [hblkEnd]

/-! ## Decoding bridge -/

private theorem decodeAt_of_slice (text : ByteArray) (off len : Nat) (encoded : List UInt8)
    (op : Decode.Operation)
    (hbound : off + len ≤ text.data.toList.length)
    (hslice : (text.data.toList.drop off).take len = encoded)
    (hdec : ∀ rest, Decode.one (encoded ++ rest) = some (op, rest))
    (hpos : 0 < len) (hshort : len ≤ 15) :
    Decode.decodeAt text off = some ⟨op, len⟩ := by
  have hlt : ¬ off ≥ text.size := by
    change ¬ off ≥ text.data.toList.length
    omega
  unfold Decode.decodeAt
  rw [ite_eq_right hlt]
  have hinput : text.data.toList.drop off = encoded ++ (text.data.toList.drop off).drop len := by
    rw [← hslice, List.take_append_drop]
  have hdropLen : ((text.data.toList.drop off).drop len).length =
      (text.data.toList.drop off).length - len := List.length_drop
  have hlenEq : (text.data.toList.drop off).length - ((text.data.toList.drop off).drop len).length = len := by
    rw [hdropLen]
    have hle : len ≤ (text.data.toList.drop off).length := by
      rw [List.length_drop]
      omega
    omega
  simp only [bind, Option.bind]
  rw [hinput, hdec]
  simp only [← hinput, hlenEq, hpos, hshort, decide_true, Bool.and_self, ite_true]

private theorem rowsMatch_of_slice (text : ByteArray) :
    ∀ (parts : List (Op × List Arg)) (off : Nat),
      (∀ part ∈ parts, part.1 ∈ Op.rows ∧ part.1.argsOk part.2 = true) →
      off + (encodeRowsList parts).length ≤ text.data.toList.length →
      (text.data.toList.drop off).take (encodeRowsList parts).length = encodeRowsList parts →
      Stream.rowsMatch Stream.decodes text off parts = true
  | [], _, _, _, _ => rfl
  | part :: parts, off, hok, hbound, hslice => by
      simp only [encodeRowsList, List.length_append] at hbound hslice
      obtain ⟨hhead, htail⟩ := slice_sub hslice
      have hp := hok part List.mem_cons_self
      have hsz := Encode.row_size hp.1 part.2
      have hdec := decodeAt_of_slice text off (encodeList part.1 part.2).length
        (encodeList part.1 part.2) (.op part.1 part.2) (by omega) hhead
        (Encode.row_decode part.1 part.2 hp.1 hp.2)
        (by simpa [encodeOp] using hsz.1) (by simpa [encodeOp] using hsz.2)
      have hrest := rowsMatch_of_slice text parts (off + (encodeList part.1 part.2).length)
        (fun q hq => hok q (List.mem_cons_of_mem _ hq)) (by omega) htail
      simp only [Stream.rowsMatch, Stream.decodes, encodeOp, bytes_size, hdec, beq_self_eq_true,
        Bool.true_and]
      exact hrest

private theorem call_bytes_eq (d : Imm32) :
    (byte 0xe8 ++ imm32Bytes d).data.toList = [0xe8] ++ le 4 d.toUInt64 := by
  simp [byte, imm32Bytes, littleEndian, bytes_append]

private theorem jump_bytes_eq (d : Imm32) :
    (byte 0xe9 ++ imm32Bytes d).data.toList = [0xe9] ++ le 4 d.toUInt64 := by
  simp [byte, imm32Bytes, littleEndian, bytes_append]

private theorem branch_bytes_eq (c : Condition) (d : Imm32) :
    (bytes [0x0f, nearOpcode c] ++ imm32Bytes d).data.toList =
      [0x0f, nearOpcode c] ++ le 4 d.toUInt64 := by
  simp [imm32Bytes, littleEndian, bytes_append]

/-- Resolve a single block-rel32 fixup on a slice `[off, off + pfx.length + 4)` whose unpatched
bytes are `pfx ++ [0, 0, 0, 0]` and prove the `Stream.targets` predicate holds on the resulting text. -/
private theorem resolve_rel32_target {program : Program}
    {text1 text2 : List UInt8} {rels1 rels2 : List Relocation}
    {off : Nat} {pfx : List UInt8} {target : BlockId} {op : Imm32 → Decode.Operation}
    (hslice1 : (text1.drop off).take (pfx.length + 4) = pfx ++ [0, 0, 0, 0])
    (hres : resolveK (layoutK (program.blocks.toList.map encodeBlockK) 0)
        [{ offset := off + pfx.length, target := .block target }] text1 rels1 = .ok (text2, rels2))
    (hdec : ∀ d rest, Decode.one ((pfx ++ le 4 d.toUInt64) ++ rest) = some (op d, rest))
    (hpos : 0 < pfx.length + 4) (hshort : pfx.length + 4 ≤ 15) :
    target.toNat < program.blocks.size ∧
      fitsSigned32 ((Stream.blockOffset program target.toNat : Int) - (off + (pfx.length + 4))) = true ∧
      (text2.drop off).take (pfx.length + 4) =
        pfx ++ le 4 (Stream.displacement (off + (pfx.length + 4)) (Stream.blockOffset program target.toNat)).toUInt64 ∧
      (∀ (finalText : List UInt8),
        finalText.length = text2.length →
        (finalText.drop off).take (pfx.length + 4) = (text2.drop off).take (pfx.length + 4) →
        Stream.targets program ⟨⟨finalText⟩⟩ off op (pfx.length + 4) target = true) := by
  unfold resolveK at hres
  by_cases hlt : target.toNat < program.blocks.size
  · simp only [offsets_getElem?, hlt, ite_true] at hres
    split at hres
    · rename_i hfit
      split at hres
      · rename_i textMid hp
        simp only [resolveK, Except.ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        have hadd : off + pfx.length + 4 = off + (pfx.length + 4) := by omega
        have hfit' : fitsSigned32 ((Stream.blockOffset program target.toNat : Int) -
            (↑off + ↑(pfx.length + 4))) = true := by
          have hcast : (↑off + ↑(pfx.length + 4) : Int) = Int.ofNat (off + pfx.length + 4) := by
            simp only [Int.ofNat_eq_natCast]
            omega
          rw [hcast]
          exact hfit
        have hfit0 : fitsSigned32 ((Stream.blockOffset program target.toNat : Int) -
            (off + (pfx.length + 4))) = true := by
          simpa [Int.ofNat_eq_natCast, hadd] using hfit
        have hslice2 := slice_after_patchK hslice1 hp
        have hd : signed32List (Int.ofNat (Stream.blockOffset program target.toNat) -
            Int.ofNat (off + pfx.length + 4)) =
            le 4 (Stream.displacement (off + (pfx.length + 4))
              (Stream.blockOffset program target.toNat)).toUInt64 := by
          simp [signed32List, Stream.displacement, hadd]
        rw [hd] at hslice2
        have hbound2 : off + (pfx.length + 4) ≤ textMid.length := by
          obtain ⟨hle, hlen, _, _⟩ := patchK_facts hp
          omega
        refine ⟨hlt, hfit0, hslice2, ?_⟩
        intro finalText hflen hfs
        rw [hslice2] at hfs
        have hdecAt := decodeAt_of_slice ⟨⟨finalText⟩⟩ off (pfx.length + 4)
          (pfx ++ le 4 (Stream.displacement (off + (pfx.length + 4))
            (Stream.blockOffset program target.toNat)).toUInt64)
          (op (Stream.displacement (off + (pfx.length + 4))
            (Stream.blockOffset program target.toNat)))
          (by simpa [hflen] using hbound2) hfs (hdec _) hpos hshort
        simp only [Stream.targets, hlt, decide_true, Bool.true_and, Stream.decodes, hdecAt,
          beq_self_eq_true, Bool.and_true]
        exact hfit'
      · cases hres
    · cases hres
  · simp only [offsets_getElem?, hlt, ite_false] at hres
    cases hres

/-! ## Unconditional structural & decode soundness of raw `Encode.encodeK` / `Encode.encode` -/

private theorem encodeK_extract {checked : Checked} {output : Output}
    (h : encodeK checked = .ok output) :
    let chunks := checked.program.blocks.toList.map encodeBlockK
    let offsets := layoutK chunks 0
    ∃ text relocations,
      resolveK offsets (locatedFixupsK chunks offsets) (chunks.flatMap (·.bytes)) [] =
        .ok (text, relocations) ∧
      output = Output.ofLists text offsets relocations := by
  unfold encodeK at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : resolveK (layoutK (checked.program.blocks.toList.map encodeBlockK) 0)
      (locatedFixupsK (checked.program.blocks.toList.map encodeBlockK)
        (layoutK (checked.program.blocks.toList.map encodeBlockK) 0))
      ((checked.program.blocks.toList.map encodeBlockK).flatMap (·.bytes)) [] with
  | error e => simp [hr] at h
  | ok res =>
      simp only [hr, Except.ok.injEq] at h
      exact ⟨res.1, res.2, hr, h.symm⟩

/-- Raw `Encode.encode` always produces text of exact length `Stream.textSize`. -/
theorem encode_textLength {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output) :
    output.text.size = Stream.textSize checked.program := by
  rw [← encodeK_eq] at encoded
  obtain ⟨text, rels, hres, rfl⟩ := encodeK_extract encoded
  change text.length = Stream.textSize checked.program
  exact (resolveK_length hres).trans (text0_length checked.program)

/-- Raw `Encode.encode` always produces the canonical `Stream.blockOffsets`. -/
theorem encode_offsets {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output) :
    output.blockOffsets = Stream.blockOffsets checked.program := by
  rw [← encodeK_eq] at encoded
  obtain ⟨text, rels, _, rfl⟩ := encodeK_extract encoded
  apply Array.toList_inj.mp
  exact offsets_eq_blockOffsets checked.program

/-- Raw `Encode.encode` always produces the exact `Stream.expectedRelocations`. -/
theorem encode_relocations {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output) :
    output.relocations = Stream.expectedRelocations checked.program := by
  rw [← encodeK_eq] at encoded
  obtain ⟨text, rels, hres, rfl⟩ := encodeK_extract encoded
  apply Array.toList_inj.mp
  change rels = (Stream.expectedRelocations checked.program).toList
  rw [resolveK_relocations hres, List.nil_append]
  exact intrinsicRelocations_program checked.program

/-- Every instruction in a `Checked` program admitted by raw `Encode.encode`
decodes at its canonical byte offset to the exact operation (with resolved
internal rel32 targets and zero placeholder for runtime calls). -/
theorem encode_instructionMatches {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    {blockIndex : Nat} {block : Block}
    (found : checked.program.blocks[blockIndex]? = some block)
    {index : Nat} {instruction : Instr}
    (foundInstruction : block.instructions[index]? = some instruction) :
    Stream.instructionMatches checked.program output.text Stream.unresolved
      (Stream.blockOffset checked.program blockIndex + Stream.instructionOffset block index)
      instruction = true := by
  rw [← encodeK_eq] at encoded
  obtain ⟨text, rels, hres, rfl⟩ := encodeK_extract encoded
  have hwf := Stream.checked_instruction_wf found foundInstruction
  let off := Stream.blockOffset checked.program blockIndex + Stream.instructionOffset block index
  let len := Stream.instructionSize instruction
  obtain ⟨pre, suf, fsPre, fsSuf, hbytes, hpreLen, hfix, hspPre, hspSuf⟩ := instr_split found foundInstruction
  rw [hfix] at hres
  obtain ⟨text12, rels12, hres12, hresSuf⟩ := resolveK_append hres
  obtain ⟨text1, rels1, hresPre, hresMid⟩ := resolveK_append hres12
  have hlen1 : text1.length = Stream.textSize checked.program :=
    (resolveK_length hresPre).trans (text0_length checked.program)
  have hlen12 : text12.length = Stream.textSize checked.program :=
    (resolveK_length hresMid).trans hlen1
  have hlenFinal : text.length = Stream.textSize checked.program :=
    (resolveK_length hresSuf).trans hlen12
  have hbound : off + len ≤ Stream.textSize checked.program := by
    have h0 := text0_length checked.program
    rw [hbytes, List.length_append, List.length_append, hpreLen, encodeInstrK_bytes_length] at h0
    omega
  have hslice0 : (((checked.program.blocks.toList.map encodeBlockK).flatMap (·.bytes)).drop off).take len =
      (encodeInstrK instruction).bytes := by
    change (((checked.program.blocks.toList.map encodeBlockK).flatMap (·.bytes)).drop
      (Stream.blockOffset checked.program blockIndex + Stream.instructionOffset block index)).take len = _
    rw [hbytes, ← hpreLen]
    have hlenEq : len = (encodeInstrK instruction).bytes.length := (encodeInstrK_bytes_length instruction).symm
    rw [hlenEq]
    exact slice_middle pre (encodeInstrK instruction).bytes suf
  have hslice1 : (text1.drop off).take len = (encodeInstrK instruction).bytes := by
    rw [← hslice0]
    exact slice_eq_of_getElem? (fun k _ => resolveK_outside hspPre hresPre (Or.inr (by omega)))
  have hsliceAfter : (text.drop off).take len = (text12.drop off).take len :=
    slice_eq_of_getElem? (fun k hk => resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
  cases instruction with
  | op o args =>
      obtain ⟨hrow, _, hok⟩ := wellFormed_op hwf
      simp only [encodeInstrK, shiftFixups, List.map_nil, resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      rw [hslice1] at hsliceAfter
      have hsz := Encode.row_size hrow args
      have hlenEq : len = (encodeList o args).length := (encodeInstrK_bytes_length (.op o args)).symm
      have hdec := decodeAt_of_slice ⟨⟨text⟩⟩ off len (encodeList o args) (.op o args)
        (by simpa [hlenFinal] using hbound) hsliceAfter (Encode.row_decode o args hrow hok)
        (by rw [hlenEq]; simpa [encodeOp] using hsz.1) (by rw [hlenEq]; simpa [encodeOp] using hsz.2)
      simp only [Stream.instructionMatches, Stream.decodes, instructionOperation, Output.ofLists]
      exact beq_iff_eq.mpr hdec
  | unwind source =>
      have hok : unwindRow.argsOk [.reg .rsp, .mem source] = true := by
        simpa [Instr.wellFormed] using hwf
      have hrow : unwindRow ∈ Op.rows := by decide
      simp only [encodeInstrK, shiftFixups, List.map_nil, resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      rw [hslice1] at hsliceAfter
      have hsz := Encode.row_size hrow [.reg .rsp, .mem source]
      have hlenEq : len = (encodeList unwindRow [.reg .rsp, .mem source]).length :=
        (encodeInstrK_bytes_length (.unwind source)).symm
      have hdec := decodeAt_of_slice ⟨⟨text⟩⟩ off len
        (encodeList unwindRow [.reg .rsp, .mem source]) (.op unwindRow [.reg .rsp, .mem source])
        (by simpa [hlenFinal] using hbound) hsliceAfter (Encode.row_decode unwindRow _ hrow hok)
        (by rw [hlenEq]; simpa [encodeOp] using hsz.1) (by rw [hlenEq]; simpa [encodeOp] using hsz.2)
      simp only [Stream.instructionMatches, Stream.decodes, instructionOperation, Output.ofLists]
      exact beq_iff_eq.mpr hdec
  | fused producer pargs consumer cargs =>
      obtain ⟨hprow, _, _, _, hpok, hcrow, _, hcok, _⟩ := wellFormed_fused hwf
      simp only [encodeInstrK, shiftFixups, List.map_nil, resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      rw [hslice1] at hsliceAfter
      have hlenEq : len = (encodeList producer pargs).length + (encodeList consumer cargs).length := by
        simpa [encodeInstrK] using (encodeInstrK_bytes_length (.fused producer pargs consumer cargs)).symm
      rw [hlenEq] at hsliceAfter hbound
      obtain ⟨hpSlice, hcSlice⟩ := slice_sub hsliceAfter
      have hpsz := Encode.row_size hprow pargs
      have hcsz := Encode.row_size hcrow cargs
      have hpDec := decodeAt_of_slice ⟨⟨text⟩⟩ off (encodeList producer pargs).length
        (encodeList producer pargs) (.op producer pargs) (by rw [hlenFinal]; omega) hpSlice
        (Encode.row_decode producer pargs hprow hpok)
        (by simpa [encodeOp] using hpsz.1) (by simpa [encodeOp] using hpsz.2)
      have hcDec := decodeAt_of_slice ⟨⟨text⟩⟩ (off + (encodeList producer pargs).length)
        (encodeList consumer cargs).length (encodeList consumer cargs) (.op consumer cargs)
        (by rw [hlenFinal]; omega) hcSlice
        (Encode.row_decode consumer cargs hcrow hcok)
        (by simpa [encodeOp] using hcsz.1) (by simpa [encodeOp] using hcsz.2)
      simp only [Stream.instructionMatches, Stream.decodes, Output.ofLists, encodeOp, bytes_size,
        Bool.and_eq_true, beq_iff_eq]
      exact ⟨hpDec, hcDec⟩
  | chain first rest =>
      obtain ⟨_, _, hrows, _⟩ := wellFormed_chain hwf
      simp only [encodeInstrK, shiftFixups, List.map_nil, resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      rw [hslice1] at hsliceAfter
      have hlenEq : len = (encodeRowsList (first :: rest)).length := by
        simpa [encodeInstrK] using (encodeInstrK_bytes_length (.chain first rest)).symm
      rw [hlenEq] at hsliceAfter hbound
      have hok : ∀ part ∈ first :: rest, part.1 ∈ Op.rows ∧ part.1.argsOk part.2 = true := fun p hp =>
        ⟨(chainRowOk_facts (hrows p hp)).1, (chainRowOk_facts (hrows p hp)).2.2.2.1⟩
      exact rowsMatch_of_slice ⟨⟨text⟩⟩ (first :: rest) off hok (by simpa [hlenFinal] using hbound) hsliceAfter
  | callRuntime intrinsic =>
      simp only [encodeInstrK, rel32K, encodeList_callRel32_zero, List.length_cons, List.length_nil,
        shiftFixups, List.map_cons, List.map_nil, resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      rw [hslice1] at hsliceAfter
      have hlenEq : len = 5 := by
        simpa [encodeInstrK, rel32K, encodeList_callRel32_zero] using
          (encodeInstrK_bytes_length (.callRuntime intrinsic)).symm
      rw [hlenEq] at hsliceAfter hbound
      have hdec := decodeAt_of_slice ⟨⟨text⟩⟩ off 5 (encodeList Op.callRel32 [.imm 0]) (.call 0)
        (by simpa [hlenFinal] using hbound)
        (by simpa [encodeInstrK, rel32K, encodeList_callRel32_zero] using hsliceAfter)
        call_placeholder (by decide) (by decide)
      simp only [Stream.instructionMatches, Stream.unresolved, Stream.decodes, Output.ofLists]
      exact beq_iff_eq.mpr hdec
  | call target =>
      have hlenEq : len = 5 := by
        simpa [encodeInstrK, rel32K, encodeList_callRel32_zero] using
          (encodeInstrK_bytes_length (.call target)).symm
      rw [hlenEq] at hslice1 hsliceAfter
      have hres' : resolveK (layoutK (checked.program.blocks.toList.map encodeBlockK) 0)
          [{ offset := off + ([0xe8] : List UInt8).length, target := .block target }] text1 rels1 =
          .ok (text12, rels12) := by
        simpa [encodeInstrK, rel32K, encodeList_callRel32_zero, shiftFixups, off] using hresMid
      have hslice1' : (text1.drop off).take (([0xe8] : List UInt8).length + 4) =
          [0xe8] ++ [0, 0, 0, 0] := by
        simpa [encodeInstrK, rel32K, encodeList_callRel32_zero] using hslice1
      have htarget := (resolve_rel32_target hslice1' hres' (op := .call)
        (fun d rest => by rw [← call_bytes_eq d]; exact call_decode d rest)
        (by decide) (by decide)).2.2.2 text (by omega) hsliceAfter
      simpa [Stream.instructionMatches, Output.ofLists] using htarget

/-- Every terminator in a `Checked` program admitted by raw `Encode.encode`
decodes at its canonical byte offset to the exact operation(s) and resolved
targets (for `.fall` branches, provided the false edge targets `blockIndex + 1`). -/
theorem encode_terminatorMatches {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    {blockIndex : Nat} {block : Block}
    (found : checked.program.blocks[blockIndex]? = some block)
    (fallAt : ∀ producer args condition yes no,
      block.terminator = .branch producer args condition yes no .fall →
        no.toNat = blockIndex + 1) :
    Stream.terminatorMatches checked.program output.text
      (Stream.blockOffset checked.program blockIndex +
        Stream.instructionOffset block block.instructions.size)
      block.terminator = true := by
  rw [← encodeK_eq] at encoded
  obtain ⟨text, rels, hres, rfl⟩ := encodeK_extract encoded
  have hwf := Stream.checked_terminator_wf found
  let off := Stream.blockOffset checked.program blockIndex +
    Stream.instructionOffset block block.instructions.size
  let len := Stream.terminatorSize block.terminator
  obtain ⟨pre, suf, fsPre, fsSuf, hbytes, hpreLen, hfix, hspPre, hspSuf⟩ := terminator_split found
  rw [hfix] at hres
  obtain ⟨text12, rels12, hres12, hresSuf⟩ := resolveK_append hres
  obtain ⟨text1, rels1, hresPre, hresMid⟩ := resolveK_append hres12
  have hlen1 : text1.length = Stream.textSize checked.program :=
    (resolveK_length hresPre).trans (text0_length checked.program)
  have hlen12 : text12.length = Stream.textSize checked.program :=
    (resolveK_length hresMid).trans hlen1
  have hlenFinal : text.length = Stream.textSize checked.program :=
    (resolveK_length hresSuf).trans hlen12
  have hbound : off + len ≤ Stream.textSize checked.program := by
    have h0 := text0_length checked.program
    rw [hbytes, List.length_append, List.length_append, hpreLen, encodeTerminatorK_bytes_length] at h0
    omega
  have hslice0 : (((checked.program.blocks.toList.map encodeBlockK).flatMap (·.bytes)).drop off).take len =
      (encodeTerminatorK block.terminator).bytes := by
    change (((checked.program.blocks.toList.map encodeBlockK).flatMap (·.bytes)).drop
      (Stream.blockOffset checked.program blockIndex +
        Stream.instructionOffset block block.instructions.size)).take len = _
    rw [hbytes, ← hpreLen]
    have hlenEq : len = (encodeTerminatorK block.terminator).bytes.length :=
      (encodeTerminatorK_bytes_length block.terminator).symm
    rw [hlenEq]
    exact slice_middle pre (encodeTerminatorK block.terminator).bytes suf
  have hslice1 : (text1.drop off).take len = (encodeTerminatorK block.terminator).bytes := by
    rw [← hslice0]
    exact slice_eq_of_getElem? (fun k _ => resolveK_outside hspPre hresPre (Or.inr (by omega)))
  have hsliceAfter : (text.drop off).take len = (text12.drop off).take len :=
    slice_eq_of_getElem? (fun k hk => resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
  cases hterm : block.terminator with
  | ret =>
      simp only [hterm, encodeTerminatorK, encodeList_retZO, shiftFixups, List.map_nil,
        resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      have hlenEq : len = 1 := by simp [len, hterm, Stream.terminatorSize]
      rw [hslice1, hterm, hlenEq] at hsliceAfter
      rw [hlenEq] at hbound
      have hdec := decodeAt_of_slice ⟨⟨text⟩⟩ off 1 [0xc3] .ret
        (by simpa [hlenFinal] using hbound)
        (by simpa [encodeTerminatorK, encodeList_retZO] using hsliceAfter)
        (fun rest => by simpa [byte, bytes] using ret_decode rest)
        (by decide) (by decide)
      simp only [Stream.terminatorMatches, Stream.decodes, Output.ofLists]
      exact beq_iff_eq.mpr hdec
  | externBlob k =>
      simp only [hterm, encodeTerminatorK, shiftFixups, List.map_nil,
        resolveK, Except.ok.injEq, Prod.mk.injEq] at hresMid
      obtain ⟨rfl, rfl⟩ := hresMid
      have hlenEq : len = k.size := by simp [len, hterm, Stream.terminatorSize]
      rw [hslice1, hterm, hlenEq] at hsliceAfter
      simp only [encodeTerminatorK] at hsliceAfter
      simp only [Stream.terminatorMatches, Output.ofLists]
      rw [Stream.bytesMatchList_iff]
      intro i hi
      have hiSz : i < k.size := by simpa [ExternBlob.size] using hi
      have hget := congrArg (fun l => l[i]?) hsliceAfter
      rw [List.getElem?_take_of_lt hiSz, List.getElem?_drop, List.getElem?_eq_getElem hi] at hget
      simpa using hget
  | jump target | tailCall target =>
      have hlenEq : len = 5 := by simp [len, hterm, Stream.terminatorSize]
      rw [hlenEq] at hslice1 hsliceAfter
      have hres' : resolveK (layoutK (checked.program.blocks.toList.map encodeBlockK) 0)
          [{ offset := off + ([0xe9] : List UInt8).length, target := .block target }] text1 rels1 =
          .ok (text12, rels12) := by
        simpa [hterm, encodeTerminatorK, rel32K, encodeList_jmpRel32_zero, shiftFixups, off] using hresMid
      have hslice1' : (text1.drop off).take (([0xe9] : List UInt8).length + 4) =
          [0xe9] ++ [0, 0, 0, 0] := by
        simpa [hterm, encodeTerminatorK, rel32K, encodeList_jmpRel32_zero] using hslice1
      have htarget := (resolve_rel32_target hslice1' hres' (op := .jump)
        (fun d rest => by rw [← jump_bytes_eq d]; exact jump_decode d rest)
        (by decide) (by decide)).2.2.2 text (by omega) hsliceAfter
      simpa [Stream.terminatorMatches, Output.ofLists] using htarget
  | branch producer args condition yes no reach =>
      rw [hterm] at hwf
      obtain ⟨hprow, _, _, hpok, _⟩ := wellFormed_branch hwf
      have hpsz := Encode.row_size hprow args
      let psz := (encodeList producer args).length
      cases reach with
      | fall =>
          have hlenEq : len = psz + 6 := by
            simp [len, hterm, Stream.terminatorSize, encodeOp, psz]
          rw [hlenEq] at hslice1 hsliceAfter hbound
          have hslice1Split :
              (text1.drop off).take (psz + 6) =
                encodeList producer args ++ ([0x0f, nearOpcode condition] ++ [0, 0, 0, 0]) := by
            simpa [hterm, encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero] using hslice1
          obtain ⟨hpSlice1, hjSlice1⟩ := slice_sub_len (rfl : (encodeList producer args).length = psz)
            (rfl : ([0x0f, nearOpcode condition] ++ [0, 0, 0, 0]).length = 6) hslice1Split
          have hresJ : resolveK (layoutK (checked.program.blocks.toList.map encodeBlockK) 0)
              [{ offset := (off + psz) + ([0x0f, nearOpcode condition] : List UInt8).length,
                 target := .block yes }] text1 rels1 = .ok (text12, rels12) := by
            have hadd : off + (psz + 2) = off + psz + 2 := by omega
            simpa [hterm, encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
              shiftFixups, off, psz, hadd] using hresMid
          have hspJ : FixupsSpaced (off + psz)
              [{ offset := (off + psz) + 2, target := .block yes }] (off + psz + 6) := by
            simp [FixupsSpaced]
          have hpSlice12 : (text12.drop off).take psz = encodeList producer args := by
            rw [← hpSlice1]
            exact slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspJ hresJ (Or.inl (by omega)))
          have hpSliceFinal : (text.drop off).take psz = encodeList producer args := by
            rw [← hpSlice12]
            exact slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
          have hjSliceFinal : (text.drop (off + psz)).take 6 = (text12.drop (off + psz)).take 6 :=
            slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
          have hpDec := decodeAt_of_slice ⟨⟨text⟩⟩ off psz (encodeList producer args)
            (.op producer args) (by rw [hlenFinal]; omega) hpSliceFinal
            (Encode.row_decode producer args hprow hpok)
            (by simpa [encodeOp, psz] using hpsz.1) (by simpa [encodeOp, psz] using hpsz.2)
          have hjTarget := (resolve_rel32_target (pfx := [0x0f, nearOpcode condition]) hjSlice1 hresJ
            (op := .branch condition)
            (fun d rest => by rw [← branch_bytes_eq condition d]; exact branch_decode condition d rest)
            (by simp) (by simp)).2.2.2 text (by omega) hjSliceFinal
          have hnoIdx : no.toNat = blockIndex + 1 := fallAt producer args condition yes no hterm
          have hnoBound : no.toNat < checked.program.blocks.size := by
            have hvalid := checked.valid
            simp only [Program.wellFormed, Bool.and_eq_true, and_assoc] at hvalid
            obtain ⟨hbLt, hbEq⟩ := Array.getElem?_eq_some_iff.mp found
            have hcell := Array.all_eq_true.mp hvalid.2.2.2 blockIndex hbLt
            rw [hbEq] at hcell
            simp only [Bool.and_eq_true, Block.targetsValid, hterm, Terminator.targetsValid,
              Program.hasBlock, decide_eq_true_eq] at hcell
            exact hcell.1.1.2.2.2
          have hfalls : Stream.falls checked.program (off + psz + 6) no = true := by
            simp only [Stream.falls, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine ⟨hnoBound, ?_⟩
            rw [hnoIdx, Stream.blockOffset_next found]
            simp only [off, Stream.instructionOffset_end, Stream.blockSize, hterm, Stream.terminatorSize,
              encodeOp, bytes_size, psz]
            omega
          simp only [Stream.terminatorMatches, Stream.decodes, Output.ofLists, encodeOp, bytes_size,
            Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨hpDec, hjTarget⟩, hfalls⟩
      | rel32 =>
          have hlenEq : len = psz + 11 := by
            simp [len, hterm, Stream.terminatorSize, encodeOp, psz]
          rw [hlenEq] at hslice1 hsliceAfter hbound
          have hslice1Split :
              (text1.drop off).take (psz + (6 + 5)) =
                encodeList producer args ++
                  (([0x0f, nearOpcode condition] ++ [0, 0, 0, 0]) ++ ([0xe9] ++ [0, 0, 0, 0])) := by
            simpa [hterm, encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
              encodeList_jmpRel32_zero, List.append_assoc] using hslice1
          obtain ⟨hpSlice1, hjkSlice1⟩ := slice_sub_len (rfl : (encodeList producer args).length = psz)
            (rfl : (([0x0f, nearOpcode condition] ++ [0, 0, 0, 0]) ++ ([0xe9] ++ [0, 0, 0, 0])).length = 6 + 5)
            hslice1Split
          obtain ⟨hjSlice1, hkSlice1⟩ := slice_sub_len
            (rfl : ([0x0f, nearOpcode condition] ++ [0, 0, 0, 0]).length = 6)
            (rfl : ([0xe9] ++ [0, 0, 0, 0]).length = 5) hjkSlice1
          have hfixPair :
              shiftFixups off (encodeTerminatorK (.branch producer args condition yes no .rel32)).fixups =
                [{ offset := (off + psz) + 2, target := .block yes }] ++
                [{ offset := (off + psz + 6) + 1, target := .block no }] := by
            simp only [encodeTerminatorK, ChunkK.append, rel32K, encodeList_jccRel32_zero,
              encodeList_jmpRel32_zero, List.length_cons, List.length_nil,
              List.nil_append, List.map_cons, List.map_nil, List.cons_append, shiftFixups, psz]
            congr 1 <;> congr 1 <;> omega
          have hresMid' :
              resolveK (layoutK (checked.program.blocks.toList.map encodeBlockK) 0)
                ([{ offset := (off + psz) + 2, target := .block yes }] ++
                 [{ offset := (off + psz + 6) + 1, target := .block no }]) text1 rels1 =
                .ok (text12, rels12) := by
            rw [← hfixPair]
            simpa [hterm, off] using hresMid
          obtain ⟨textJ, relsJ, hresJ, hresK⟩ := resolveK_append hresMid'
          have hlenJ : textJ.length = Stream.textSize checked.program :=
            (resolveK_length hresJ).trans hlen1
          have hspJ : FixupsSpaced (off + psz)
              [{ offset := (off + psz) + 2, target := .block yes }] (off + psz + 6) := by
            simp [FixupsSpaced]
          have hspK : FixupsSpaced (off + psz + 6)
              [{ offset := (off + psz + 6) + 1, target := .block no }] (off + psz + 11) := by
            simp [FixupsSpaced]
          have hpSliceJ : (textJ.drop off).take psz = encodeList producer args := by
            rw [← hpSlice1]
            exact slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspJ hresJ (Or.inl (by omega)))
          have hpSlice12 : (text12.drop off).take psz = encodeList producer args := by
            rw [← hpSliceJ]
            exact slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspK hresK (Or.inl (by omega)))
          have hpSliceFinal : (text.drop off).take psz = encodeList producer args := by
            rw [← hpSlice12]
            exact slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
          have hjSlice12 : (text12.drop (off + psz)).take 6 = (textJ.drop (off + psz)).take 6 :=
            slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspK hresK (Or.inl (by omega)))
          have hjSliceFinal : (text.drop (off + psz)).take 6 = (textJ.drop (off + psz)).take 6 := by
            rw [← hjSlice12]
            exact slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
          have hkSliceJ : (textJ.drop (off + psz + 6)).take 5 = [0xe9] ++ [0, 0, 0, 0] := by
            rw [← hkSlice1]
            exact slice_eq_of_getElem? (fun k _ =>
              resolveK_outside hspJ hresJ (Or.inr (by omega)))
          have hkSliceFinal : (text.drop (off + psz + 6)).take 5 = (text12.drop (off + psz + 6)).take 5 :=
            slice_eq_of_getElem? (fun k hk =>
              resolveK_outside hspSuf hresSuf (Or.inl (by omega)))
          have hpDec := decodeAt_of_slice ⟨⟨text⟩⟩ off psz (encodeList producer args)
            (.op producer args) (by rw [hlenFinal]; omega) hpSliceFinal
            (Encode.row_decode producer args hprow hpok)
            (by simpa [encodeOp, psz] using hpsz.1) (by simpa [encodeOp, psz] using hpsz.2)
          have hjTarget := (resolve_rel32_target (pfx := [0x0f, nearOpcode condition]) hjSlice1 hresJ
            (op := .branch condition)
            (fun d rest => by rw [← branch_bytes_eq condition d]; exact branch_decode condition d rest)
            (by simp) (by simp)).2.2.2 text (by omega) hjSliceFinal
          have hkTarget := (resolve_rel32_target (pfx := [0xe9]) hkSliceJ hresK
            (op := .jump)
            (fun d rest => by rw [← jump_bytes_eq d]; exact jump_decode d rest)
            (by decide) (by decide)).2.2.2 text (by omega) hkSliceFinal
          simp only [Stream.terminatorMatches, Stream.decodes, Output.ofLists, encodeOp, bytes_size,
            Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨hpDec, hjTarget⟩, hkTarget⟩

/-! ## Headline whole-stream soundness theorems -/

/-- Direct whole-stream soundness of raw `IxCC.X86.Encode.encode`:
every `Checked` program admitted by `Encode.encode` with valid fall-through
targets and `< 2^64` total text bytes satisfies `Stream.Valid` unconditionally,
without running translation validation. -/
theorem encode_valid {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.Valid checked.program output where
  textBound := bound
  textLength := encode_textLength encoded
  offsets := encode_offsets encoded
  relocations := encode_relocations encoded
  instruction := fun _ _ found _ _ foundInstruction =>
    encode_instructionMatches encoded found foundInstruction
  terminator := fun bi _ found =>
    encode_terminatorMatches encoded found (fall bi _ found)

/-- Direct whole-stream soundness for the kernel-style encoder `Encode.encodeK`. -/
theorem encodeK_valid {checked : Checked} {output : Output}
    (encoded : Encode.encodeK checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.Valid checked.program output :=
  encode_valid (encodeK_eq checked ▸ encoded) fall bound

/-- Direct whole-stream soundness for programs without `Reach.fall` branches. -/
theorem encode_valid_noFall {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (noFall : NoFall checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.Valid checked.program output :=
  encode_valid encoded noFall.fallValid bound

/-- Direct whole-stream soundness for `Program.encode`. -/
theorem Program.encode_valid {program : Program} {output : Output}
    (encoded : Program.encode program = .ok output)
    (fall : FallValid program)
    (bound : Stream.textSize program < UInt64.size) :
    ∃ checked : Checked, checked.program = program ∧ Stream.Valid program output := by
  unfold Program.encode at encoded
  cases hchk : program.check with
  | error e => simp [hchk, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at encoded
  | ok checked =>
      simp only [hchk, bind, Except.bind, pure, Except.pure] at encoded
      have hprog : checked.program = program := by
        unfold Program.check at hchk
        split at hchk
        · cases hchk; rfl
        · split at hchk <;> cases hchk
      refine ⟨checked, hprog, ?_⟩
      rw [← hprog] at fall bound ⊢
      exact Encode.encode_valid encoded fall bound

/-! ## Completeness of `Stream.check` / `Stream.encode` on raw encoder outputs -/

/-- `Stream.Valid` implies `Stream.check` returns `true` (completeness of the
reference stream validator). -/
theorem _root_.IxCC.X86.Stream.Valid.check_true {program : Program} {output : Output}
    {externals : Stream.ExternalTargets}
    (valid : Stream.Valid program output externals) :
    Stream.check program output externals = true := by
  simp only [Stream.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨valid.textBound, valid.textLength⟩, valid.offsets⟩, valid.relocations⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro bi hmem
  have hlt : bi < program.blocks.size := List.mem_range.mp hmem
  have hfound : program.blocks[bi]? = some program.blocks[bi] := Array.getElem?_eq_getElem hlt
  simp only [Stream.blockMatches, hfound, Bool.and_eq_true]
  refine ⟨?_, valid.terminator bi _ hfound⟩
  apply List.all_eq_true.mpr
  intro idx hidx
  have hilt : idx < program.blocks[bi].instructions.size := List.mem_range.mp hidx
  have hifound : program.blocks[bi].instructions[idx]? = some program.blocks[bi].instructions[idx] :=
    Array.getElem?_eq_getElem hilt
  simpa [hifound] using valid.instruction bi _ hfound idx _ hifound

/-- `Stream.check` always accepts raw `Encode.encode` output under `FallValid`
and `textSize < UInt64.size`. -/
theorem encode_check_true {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.check checked.program output = true :=
  (encode_valid encoded fall bound).check_true

/-- `Stream.checkIndexed` always accepts raw `Encode.encode` output under
`FallValid` and `textSize < UInt64.size`. -/
theorem encode_checkIndexed_true {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.checkIndexed checked.program output = true := by
  rw [Stream.checkIndexed_eq]
  exact encode_check_true encoded fall bound

/-- `Stream.checkK` always accepts raw `Encode.encode` output under
`FallValid` and `textSize < UInt64.size`. -/
theorem encode_checkK_true {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.checkK checked.program output = true := by
  rw [Stream.checkK_eq]
  exact encode_check_true encoded fall bound

/-- `Stream.encode` never rejects raw `Encode.encode` output with `.invalidStream`
under `FallValid` and `textSize < UInt64.size`: it returns the exact same output
packaged as a `Stream.Certified`. -/
theorem stream_encode_of_raw {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    ∃ cert : Stream.Certified checked,
      Stream.encode checked = .ok cert ∧ cert.output = output := by
  have hacc := encode_checkIndexed_true encoded fall bound
  refine ⟨⟨output, Stream.checkIndexed_sound hacc⟩, ?_, rfl⟩
  simp [Stream.encode, encoded, hacc, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- `Stream.encodeK` agrees with raw `Encode.encodeK` under `FallValid` and
`textSize < UInt64.size`. -/
theorem stream_encodeK_of_raw {checked : Checked} {output : Output}
    (encoded : Encode.encodeK checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    ∃ cert : Stream.Certified checked,
      Stream.encodeK checked = .ok cert ∧ cert.output = output := by
  rw [Stream.encodeK_eq]
  exact stream_encode_of_raw (encodeK_eq checked ▸ encoded) fall bound

/-! ## Direct byte-level execution soundness for raw `Encode.encode` -/

/-- Single linear instruction step agreement directly on raw `Encode.encode` output. -/
theorem encode_linear_step {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (runtime : Runtime) (machine : Machine) (running : machine.status = .running)
    (base rip : Word) (flags : ByteEval.Flags)
    (atPC : Stream.AtPC checked.program base machine.pc rip)
    {block : Block} {instruction : Instr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some instruction)
    (linear : Encode.linearInstruction instruction = true) :
    Stream.LinearResult checked.program base machine (step runtime checked machine)
      (ByteEval.step output.text base ⟨machine.core, rip, flags⟩) :=
  Stream.linear_step (encode_valid encoded fall bound) runtime machine running base rip flags
    atPC found foundInstruction linear

/-- Whole-program byte-level execution simulation for call-free runs directly on
raw `Encode.encode` output (without running `Stream.encode` validation). -/
theorem encode_run_to_return {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (free : Stream.CallFree checked.program)
    (runtime : Runtime) (base : Word) (fuel : Nat) (machine : Machine) (state : ByteEval.State)
    (related : Stream.RunningAt checked.program base machine state)
    {after : Machine} {result returnAddress : Word}
    (execution : run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalState, 0 < count ∧ count ≤ 3 * fuel ∧
      ByteEval.run output.text base count state = .ok finalState ∧
      Stream.Returned after.core returnAddress finalState :=
  Stream.run_to_return (encode_valid encoded fall bound) free runtime base fuel machine state
    related execution halted slot

/-- Whole-program byte-level execution simulation with internal calls, `fused`,
`chain`, and `unwind` directly on raw `Encode.encode` output (without running
`Stream.encode` validation). -/
theorem encode_run_with_calls {checked : Checked} {output : Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (runtime : Runtime) (base : Word) (fuel : Nat) (holes : Stream.Holes)
    (machine : Machine) (state : ByteEval.State)
    (related : Stream.Related checked.program base holes machine state)
    (safe : Stream.SafeTrace runtime checked fuel holes machine)
    {after : Machine} {result returnAddress : Word}
    (execution : run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalHoles finalState, 0 < count ∧ count ≤ maxChain * fuel ∧
      ByteEval.run output.text base count state = .ok finalState ∧
      finalState.rip = returnAddress ∧
      Stream.CoreRelated checked.program base finalHoles []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core :=
  Stream.run_with_calls (encode_valid encoded fall bound) runtime base fuel holes machine state
    related safe execution halted slot

/-! ## Axiom fences -/

/-- info: 'IxCC.X86.Encode.fallValid_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.fallValid_sound

/-- info: 'IxCC.X86.Encode.encode_textLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_textLength

/-- info: 'IxCC.X86.Encode.encode_offsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_offsets

/-- info: 'IxCC.X86.Encode.encode_relocations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_relocations

/-- info: 'IxCC.X86.Encode.encode_instructionMatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_instructionMatches

/-- info: 'IxCC.X86.Encode.encode_terminatorMatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_terminatorMatches

/-- info: 'IxCC.X86.Encode.encode_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_valid

/-- info: 'IxCC.X86.Encode.encodeK_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encodeK_valid

/-- info: 'IxCC.X86.Encode.encode_valid_noFall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_valid_noFall

/-- info: 'IxCC.X86.Encode.Program.encode_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.Program.encode_valid

/-- info: 'IxCC.X86.Stream.Valid.check_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Stream.Valid.check_true

/-- info: 'IxCC.X86.Encode.encode_check_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_check_true

/-- info: 'IxCC.X86.Encode.encode_checkIndexed_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_checkIndexed_true

/-- info: 'IxCC.X86.Encode.encode_checkK_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_checkK_true

/-- info: 'IxCC.X86.Encode.stream_encode_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.stream_encode_of_raw

/-- info: 'IxCC.X86.Encode.stream_encodeK_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.stream_encodeK_of_raw

/-- info: 'IxCC.X86.Encode.encode_linear_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_linear_step

/-- info: 'IxCC.X86.Encode.encode_run_to_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_run_to_return

/-- info: 'IxCC.X86.Encode.encode_run_with_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Encode.encode_run_with_calls

end IxCC.X86.Encode
