import IxCC.X86.Compact
import IxCC.X86.ObjectExecution

/-!
# Soundness proofs for compact x86-64 streams (`rel8` jumps/branches and aligned multi-byte NOPs)

This module proves:

1. **Default-plan reduction**: `StreamCompact.checkWith` and
   `EncodeCompact.encodeWith` under `EncodingPlan.default` reduce identically
   to `Stream.check` and `Encode.encode`.
2. **Canonical multi-byte NOP execution**: every valid canonical NOP pad
   (`nopPadMatches`) executes in `(nopLengths pad).length` byte steps, advancing
   `rip` by `pad` bytes with unchanged `core` and `flags`.
3. **Control-transfer simulation**: short `rel8` jumps (`EB ib`), short `rel8`
   branches (`70+cc ib`), `rel32` jumps/branches, and fall-through branches
   entering aligned blocks (executing the target's NOP pad) all match the typed
   machine's target block entry.
4. **Whole-stream & whole-ELF-object soundness**:
   - `StreamCompact.run_to_return_compact` (call-free terminating runs)
   - `StreamCompact.run_with_calls_compact` (nested calls, `fused`, `unwind`,
     under `Stream.SafeTrace`)
   - `ObjectEval.run_from_typed_compact` and `ObjectEval.run_with_calls_compact`
     (composing `StreamCompact.Valid` with `ELF.Valid`).
-/

namespace IxCC.X86.Compact

open IxCC.X86

theorem maxPadSteps_ge (plan : EncodingPlan) (index : Nat) :
    (nopLengths (plan.at index).padBefore).length ≤ maxPadSteps plan := by
  have foldl_ge : ∀ (xs : List BlockEnc) (init : Nat),
      init ≤ xs.foldl (fun acc enc => max acc (nopLengths enc.padBefore).length) init := by
    intro xs
    induction xs with
    | nil => intro init; exact Nat.le_refl _
    | cons x xs ih =>
      intro init
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have foldl_mem : ∀ (xs : List BlockEnc) (init : Nat) {e : BlockEnc},
      e ∈ xs → (nopLengths e.padBefore).length ≤
        xs.foldl (fun acc enc => max acc (nopLengths enc.padBefore).length) init := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro init e hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_ge xs _)
      · exact ih _ htail
  unfold maxPadSteps
  rw [← Array.foldl_toList]
  unfold EncodingPlan.at
  cases h : plan.blocks[index]? with
  | none => simp [nopLengths_zero]
  | some enc =>
    simp only [Option.getD_some]
    have hlt : index < plan.blocks.size := (Array.getElem?_eq_some_iff.mp h).1
    have heq : plan.blocks[index] = enc := (Array.getElem?_eq_some_iff.mp h).2
    have hmem : enc ∈ plan.blocks.toList := by
      rw [← heq]
      exact Array.getElem_mem_toList hlt
    exact foldl_mem plan.blocks.toList 0 hmem

/-- Executing any canonical multi-byte NOP row (`2 ≤ k ≤ 9`) leaves `core`
and `flags` unchanged and advances `rip` by `k` bytes. -/
theorem execute_nopRow {k : Nat} (lo : 2 ≤ k) (hi : k ≤ 9) (state : ByteEval.State) :
    ByteEval.execute ⟨nopOperation k, k⟩ state = .ok { state with rip := state.rip + UInt64.ofNat k } := by
  have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Encode.execute_nop2 state
  · exact Encode.execute_nopM32 _ 3 state
  · exact Encode.execute_nopM16 _ 4 state
  · exact Encode.execute_nopM16 _ 5 state
  · exact Encode.execute_nopM16 _ 6 state
  · exact Encode.execute_nopM32 _ 7 state
  · exact Encode.execute_nopM32 _ 8 state
  · exact Encode.execute_nopM16 _ 9 state

end IxCC.X86.Compact

/-! ## Default-plan equivalence for `EncodeCompact` -/

namespace IxCC.X86.EncodeCompact

open IxCC.X86 IxCC.X86.Encode IxCC.X86.Compact

theorem Chunk.ofEncode_append (left right : Encode.Chunk) :
    Chunk.append (Chunk.ofEncode left) (Chunk.ofEncode right) = Chunk.ofEncode (Encode.Chunk.append left right) := by
  simp [Chunk.append, Chunk.ofEncode, Encode.Chunk.append, Array.map_append, Array.map_map, Function.comp_def]

theorem encodeTerminatorWith_default (terminator : Terminator) :
    encodeTerminatorWith {} terminator = Chunk.ofEncode (Encode.encodeTerminator terminator) := by
  cases terminator with
  | jump _ | tailCall _ | ret =>
      simp [encodeTerminatorWith, Encode.encodeTerminator, rel32Chunk, Chunk.ofEncode, Chunk.raw, Encode.Chunk.raw]
  | externBlob _ =>
      simp [encodeTerminatorWith, Encode.encodeTerminator, Chunk.ofEncode, Chunk.raw, Encode.Chunk.raw]
  | branch _ _ _ _ _ reach =>
      cases reach <;>
        simp [encodeTerminatorWith, Encode.encodeTerminator, rel32Chunk,
          Chunk.ofEncode, Chunk.raw, Encode.Chunk.raw, Chunk.append, Encode.Chunk.append, Array.map_map,
          Function.comp_def]

theorem encodeBlockWith_default (block : Block) :
    encodeBlockWith {} block = Chunk.ofEncode (Encode.encodeBlock block) := by
  unfold encodeBlockWith Encode.encodeBlock
  dsimp only
  have hfold : ∀ (xs : List Instr) (acc : Encode.Chunk),
      xs.foldl (fun output instruction => Chunk.append output (Chunk.ofEncode (encodeInstr instruction)))
          (Chunk.ofEncode acc) =
        Chunk.ofEncode (xs.foldl (fun output instruction => Encode.Chunk.append output (encodeInstr instruction)) acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, Chunk.ofEncode_append, ih]
  have hpad : Chunk.raw (nopPadBytes 0) = Chunk.ofEncode Encode.Chunk.empty := by
    simp [nopPadBytes_zero, Chunk.raw, Chunk.ofEncode, Encode.Chunk.empty]
  rw [hpad, ← Array.foldl_toList, ← Array.foldl_toList, hfold, encodeTerminatorWith_default, Chunk.ofEncode_append]

private theorem layoutSlots_ofEncode (chunks : Array Encode.Chunk) :
    layoutSlots (chunks.map Chunk.ofEncode) = Encode.layout chunks := by
  unfold layoutSlots Encode.layout
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, pure_bind]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  suffices ∀ (xs : List Encode.Chunk) (st : Array Nat × Nat),
      (xs.map Chunk.ofEncode).foldl (fun r c => (r.1.push r.2, r.2 + c.bytes.size)) st =
        xs.foldl (fun r c => (r.1.push r.2, r.2 + c.bytes.size)) st by
    exact congrArg Prod.fst (this chunks.toList (#[], 0))
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro st
    simp only [List.map_cons, List.foldl_cons, Chunk.ofEncode]
    exact ih _

private theorem layout_size (chunks : Array Encode.Chunk) :
    (Encode.layout chunks).size = chunks.size := by
  unfold Encode.layout
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, pure_bind]
  change (chunks.foldl (fun r c => (r.1.push r.2, r.2 + c.bytes.size)) (#[], 0)).1.size = chunks.size
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List Encode.Chunk) (offsets : Array Nat) (cursor : Nat),
      (xs.foldl (fun r c => (r.1.push r.2, r.2 + c.bytes.size)) (offsets, cursor)).1.size =
        offsets.size + xs.length by
    simpa using this chunks.toList #[] 0
  intro xs
  induction xs with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro offsets cursor
    simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]
    omega

private theorem concatenateChunks_ofEncode (chunks : Array Encode.Chunk) :
    concatenateChunks (chunks.map Chunk.ofEncode) = Encode.concatenate chunks := by
  unfold concatenateChunks Encode.concatenate
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  suffices ∀ (xs : List Encode.Chunk) (acc : ByteArray),
      (xs.map Chunk.ofEncode).foldl (fun output c => output ++ c.bytes) acc =
        xs.foldl (fun output c => output ++ c.bytes) acc by
    exact this chunks.toList ByteArray.empty
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, Chunk.ofEncode]
    exact ih _

private def liftFixup (f : Encode.Fixup) : Fixup :=
  { offset := f.offset, width := .rel32, target := f.target }

private theorem locatedCompactFixups_ofEncode (chunks : Array Encode.Chunk) (offsets : Array Nat) :
    locatedCompactFixups (chunks.map Chunk.ofEncode) offsets =
      (Encode.locatedFixups chunks offsets).map liftFixup := by
  unfold locatedCompactFixups Encode.locatedFixups
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure,
    Array.size_map]
  change (List.range chunks.size).foldl
      (fun b a => Array.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) b
        (chunks.map Chunk.ofEncode)[a]!.fixups) #[] =
    ((List.range chunks.size).foldl
      (fun b a => Array.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) b
        chunks[a]!.fixups) #[]).map liftFixup
  suffices ∀ (indices : List Nat) (acc : Array Encode.Fixup),
      indices.foldl
        (fun b a => Array.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) b
          (chunks.map Chunk.ofEncode)[a]!.fixups)
        (acc.map liftFixup) =
      (indices.foldl
        (fun b a => Array.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) b
          chunks[a]!.fixups)
        acc).map liftFixup by
    simpa using this (List.range chunks.size) #[]
  intro indices
  induction indices with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hinner :
        Array.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) (acc.map liftFixup)
          (chunks.map Chunk.ofEncode)[a]!.fixups =
        (Array.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) acc
          chunks[a]!.fixups).map liftFixup := by
      have hfix : (chunks.map Chunk.ofEncode)[a]!.fixups = chunks[a]!.fixups.map liftFixup := by
        by_cases h : a < chunks.size
        · simp [h, Chunk.ofEncode, liftFixup]
        · have h1 : (chunks.map Chunk.ofEncode)[a]? = none := Array.getElem?_eq_none (by simp; omega)
          have h2 : chunks[a]? = none := Array.getElem?_eq_none (by omega)
          simp only [getElem!_def, h1, h2]
          change (#[] : Array Fixup) = Array.map liftFixup (#[] : Array Encode.Fixup)
          simp
      rw [hfix, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
      suffices ∀ (fs : List Encode.Fixup) (s : Array Encode.Fixup),
          (fs.map liftFixup).foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset })
            (s.map liftFixup) =
          (fs.foldl (fun b f => b.push { f with offset := offsets[a]! + f.offset }) s).map liftFixup by
        exact this chunks[a]!.fixups.toList acc
      intro fs
      induction fs with
      | nil => intro _; rfl
      | cons f fs ihf =>
        intro s
        simp only [List.map_cons, List.foldl_cons]
        have hpush : (s.map liftFixup).push { liftFixup f with offset := offsets[a]! + (liftFixup f).offset } =
            (s.push { f with offset := offsets[a]! + f.offset }).map liftFixup := by
          simp [Array.map_push, liftFixup]
        rw [hpush]
        exact ihf _
    rw [hinner]
    exact ih _

private theorem forIn_map_eq {α β σ ε : Type} (f : α → β)
    (g : β → σ → Except ε (ForInStep σ)) (h : α → σ → Except ε (ForInStep σ))
    (heq : ∀ a s, g (f a) s = h a s) (xs : List α) (init : σ) :
    forIn (m := Except ε) (xs.map f) init g = forIn (m := Except ε) xs init h := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.forIn_cons, heq x init]
    cases h x init with
    | error e => rfl
    | ok step =>
      cases step with
      | done s => rfl
      | yield s => exact ih s

/-- Under the default plan (`EncodingPlan.default`), `EncodeCompact.encodeWith`
produces the exact same result as `Encode.encode`. -/
theorem encodeWith_default (checked : Checked) (n : Nat) :
    encodeWith checked (.default n) = Encode.encode checked := by
  unfold encodeWith Encode.encode
  dsimp only
  have hno1 : ((List.range checked.program.blocks.size).any fun index =>
      ((EncodingPlan.default n).at index).padBefore == 1) = false := by
    simp
  rw [hno1]
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  have hchunks :
      ((List.range checked.program.blocks.size).toArray.map fun index =>
        encodeBlockWith ((EncodingPlan.default n).at index) checked.program.blocks[index]!) =
      (checked.program.blocks.map Encode.encodeBlock).map Chunk.ofEncode := by
    apply Array.ext_getElem?
    intro i
    by_cases h : i < checked.program.blocks.size
    · simp [h, encodeBlockWith_default]
    · simp [h]
  rw [hchunks, layoutSlots_ofEncode, concatenateChunks_ofEncode, locatedCompactFixups_ofEncode]
  have hoff :
      ((List.range checked.program.blocks.size).toArray.map fun index =>
        (Encode.layout (checked.program.blocks.map Encode.encodeBlock))[index]! +
          ((EncodingPlan.default n).at index).padBefore) =
      Encode.layout (checked.program.blocks.map Encode.encodeBlock) := by
    have hsize : (Encode.layout (checked.program.blocks.map Encode.encodeBlock)).size =
        checked.program.blocks.size := by
      rw [layout_size, Array.size_map]
    apply Array.ext_getElem?
    intro i
    by_cases h : i < checked.program.blocks.size
    · have hlt : i < (Encode.layout (checked.program.blocks.map Encode.encodeBlock)).size := by omega
      simp [getElem!_def, hlt, h]
    · have hnone2 : (Encode.layout (checked.program.blocks.map Encode.encodeBlock))[i]? = none :=
        Array.getElem?_eq_none (by omega)
      simp [hnone2, h]
  rw [hoff]
  generalize Encode.layout (checked.program.blocks.map Encode.encodeBlock) = offsets
  generalize Encode.locatedFixups (checked.program.blocks.map Encode.encodeBlock) offsets = fixups
  generalize Encode.concatenate (checked.program.blocks.map Encode.encodeBlock) = text0
  rw [← Array.forIn_toList, ← Array.forIn_toList, Array.toList_map]
  congr 1
  apply forIn_map_eq
  intro ⟨off, tgt⟩ s
  cases tgt <;> simp only [liftFixup] <;> rfl

end IxCC.X86.EncodeCompact

/-! ## Compact stream soundness and whole-program simulation (`StreamCompact`) -/

namespace IxCC.X86.StreamCompact

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream

attribute [local simp] pure Except.pure Functor.map Except.map bind Except.bind

/-! ### Default-plan reduction -/

private theorem expectedRelocationsWith_default (program : Program) (n : Nat) :
    expectedRelocationsWith program (.default n) = expectedRelocations program := by
  simp only [expectedRelocationsWith, expectedRelocations, blockStartWith_default]
  rfl

private theorem instructionMatchesWith_default (program : Program) (n : Nat) (text : ByteArray)
    (externals : ExternalTargets) (off : Nat) (instr : Instr) :
    instructionMatchesWith program (.default n) text externals off instr =
      instructionMatches program text externals off instr := by
  cases instr <;>
    simp only [instructionMatchesWith, instructionMatches, targets32, targets, blockStartWith_default] <;>
    rfl

private theorem terminatorMatchesWith_default (program : Program) (n : Nat) (text : ByteArray)
    (off : Nat) (term : Terminator) :
    terminatorMatchesWith program (.default n) {} text off term =
      terminatorMatches program text off term := by
  cases term with
  | branch _ _ _ _ _ reach =>
    cases reach <;>
      simp only [terminatorMatchesWith, terminatorMatches, targets32, targets, fallsWith, falls,
        blockStartWith_default, slotOffsetWith_default, Bool.false_eq_true, ↓reduceIte]
  | _ =>
    simp only [terminatorMatchesWith, terminatorMatches, targets32, targets, blockStartWith_default,
      Bool.false_eq_true, ↓reduceIte]

theorem checkWith_default (program : Program) (n : Nat) (output : Encode.Output)
    (externals : ExternalTargets := unresolved) :
    checkWith program (.default n) output externals = Stream.check program output externals := by
  have hblk : blockMatchesWith program (.default n) output externals =
      blockMatches program output externals := by
    funext bi
    unfold blockMatchesWith blockMatches
    cases found : program.blocks[bi]? with
    | none => rfl
    | some block =>
      have hpad : nopPadMatches output.text (slotOffsetWith program (.default n) bi) 0 = true := by
        simp [nopPadMatches, nopLengthsMatch]
      simp only [EncodingPlan.at_default, hpad, Bool.true_and, blockStartWith_default,
        terminatorMatchesWith_default]
      congr 1
      apply congrArg (List.all (List.range block.instructions.size))
      funext idx
      cases block.instructions[idx]? <;> simp only [instructionMatchesWith_default]
  simp only [checkWith, Stream.check, textSizeWith_default, blockOffsetsWith_default,
    expectedRelocationsWith_default, hblk]

theorem Valid.of_stream {program : Program} {n : Nat} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Stream.Valid program output externals) :
    Valid program (.default n) output externals := by
  refine ⟨by simpa [textSizeWith_default] using valid.textBound,
    by simpa [textSizeWith_default] using valid.textLength,
    by simpa [blockOffsetsWith_default] using valid.offsets,
    by rw [expectedRelocationsWith_default]; exact valid.relocations,
    ?_, ?_, ?_, ?_⟩
  · intro bi _
    simp [nopPadMatches, nopLengthsMatch]
  · intro bi _ _ hfall
    simp at hfall
  · intro bi block found idx instr foundInstr
    rw [blockStartWith_default, instructionMatchesWith_default]
    exact valid.instruction bi block found idx instr foundInstr
  · intro bi block found
    rw [EncodingPlan.at_default, blockStartWith_default, terminatorMatchesWith_default]
    exact valid.terminator bi block found

theorem Valid.to_stream {program : Program} {n : Nat} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid program (.default n) output externals) :
    Stream.Valid program output externals := by
  refine ⟨by simpa [textSizeWith_default] using valid.textBound,
    by simpa [textSizeWith_default] using valid.textLength,
    by simpa [blockOffsetsWith_default] using valid.offsets,
    by rw [← expectedRelocationsWith_default program n]; exact valid.relocations,
    ?_, ?_⟩
  · intro bi block found idx instr foundInstr
    have h := valid.instruction bi block found idx instr foundInstr
    rwa [blockStartWith_default, instructionMatchesWith_default] at h
  · intro bi block found
    have h := valid.terminator bi block found
    rwa [EncodingPlan.at_default, blockStartWith_default, terminatorMatchesWith_default] at h

/-! ### Multi-byte canonical NOP pad execution -/

theorem nopLengths_run {text : ByteArray} {base : Word} :
    ∀ (lens : List Nat) (offset : Nat) (state : ByteEval.State),
      (∀ len ∈ lens, 2 ≤ len ∧ len ≤ 9) →
      nopLengthsMatch decodes text offset lens = true →
      state.rip = base + UInt64.ofNat offset →
      offset + lens.sum < UInt64.size →
      ByteEval.run text base lens.length state =
        .ok { state with rip := base + UInt64.ofNat (offset + lens.sum) }
  | [], offset, state, _, _, hrip, _ => by
      rcases state with ⟨c, r, f⟩
      simp only [List.length_nil, ByteEval.run, List.sum_nil, Nat.add_zero] at hrip ⊢
      rw [hrip]
  | len :: rest, offset, state, hbounds, hmatch, hrip, hbound => by
      simp only [nopLengthsMatch, Bool.and_eq_true, decodes, beq_iff_eq] at hmatch
      obtain ⟨hdec, hrest⟩ := hmatch
      have ⟨hlo, hhi⟩ := hbounds len (by simp)
      have hstep : ByteEval.step text base state =
          .ok { state with rip := base + UInt64.ofNat (offset + len) } := by
        rw [step_decoded hrip (by simp only [List.sum_cons] at hbound; omega) hdec,
          execute_nopRow hlo hhi state]
        simp [hrip, UInt64.ofNat_add, UInt64.add_assoc]
      have htail := nopLengths_run rest (offset + len)
        { state with rip := base + UInt64.ofNat (offset + len) }
        (fun x hx => hbounds x (by simp [hx]))
        hrest rfl (by simp only [List.sum_cons] at hbound; omega)
      simp only [List.length_cons, ByteEval.run, hstep, bind, Except.bind, List.sum_cons]
      simpa [Nat.add_assoc] using htail

/-- Executing a verified `pad`-byte canonical multi-byte NOP sequence advances
`rip` from `base + offset` to `base + (offset + pad)` in `(nopLengths pad).length`
byte steps with unchanged `core` and `flags`. -/
theorem nopPad_run {text : ByteArray} {base : Word} {offset pad : Nat} {state : ByteEval.State}
    (hmatch : nopPadMatches text offset pad = true)
    (hrip : state.rip = base + UInt64.ofNat offset)
    (hbound : offset + pad < UInt64.size) :
    ByteEval.run text base (nopLengths pad).length state =
      .ok { state with rip := base + UInt64.ofNat (offset + pad) } := by
  simp only [nopPadMatches, Bool.and_eq_true, decide_eq_true_eq] at hmatch
  obtain ⟨hne, hlens⟩ := hmatch
  have hsum := nopLengths_sum pad hne
  have hrun := nopLengths_run (nopLengths pad) offset state
    (fun len hmem => nopLengths_bounds pad hmem) hlens hrip (by omega)
  rwa [hsum] at hrun

/-! ### Control-transfer soundness under an `EncodingPlan` -/

theorem targets32_sound {program : Program} {plan : EncodingPlan} {text : ByteArray} {offset length : Nat}
    {operation : Imm32 → Decode.Operation} {target : BlockId}
    (accepted : targets32 program plan text offset operation length target = true) :
    target.toNat < program.blocks.size ∧
      Encode.fitsSigned32 ((blockStartWith program plan target.toNat : Int) - (offset + length)) = true ∧
      Decode.decodeAt text offset =
        some ⟨operation (displacement (offset + length) (blockStartWith program plan target.toNat)), length⟩ := by
  simpa only [targets32, decodes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using accepted

theorem targets8_sound {program : Program} {plan : EncodingPlan} {text : ByteArray} {offset : Nat}
    {operation : UInt8 → Decode.Operation} {target : BlockId}
    (accepted : targets8 program plan text offset operation target = true) :
    target.toNat < program.blocks.size ∧
      Encode.fitsSigned8 ((blockStartWith program plan target.toNat : Int) - (offset + 2)) = true ∧
      Decode.decodeAt text offset =
        some ⟨operation (displacement8 (offset + 2) (blockStartWith program plan target.toNat)), 2⟩ := by
  simpa only [targets8, decodes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using accepted

theorem fallsWith_sound {program : Program} {plan : EncodingPlan} {offset : Nat} {target : BlockId}
    (accepted : fallsWith program plan offset target = true) :
    target.toNat < program.blocks.size ∧ slotOffsetWith program plan target.toNat = offset := by
  simpa only [fallsWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using accepted

theorem jump32_compact_at {program : Program} {plan : EncodingPlan} {text : ByteArray} {offset : Nat}
    {target : BlockId} (accepted : targets32 program plan text offset .jump 5 target = true)
    (base : Word) (state : ByteEval.State)
    (address : state.rip = base + UInt64.ofNat offset) (bound : offset < UInt64.size) :
    ByteEval.step text base state =
      .ok { state with rip := base + UInt64.ofNat (blockStartWith program plan target.toNat) } := by
  obtain ⟨_, fits, fetched⟩ := targets32_sound accepted
  rw [step_decoded address bound fetched]
  have resolved := Encode.relative_resolves_base base (offset + 5) (blockStartWith program plan target.toNat) fits
  change Except.ok { state with
    rip := ByteEval.relative (state.rip + 5) (displacement (offset + 5) (blockStartWith program plan target.toNat)) } = _
  have nextAddress : state.rip + 5 = base + UInt64.ofNat (offset + 5) := by
    simp [address, UInt64.ofNat_add, UInt64.add_assoc]
  rw [nextAddress]
  change Except.ok { state with
    rip := ByteEval.relative (base + UInt64.ofNat (offset + 5))
      (Int32.ofInt ((blockStartWith program plan target.toNat : Int) - ((offset + 5 : Nat) : Int))).toUInt32 } = _
  rw [resolved]

theorem jump8_compact_at {program : Program} {plan : EncodingPlan} {text : ByteArray} {offset : Nat}
    {target : BlockId} (accepted : targets8 program plan text offset .jump8 target = true)
    (base : Word) (state : ByteEval.State)
    (address : state.rip = base + UInt64.ofNat offset) (bound : offset < UInt64.size) :
    ByteEval.step text base state =
      .ok { state with rip := base + UInt64.ofNat (blockStartWith program plan target.toNat) } := by
  obtain ⟨_, fits, fetched⟩ := targets8_sound accepted
  rw [step_decoded address bound fetched, Encode.execute_jump8]
  have resolved := Encode.relative8_resolves_base base (offset + 2) (blockStartWith program plan target.toNat) fits
  have nextAddress : state.rip + UInt64.ofNat 2 = base + UInt64.ofNat (offset + 2) := by
    simp [address, UInt64.ofNat_add, UInt64.add_assoc]
  rw [nextAddress]
  change Except.ok { state with
    rip := ByteEval.relative8 (base + UInt64.ofNat (offset + 2))
      (Encode.signed8Byte ((blockStartWith program plan target.toNat : Int) - ((offset + 2 : Nat) : Int))) } = _
  rw [resolved]

/-- Unified branch execution lemma covering all `rel8`/`rel32` and `.rel32`/`.fall`
combinations, including executing the target's multi-byte NOP alignment pad on
fall-through into an aligned block. -/
theorem branch_compact_at {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid program plan output externals)
    {enc : BlockEnc} {offset : Nat} {producer : Op} {args : List Arg}
    {condition : Condition} {yes no : BlockId} {reach : Reach}
    (accepted : terminatorMatchesWith program plan enc output.text offset
      (.branch producer args condition yes no reach) = true)
    (linear : producer.linear = true)
    (base : Word) (state : ByteEval.State)
    (address : state.rip = base + UInt64.ofNat offset)
    (bound : offset + terminatorSizeWith enc (.branch producer args condition yes no reach) ≤ textSizeWith program plan)
    {core : Core} {flags : ByteEval.Flags}
    (produced : producer.exec args state.core state.flags = .ok (core, flags)) {take : Bool}
    (tested : flags.test condition = some take) :
    ∃ count, 0 < count ∧ count ≤ 3 + maxPadSteps plan ∧
      ByteEval.run output.text base count state =
        .ok { core, flags, rip := base + UInt64.ofNat (blockStartWith program plan (if take then yes else no).toNat) } := by
  have textBound := valid.textBound
  let size := (Encode.encodeOp producer args).size
  let jccLen := if enc.jccShort then 2 else 6
  let middle : ByteEval.State := { core, flags, rip := base + UInt64.ofNat (offset + size) }
  have jcc_step : ∀ (jccOk : (if enc.jccShort then targets8 program plan output.text (offset + size) (.branch8 condition) yes
        else targets32 program plan output.text (offset + size) (.branch condition) 6 yes) = true),
      offset + size < UInt64.size →
      ByteEval.step output.text base middle =
        .ok { middle with
          rip := if take then base + UInt64.ofNat (blockStartWith program plan yes.toNat)
            else base + UInt64.ofNat (offset + size + jccLen) } := by
    intro jccOk hsmall
    cases hj : enc.jccShort with
    | true =>
      simp only [hj, ↓reduceIte] at jccOk
      obtain ⟨_, fits, fetched⟩ := targets8_sound jccOk
      rw [step_decoded (state := middle) rfl hsmall fetched, Encode.execute_branch8]
      change (match flags.test condition with | none => _ | some take => _) = _
      rw [tested]
      have resolved := Encode.relative8_resolves_base base (offset + size + 2)
        (blockStartWith program plan yes.toNat) fits
      have nextAddr : middle.rip + UInt64.ofNat 2 = base + UInt64.ofNat (offset + size + 2) := by
        simp [middle, UInt64.ofNat_add, UInt64.add_assoc]
      simp only [nextAddr, displacement8, resolved, jccLen, hj, ↓reduceIte]
    | false =>
      simp only [hj, Bool.false_eq_true, ↓reduceIte] at jccOk
      obtain ⟨_, fits, fetched⟩ := targets32_sound jccOk
      rw [step_decoded (state := middle) rfl hsmall fetched, Encode.execute_branch]
      change (match flags.test condition with | none => _ | some take => _) = _
      rw [tested]
      have resolved := Encode.relative_resolves_base base (offset + size + 6)
        (blockStartWith program plan yes.toNat) fits
      have nextAddr : middle.rip + UInt64.ofNat 6 = base + UInt64.ofNat (offset + size + 6) := by
        simp [middle, UInt64.ofNat_add, UInt64.add_assoc]
      simp only [nextAddr, displacement, resolved, jccLen, hj, Bool.false_eq_true, ↓reduceIte]
  cases reach with
  | rel32 =>
    simp only [terminatorMatchesWith, Bool.and_eq_true, and_assoc] at accepted
    obtain ⟨producerAccepted, jccAccepted, jmpAccepted⟩ := accepted
    have producerFetched : Decode.decodeAt output.text offset = some ⟨.op producer args, size⟩ := by
      simpa [decodes, beq_iff_eq, size] using producerAccepted
    have hterm : offset + size + jccLen + (if enc.jmpShort then 2 else 5) ≤ textSizeWith program plan := by
      simp only [terminatorSizeWith] at bound; omega
    have first : ByteEval.step output.text base state = .ok middle := by
      rw [step_decoded address (by omega) producerFetched, Encode.producer_step linear _ state produced]
      simp [middle, address, UInt64.ofNat_add, UInt64.add_assoc]
    have second := jcc_step jccAccepted (by omega)
    cases take with
    | true =>
      refine ⟨2, by omega, by omega, ?_⟩
      simp only [ByteEval.run, first, second, ↓reduceIte, bind, Except.bind, middle]
    | false =>
      let afterJcc : ByteEval.State := { middle with rip := base + UInt64.ofNat (offset + size + jccLen) }
      have third : ByteEval.step output.text base afterJcc =
          .ok { afterJcc with rip := base + UInt64.ofNat (blockStartWith program plan no.toNat) } := by
        cases hjp : enc.jmpShort with
        | true =>
          simp only [hjp, ↓reduceIte] at jmpAccepted
          exact jump8_compact_at jmpAccepted base afterJcc rfl (by omega)
        | false =>
          simp only [hjp, Bool.false_eq_true, ↓reduceIte] at jmpAccepted
          exact jump32_compact_at jmpAccepted base afterJcc rfl (by omega)
      refine ⟨3, by omega, by omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, ByteEval.run, first, second, bind, Except.bind, third, afterJcc, middle]
  | fall =>
    simp only [terminatorMatchesWith, Bool.and_eq_true, and_assoc] at accepted
    obtain ⟨producerAccepted, jccAccepted, noFalls⟩ := accepted
    have producerFetched : Decode.decodeAt output.text offset = some ⟨.op producer args, size⟩ := by
      simpa [decodes, beq_iff_eq, size] using producerAccepted
    have hterm : offset + size + jccLen ≤ textSizeWith program plan := by
      simp only [terminatorSizeWith] at bound; omega
    have first : ByteEval.step output.text base state = .ok middle := by
      rw [step_decoded address (by omega) producerFetched, Encode.producer_step linear _ state produced]
      simp [middle, address, UInt64.ofNat_add, UInt64.add_assoc]
    have second := jcc_step jccAccepted (by omega)
    cases take with
    | true =>
      refine ⟨2, by omega, by omega, ?_⟩
      simp only [ByteEval.run, first, second, ↓reduceIte, bind, Except.bind, middle]
    | false =>
      obtain ⟨noBound, noSlot⟩ := fallsWith_sound noFalls
      have hpad := valid.pad no.toNat noBound
      have hnoBlock : program.blocks[no.toNat]? = some program.blocks[no.toNat] := Array.getElem?_eq_getElem noBound
      have hstartLt := valid.blockStartWith_lt hnoBlock
      have hpadSteps := maxPadSteps_ge plan no.toNat
      let afterJcc : ByteEval.State := { middle with rip := base + UInt64.ofNat (slotOffsetWith program plan no.toNat) }
      have hpadRun := nopPad_run (base := base) (state := afterJcc) hpad rfl
        (by unfold blockStartWith at hstartLt; omega)
      refine ⟨2 + (nopLengths (plan.at no.toNat).padBefore).length, by omega, by omega, ?_⟩
      rw [byte_run_add]
      have htwo : ByteEval.run output.text base 2 state = .ok afterJcc := by
        simp only [ByteEval.run, first, second, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
          noSlot, afterJcc, size, jccLen]
      rw [htwo]
      simpa [blockStartWith, afterJcc, middle] using hpadRun

/-! ### Linear instruction and call-free whole-stream soundness (`run_to_return_compact`) -/

def AtPCWith (program : Program) (plan : EncodingPlan) (base : Word) (pc : PC) (rip : Word) : Prop :=
  ∃ offset, pcOffsetWith? program plan pc = some offset ∧ rip = base + UInt64.ofNat offset

theorem AtPCWith.offset {program : Program} {plan : EncodingPlan} {base rip : Word} {pc : PC} {block : Block}
    (atPC : AtPCWith program plan base pc rip) (found : program.blocks[pc.block.toNat]? = some block)
    (bound : pc.offset.toNat ≤ block.instructions.size) :
    rip = base + UInt64.ofNat (blockStartWith program plan pc.block.toNat + instructionOffset block pc.offset.toNat) := by
  obtain ⟨offset, mapped, address⟩ := atPC
  simp [pcOffsetWith?, found, bound] at mapped
  subst offset
  exact address

theorem AtPCWith.small {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid program plan output externals)
    {pc : PC} {offset : Nat} (mapped : pcOffsetWith? program plan pc = some offset) :
    offset < UInt64.size := Nat.lt_trans (valid.pcOffsetWith_small mapped) valid.textBound

theorem target_entry_with {program : Program} {plan : EncodingPlan} {target : BlockId}
    (bound : target.toNat < program.blocks.size) :
    pcOffsetWith? program plan ⟨target, 0⟩ = some (blockStartWith program plan target.toNat) :=
  block_entry_with (Array.getElem?_eq_getElem bound)

theorem Valid.decode_linear {program : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid program plan output externals)
    {blockIndex index : Nat} {block : Block} {instruction : Instr}
    (found : program.blocks[blockIndex]? = some block)
    (foundInstruction : block.instructions[index]? = some instruction)
    (linear : Encode.linearInstruction instruction = true) :
    Decode.decodeAt output.text (blockStartWith program plan blockIndex + instructionOffset block index) =
      some ⟨Encode.instructionOperation instruction, instructionSize instruction⟩ := by
  have accepted := valid.instruction blockIndex block found index instruction foundInstruction
  cases instruction <;> simp_all [instructionMatchesWith, Encode.linearInstruction, decodes, beq_iff_eq]

theorem fetch_linear_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (base rip : Word) (pc : PC) (atPC : AtPCWith checked.program plan base pc rip)
    {block : Block} {instruction : Instr}
    (found : checked.program.blocks[pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[pc.offset.toNat]? = some instruction)
    (linear : Encode.linearInstruction instruction = true) :
    Decode.decodeAt output.text (rip - base).toNat =
      some ⟨Encode.instructionOperation instruction, instructionSize instruction⟩ := by
  have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
  have address := atPC.offset found (by omega)
  have mapped : pcOffsetWith? checked.program plan pc =
      some (blockStartWith checked.program plan pc.block.toNat + instructionOffset block pc.offset.toNat) := by
    simp [pcOffsetWith?, found, show pc.offset.toNat ≤ block.instructions.size by omega]
  rw [address, rip_offset _ _ (AtPCWith.small valid mapped)]
  exact valid.decode_linear found foundInstruction linear

def LinearResultWith (program : Program) (plan : EncodingPlan) (base : Word) (before after : Machine) :
    Except ByteEval.Fault ByteEval.State → Prop
  | .ok state => after.core = state.core ∧ after.status = .running ∧ AtPCWith program plan base after.pc state.rip
  | .error (.memory fault) => after = before.trap (.memoryFault fault)
  | .error (.undefinedCondition condition) => after = before.trap (.semantic (.undefinedCondition condition))
  | .error .divideError => after = before.trap (.semantic .divideError)
  | .error (.decode _) => False
  | .error (.reservedMxcsr _) => False
  | .error (.unaligned64 _) => False

theorem linear_step_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (running : machine.status = .running)
    (base rip : Word) (flags : ByteEval.Flags) (atPC : AtPCWith checked.program plan base machine.pc rip)
    {block : Block} {instruction : Instr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some instruction)
    (linear : Encode.linearInstruction instruction = true) :
    LinearResultWith checked.program plan base machine (step runtime checked machine)
      (ByteEval.step output.text base ⟨machine.core, rip, flags⟩) := by
  have fetched := fetch_linear_with valid base rip machine.pc atPC found foundInstruction linear
  have bytesStep : ByteEval.step output.text base ⟨machine.core, rip, flags⟩ =
      ByteEval.execute ⟨Encode.instructionOperation instruction, instructionSize instruction⟩ ⟨machine.core, rip, flags⟩ := by
    simp [ByteEval.step, fetched]
  have sourceStep : step runtime checked machine = executeInstr runtime checked instruction machine := by
    simp [step, running, found, foundInstruction]
  have agreement := Encode.instruction_execution instruction linear runtime checked machine rip flags (instructionSize instruction)
  have next := pc_next found foundInstruction
  rw [sourceStep, bytesStep]
  cases evaluated : ByteEval.execute ⟨Encode.instructionOperation instruction, instructionSize instruction⟩
      ⟨machine.core, rip, flags⟩ with
  | error fault =>
      cases fault with
      | memory fault | undefinedCondition fault | divideError =>
          exact (by simpa [LinearResultWith, Encode.LinearAgreement, evaluated] using agreement)
      | decode address => simp [Encode.LinearAgreement, evaluated] at agreement
      | reservedMxcsr _ => simp [Encode.LinearAgreement, evaluated] at agreement
      | unaligned64 _ => simp [Encode.LinearAgreement, evaluated] at agreement
  | ok after =>
      simp only [evaluated, Encode.LinearAgreement, Machine.advanceWith, next.1] at agreement
      rw [agreement]
      refine ⟨rfl, running, ?_⟩
      refine ⟨_, pcOffsetWith_next found foundInstruction, ?_⟩
      have advance := linear_rip instruction linear ⟨machine.core, rip, flags⟩ (instructionSize instruction) evaluated
      have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
      have address := atPC.offset found (by omega)
      simpa [address, UInt64.ofNat_add, UInt64.add_assoc] using advance

structure RunningAtWith (program : Program) (plan : EncodingPlan) (base : Word)
    (machine : Machine) (state : ByteEval.State) : Prop where
  core : state.core = machine.core
  running : machine.status = .running
  returns : machine.returns = []
  pc : AtPCWith program plan base machine.pc state.rip

theorem linear_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (state : ByteEval.State)
    (related : RunningAtWith checked.program plan base machine state)
    {block : Block} {instruction : Instr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some instruction)
    (linear : Encode.linearInstruction instruction = true)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RunningAtWith checked.program plan base (step runtime checked machine) after := by
  have agreement := linear_step_with valid runtime machine related.running base state.rip state.flags
    related.pc found foundInstruction linear
  have stateEqual : ({ core := machine.core, rip := state.rip, flags := state.flags } : ByteEval.State) = state := by
    rw [← related.core]
  rw [stateEqual] at agreement
  have sourceStep : step runtime checked machine = executeInstr runtime checked instruction machine := by
    simp [step, related.running, found, foundInstruction]
  have returns : (step runtime checked machine).returns = [] := by
    rw [sourceStep, linear_returns runtime checked machine instruction linear, related.returns]
  cases evaluated : ByteEval.step output.text base state with
  | ok after =>
      simp only [evaluated, LinearResultWith] at agreement
      exact ⟨after, rfl, agreement.1.symm, agreement.2.1, returns, agreement.2.2⟩
  | error fault =>
      cases fault with
      | memory fault | undefinedCondition fault | divideError =>
          simp only [evaluated, LinearResultWith] at agreement
          rw [agreement] at nextRunning
          contradiction
      | decode rip => simp [evaluated, LinearResultWith] at agreement
      | reservedMxcsr _ => simp [evaluated, LinearResultWith] at agreement
      | unaligned64 _ => simp [evaluated, LinearResultWith] at agreement

theorem control_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (state : ByteEval.State)
    (related : RunningAtWith checked.program plan base machine state)
    {block : Block} (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (std : block.terminator.isStandard = true)
    (position : machine.pc.offset.toNat = block.instructions.size)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ count after,
      (0 < count ∨ (0 < machine.pc.offset.toNat ∧ (step runtime checked machine).pc.offset.toNat = 0)) ∧
      count ≤ 3 + maxPadSteps plan ∧
      ByteEval.run output.text base count state = .ok after ∧
      RunningAtWith checked.program plan base (step runtime checked machine) after := by
  have sourceStep := source_terminator runtime machine related.running found position
  have address := related.pc.offset found (by omega)
  rw [position] at address
  have accepted := valid.terminator machine.pc.block.toNat block found
  have bound := terminator_bound_with (plan := plan) found
  have textBound := valid.textBound
  cases term : block.terminator with
  | externBlob _ => simp [term, Terminator.isStandard] at std
  | ret =>
      simp [sourceStep, term, executeTerminator, related.returns] at nextRunning
  | jump target =>
      rw [term] at accepted bound
      cases hfall : (plan.at machine.pc.block.toNat).jmpFall with
      | true =>
          simp only [terminatorMatchesWith, hfall, ↓reduceIte] at accepted
          obtain ⟨targetBound, targetSlot⟩ := fallsWith_sound accepted
          have hpad := valid.pad target.toNat targetBound
          have htargetBlock : checked.program.blocks[target.toNat]? = some checked.program.blocks[target.toNat] :=
            Array.getElem?_eq_getElem targetBound
          have hstartLt := valid.blockStartWith_lt htargetBlock
          have hpadSteps := maxPadSteps_ge plan target.toNat
          have hnonEmpty := valid.jmpFallNonEmpty machine.pc.block.toNat block found hfall
          have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
            simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
          have hpadRun := nopPad_run (base := base) (state := state) hpad
            (by simpa [targetSlot] using address)
            (by unfold blockStartWith at hstartLt; omega)
          refine ⟨(nopLengths (plan.at target.toNat).padBefore).length,
            { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) },
            .inr ⟨by omega, by rw [goEqual]; rfl⟩, by omega,
            by simpa [blockStartWith] using hpadRun, ?_⟩
          rw [goEqual]
          exact ⟨related.core, related.running, related.returns, _, target_entry_with targetBound, rfl⟩
      | false =>
          have hpos := terminatorSizeWith_pos_of_ne_fall (plan.at machine.pc.block.toNat) (.jump target) (.inl hfall)
          have ⟨targetBound, jumped⟩ :
              target.toNat < checked.program.blocks.size ∧
                ByteEval.step output.text base state =
                  .ok { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) } := by
            cases hjp : (plan.at machine.pc.block.toNat).jmpShort with
            | true =>
              simp only [terminatorMatchesWith, hfall, hjp, Bool.false_eq_true, ↓reduceIte] at accepted
              exact ⟨(targets8_sound accepted).1, jump8_compact_at accepted base state address (by omega)⟩
            | false =>
              simp only [terminatorMatchesWith, hfall, hjp, Bool.false_eq_true, ↓reduceIte] at accepted
              exact ⟨(targets32_sound accepted).1, jump32_compact_at accepted base state address (by omega)⟩
          have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
            simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
          refine ⟨1, { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) },
            .inl (by omega), by omega, by simp [ByteEval.run, jumped], ?_⟩
          rw [goEqual]
          exact ⟨related.core, related.running, related.returns, _, target_entry_with targetBound, rfl⟩
  | tailCall target =>
      rw [term] at accepted bound
      have hpos := terminatorSizeWith_pos_of_ne_fall (plan.at machine.pc.block.toNat) (.tailCall target)
        (.inr (by intro _; simp))
      have ⟨targetBound, jumped⟩ :
          target.toNat < checked.program.blocks.size ∧
            ByteEval.step output.text base state =
              .ok { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) } := by
        cases hjp : (plan.at machine.pc.block.toNat).jmpShort with
        | true =>
          simp only [terminatorMatchesWith, hjp, ↓reduceIte] at accepted
          exact ⟨(targets8_sound accepted).1, jump8_compact_at accepted base state address (by omega)⟩
        | false =>
          simp only [terminatorMatchesWith, hjp, Bool.false_eq_true, ↓reduceIte] at accepted
          exact ⟨(targets32_sound accepted).1, jump32_compact_at accepted base state address (by omega)⟩
      have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
        simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
      refine ⟨1, { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) },
        .inl (by omega), by omega, by simp [ByteEval.run, jumped], ?_⟩
      rw [goEqual]
      exact ⟨related.core, related.running, related.returns, _, target_entry_with targetBound, rfl⟩
  | branch producer args condition yes no reach =>
      rw [term] at accepted bound
      have wf := checked_terminator_wf found
      rw [term] at wf
      obtain ⟨_, linear, free, _, fused⟩ := Encode.wellFormed_branch wf
      rw [term] at sourceStep
      rw [sourceStep] at nextRunning
      obtain ⟨core, flags, take, typed, tested, targetBound, goEqual⟩ := branch_running nextRunning
      obtain ⟨byteFlags, produced, sameTest⟩ := Encode.produced_flags free fused typed state.flags
      rw [← related.core] at produced
      obtain ⟨count, hpos, hle, branched⟩ :=
        branch_compact_at valid accepted linear base state address bound produced (sameTest.trans tested)
      refine ⟨count, _, .inl hpos, hle, branched, ?_⟩
      rw [sourceStep, goEqual]
      exact ⟨rfl, related.running, related.returns, _, target_entry_with targetBound, rfl⟩

theorem running_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (free : CallFree checked.program) (runtime : Runtime) (machine : Machine)
    (base : Word) (state : ByteEval.State) (related : RunningAtWith checked.program plan base machine state)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ count after,
      (0 < count ∨ (0 < machine.pc.offset.toNat ∧ (step runtime checked machine).pc.offset.toNat = 0)) ∧
      count ≤ 3 + maxPadSteps plan ∧
      ByteEval.run output.text base count state = .ok after ∧
      RunningAtWith checked.program plan base (step runtime checked machine) after := by
  obtain ⟨offset, mapped, _⟩ := related.pc
  obtain ⟨block, found, bound, _⟩ := pcOffsetWith_info mapped
  cases foundInstruction : block.instructions[machine.pc.offset.toNat]? with
  | some instruction =>
      obtain ⟨after, evaluated, next⟩ := linear_progress_with valid runtime machine base state related found
        foundInstruction ((free _ _ found).1 _ _ foundInstruction) nextRunning
      exact ⟨1, after, .inl (by omega), by omega, by simp [ByteEval.run, evaluated], next⟩
  | none =>
      have position : machine.pc.offset.toNat = block.instructions.size := by
        have missing := Array.getElem?_eq_none_iff.mp foundInstruction
        omega
      exact control_progress_with valid runtime machine base state related found (free _ _ found).2 position nextRunning

theorem halting_ret_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (free : CallFree checked.program) (runtime : Runtime) (machine : Machine)
    (base : Word) (state : ByteEval.State) (related : RunningAtWith checked.program plan base machine state)
    {result : Word} (halted : (step runtime checked machine).status = .halted result) :
    (step runtime checked machine).core = machine.core ∧
      Decode.decodeAt output.text (state.rip - base).toNat = some ⟨.ret, 1⟩ := by
  obtain ⟨offset, mapped, _⟩ := related.pc
  obtain ⟨block, found, bound, offsetEqual⟩ := pcOffsetWith_info mapped
  cases foundInstruction : block.instructions[machine.pc.offset.toNat]? with
  | some instruction =>
      have agreement := linear_step_with valid runtime machine related.running base state.rip state.flags
        related.pc found foundInstruction ((free _ _ found).1 _ _ foundInstruction)
      cases evaluated : ByteEval.step output.text base ⟨machine.core, state.rip, state.flags⟩ with
      | ok after => simp only [evaluated, LinearResultWith] at agreement; rw [agreement.2.1] at halted; contradiction
      | error fault =>
          cases fault with
          | memory fault | undefinedCondition fault | divideError =>
              simp only [evaluated, LinearResultWith] at agreement
              rw [agreement] at halted
              contradiction
          | decode rip => simp [evaluated, LinearResultWith] at agreement
          | reservedMxcsr _ => simp [evaluated, LinearResultWith] at agreement
          | unaligned64 _ => simp [evaluated, LinearResultWith] at agreement
  | none =>
      have position : machine.pc.offset.toNat = block.instructions.size := by
        have missing := Array.getElem?_eq_none_iff.mp foundInstruction
        omega
      have sourceStep := source_terminator runtime machine related.running found position
      have accepted := valid.terminator machine.pc.block.toNat block found
      have std := (free _ _ found).2
      have gotoStatus (target : BlockId) : (machine.goto checked target).status ≠ .halted result := by
        unfold Machine.goto
        split <;> simp [Machine.trap, related.running]
      cases term : block.terminator with
      | externBlob _ => simp [term, Terminator.isStandard] at std
      | ret =>
          constructor
          · simp [sourceStep, term, executeTerminator, related.returns]
          · have address := related.pc.offset found bound
            rw [position] at address
            have small := AtPCWith.small valid mapped
            rw [offsetEqual, position] at small
            rw [address, rip_offset _ _ small]
            simpa [term, terminatorMatchesWith, decodes, beq_iff_eq] using accepted
      | jump target | tailCall target =>
          simp only [sourceStep, term, executeTerminator] at halted
          exact False.elim (gotoStatus _ halted)
      | branch producer args condition yes no reach =>
          rw [sourceStep, term] at halted
          exact False.elim
            (branch_not_halted checked machine related.running producer args condition yes no reach result halted)

/-- Whole-stream soundness for call-free terminating runs under any certified
`EncodingPlan` (short `rel8` jumps/branches and/or aligned multi-byte NOPs). -/
theorem run_to_return_compact {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (free : CallFree checked.program) (runtime : Runtime) (base : Word) (fuel : Nat)
    (machine : Machine) (state : ByteEval.State)
    (related : RunningAtWith checked.program plan base machine state)
    {after : Machine} {result returnAddress : Word}
    (execution : X86.run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalState, 0 < count ∧ count ≤ (3 + maxPadSteps plan) * fuel ∧
      ByteEval.run output.text base count state = .ok finalState ∧ Returned after.core returnAddress finalState := by
  induction fuel generalizing machine state with
  | zero =>
      have same : machine = after := execution
      rw [← same, related.running] at halted
      contradiction
  | succ fuel ih =>
      rw [run_succ] at execution
      cases nextStatus : (step runtime checked machine).status with
      | running =>
          obtain ⟨first, middle, positive, bound, one, next⟩ :=
            running_progress_with valid free runtime machine base state related nextStatus
          obtain ⟨rest, finalState, restPositive, restBound, remaining, returned⟩ := ih _ _ next execution
          refine ⟨first + rest, finalState, by omega, ?_, ?_, returned⟩
          · rw [Nat.mul_succ]; omega
          · rw [byte_run_add, one]
            exact remaining
      | trapped fault =>
          rw [run_of_not_running _ _ _ _ (by simp [nextStatus])] at execution
          rw [← execution, nextStatus] at halted
          contradiction
      | halted value =>
          rw [run_of_not_running _ _ _ _ (by simp [nextStatus])] at execution
          obtain ⟨coreEqual, fetched⟩ := halting_ret_with valid free runtime machine base state related nextStatus
          have stateCore : state.core = after.core := by rw [← execution, coreEqual]; exact related.core
          let finalState : ByteEval.State :=
            ⟨after.core.setReg .rsp (after.core.readReg .rsp + 8), returnAddress, state.flags⟩
          have last : ByteEval.step output.text base state = .ok finalState := by
            simp [ByteEval.step, fetched, Encode.execute_ret, stateCore, slot, finalState]
          refine ⟨1, finalState, by omega, ?_, by simp [ByteEval.run, last], rfl, rfl⟩
          have : 1 ≤ 3 + maxPadSteps plan := by omega
          exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos fuel))

/-! ### Nested calls, `fused`, and `unwind` under `SafeTrace` (`run_with_calls_compact`) -/

def SlotMappedWith (program : Program) (plan : EncodingPlan) (base : Word) (memory : Memory)
    (frame : ReturnFrame) : Prop :=
  ∃ offset, pcOffsetWith? program plan frame.continuation = some offset ∧
    memory.read64 frame.returnSlot = base + UInt64.ofNat offset

def FramesMappedWith (program : Program) (plan : EncodingPlan) (base : Word) (memory : Memory)
    (frames : List ReturnFrame) : Prop :=
  ∀ frame ∈ frames, SlotMappedWith program plan base memory frame

theorem FramesMappedWith.suffix {program : Program} {plan : EncodingPlan} {base : Word}
    {memory : Memory} {frames rest : List ReturnFrame}
    (mapped : FramesMappedWith program plan base memory frames) (suffix : rest <:+ frames) :
    FramesMappedWith program plan base memory rest :=
  fun frame member => mapped frame (suffix.subset member)

theorem FramesMappedWith.write {program : Program} {plan : EncodingPlan} {base : Word}
    {memory : Memory} {frames : List ReturnFrame}
    (mapped : FramesMappedWith program plan base memory frames) (address value : Word) (count : Nat)
    (disjoint : FramesDisjoint frames address count) :
    FramesMappedWith program plan base (memory.writeLittle address value count) frames := by
  intro frame member
  obtain ⟨offset, pc, slot⟩ := mapped frame member
  refine ⟨offset, pc, ?_⟩
  have same : (memory.writeLittle address value count).read64 frame.returnSlot = memory.read64 frame.returnSlot := by
    apply Memory.readLittle_congr
    intro i bound
    exact Memory.writeLittle_bytes_outside _ _ _ _ _ (disjoint frame member i bound)
  rw [same, slot]

theorem FramesMappedWith.write128 {program : Program} {plan : EncodingPlan} {base : Word}
    {memory : Memory} {frames : List ReturnFrame}
    (mapped : FramesMappedWith program plan base memory frames) (address : Word) (value : Vec128)
    (disjoint : FramesDisjoint frames address 16) :
    FramesMappedWith program plan base (memory.write128 address value) frames := by
  have d0 : FramesDisjoint frames address 8 := fun f hf i hi j hj => disjoint f hf i hi j (by omega)
  have d1 : FramesDisjoint frames (address + 8) 8 := fun f hf i hi j hj => by
    have := disjoint f hf i hi (8 + j) (by omega)
    rw [UInt64.ofNat_add, ← UInt64.add_assoc] at this
    exact this
  exact (mapped.write address value.lo 8 d0).write (address + 8) value.hi 8 d1

structure CoreRelatedWith (program : Program) (plan : EncodingPlan) (base : Word)
    (holes : Holes) (frames : List ReturnFrame) (logical physical : Core) : Prop where
  registers : logical.registers = physical.registers
  xmms : logical.xmms = physical.xmms
  zmms : logical.zmms = physical.zmms
  memory : MemoryRelated holes logical.memory physical.memory
  frames : FramesMappedWith program plan base physical.memory frames

theorem CoreRelatedWith.readReg {program : Program} {plan : EncodingPlan} {base : Word}
    {holes : Holes} {frames : List ReturnFrame} {logical physical : Core}
    (related : CoreRelatedWith program plan base holes frames logical physical) (register : GPR) :
    logical.readReg register = physical.readReg register := congrFun related.registers register

theorem CoreRelatedWith.setReg {program : Program} {plan : EncodingPlan} {base : Word}
    {holes : Holes} {frames : List ReturnFrame} {logical physical : Core}
    (related : CoreRelatedWith program plan base holes frames logical physical)
    (register : GPR) (value : Word) :
    CoreRelatedWith program plan base holes frames (logical.setReg register value) (physical.setReg register value) :=
  ⟨congrArg (fun registers => registers.set register value) related.registers, related.xmms, related.zmms, related.memory, related.frames⟩

theorem CoreRelatedWith.toEmpty {program : Program} {plan : EncodingPlan} {base : Word}
    {holes : Holes} {frames : List ReturnFrame} {logical physical : Core}
    (related : CoreRelatedWith program plan base holes frames logical physical) :
    CoreRelated program base holes [] logical physical :=
  ⟨related.registers, related.xmms, related.zmms, related.memory, fun _ h => by cases h⟩

private theorem operationSafe_toEmpty {holes : Holes} {frames : List ReturnFrame}
    {op : Decode.Operation} {core : Core} (safe : OperationSafe holes frames op core) :
    OperationSafe holes [] op core :=
  ⟨safe.1, fun _ _ _ h => by cases h⟩

private theorem writeImplicits_memory (core : Core) (implicits : List Implicit) (vals : List Word) :
    (writeImplicits core implicits vals).memory = core.memory := by
  induction implicits generalizing core vals with
  | nil => rfl
  | cons imp imps ih =>
    simp only [writeImplicits]
    split
    · rw [ih]; cases imp.width <;> rfl
    · exact ih core _

private theorem store_preserves_framesWith {program : Program} {plan : EncodingPlan} {base : Word}
    {frames : List ReturnFrame} {before physical after : Core} {width : Width} {value : Word} {arg : Arg}
    (mapped : FramesMappedWith program plan base physical.memory frames)
    (disjoint : ∀ access ∈ arg.access before width, FramesDisjoint frames access.address access.bytes)
    (hstore : arg.store before width value physical = .ok after) :
    FramesMappedWith program plan base after.memory frames := by
  cases arg with
  | reg r =>
    simp only [Arg.store, Except.ok.injEq] at hstore
    subst hstore
    cases width <;> exact mapped
  | xmm r =>
    simp only [Arg.store, Except.ok.injEq] at hstore
    subst hstore
    exact mapped
  | imm _ =>
    simp only [Arg.store, Except.ok.injEq] at hstore
    subst hstore
    exact mapped
  | mem addr =>
    simp only [Arg.store, Memory.write?] at hstore
    split at hstore
    · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hstore
      subst hstore
      exact mapped.write _ _ _ (disjoint ⟨addr.eval before, width.bytes⟩ (by simp [Arg.access, Arg.accessBytes]))
    · simp at hstore

private theorem storeVec_preserves_framesWith {program : Program} {plan : EncodingPlan} {base : Word}
    {frames : List ReturnFrame} {before physical after : Core} {slot : Slot} {value : RegVal} {arg : Arg}
    (mapped : FramesMappedWith program plan base physical.memory frames)
    (disjoint : ∀ access ∈ arg.accessBytes before slot.bytes, FramesDisjoint frames access.address access.bytes)
    (hstore : arg.storeVec before slot value physical = .ok after) :
    FramesMappedWith program plan base after.memory frames := by
  cases arg with
  | xmm r =>
    simp only [Arg.storeVec, Except.ok.injEq] at hstore
    subst hstore; exact mapped
  | reg r =>
    simp only [Arg.storeVec, Except.ok.injEq] at hstore
    subst hstore; cases slot.width <;> exact mapped
  | imm _ =>
    simp only [Arg.storeVec, Except.ok.injEq] at hstore
    subst hstore; exact mapped
  | mem addr =>
    simp only [Arg.storeVec] at hstore
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte] at hstore
    · have hsb : slot.bytes = slot.width.bytes := by simp [Slot.bytes, hvec]
      simp only [Memory.write?] at hstore
      split at hstore
      · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hstore
        subst hstore
        exact mapped.write _ _ _ (by simpa [hsb] using disjoint ⟨addr.eval before, slot.bytes⟩ (by simp [Arg.accessBytes]))
      · simp at hstore
    · have hsb : slot.bytes = 16 := by simp [Slot.bytes, hvec]
      simp only [Memory.write128?] at hstore
      split at hstore
      · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hstore
        subst hstore
        exact mapped.write128 _ _ (by simpa [hsb] using disjoint ⟨addr.eval before, slot.bytes⟩ (by simp [Arg.accessBytes]))
      · simp at hstore

private theorem writeVecSlots_preserves_framesWith {program : Program} {plan : EncodingPlan} {base : Word}
    {frames : List ReturnFrame} {before : Core}
    (slots : List Slot) (args : List Arg) (results : List RegVal) :
    ∀ {physical after : Core},
      FramesMappedWith program plan base physical.memory frames →
      (∀ access ∈ slotWrites before slots args, FramesDisjoint frames access.address access.bytes) →
      writeVecSlots before physical slots args results = .ok after →
      FramesMappedWith program plan base after.memory frames := by
  induction slots generalizing args results with
  | nil =>
    intro physical after mapped _ hw
    cases args <;> (simp only [writeVecSlots, pure, Except.pure, Except.ok.injEq] at hw; subst hw; exact mapped)
  | cons slot slots ih =>
    intro physical after mapped disjoint hw
    cases args with
    | nil => simp only [writeVecSlots, pure, Except.pure, Except.ok.injEq] at hw; subst hw; exact mapped
    | cons arg args =>
      simp only [slotWrites, List.mem_append] at disjoint
      cases hrole : slot.role with
      | read | address =>
        simp only [writeVecSlots, hrole] at hw
        exact ih args results mapped (fun a ha => disjoint a (Or.inr ha)) hw
      | write | readWrite =>
        simp only [writeVecSlots, hrole, bind, Except.bind] at hw
        cases hs : arg.storeVec before slot (results.headD (.vec 0)) physical with
        | error e =>
          rw [hs] at hw
          simp at hw
        | ok mid =>
          rw [hs] at hw
          have hmid := storeVec_preserves_framesWith mapped
            (fun a ha => disjoint a (Or.inl (by simpa [hrole] using ha))) hs
          exact ih args results.tail hmid (fun a ha => disjoint a (Or.inr ha)) hw

private theorem writeSlots_preserves_framesWith {program : Program} {plan : EncodingPlan} {base : Word}
    {frames : List ReturnFrame} {before : Core}
    (slots : List Slot) (args : List Arg) (results : List Word) :
    ∀ {physical after : Core},
      FramesMappedWith program plan base physical.memory frames →
      (slots.all (fun s => !s.vec) = true) →
      (∀ access ∈ slotWrites before slots args, FramesDisjoint frames access.address access.bytes) →
      writeSlots before physical slots args results = .ok after →
      FramesMappedWith program plan base after.memory frames := by
  induction slots generalizing args results with
  | nil =>
    intro physical after mapped _ _ hw
    cases args <;> (simp only [writeSlots, pure, Except.pure, Except.ok.injEq] at hw; subst hw; exact mapped)
  | cons slot slots ih =>
    intro physical after mapped hnovec disjoint hw
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnovec
    obtain ⟨hsv, hrestv⟩ := hnovec
    cases args with
    | nil => simp only [writeSlots, pure, Except.pure, Except.ok.injEq] at hw; subst hw; exact mapped
    | cons arg args =>
      simp only [slotWrites, List.mem_append] at disjoint
      have hsb : slot.bytes = slot.width.bytes := by simp [Slot.bytes, hsv]
      cases hrole : slot.role with
      | read | address =>
        simp only [writeSlots, hrole] at hw
        exact ih args results mapped hrestv (fun a ha => disjoint a (Or.inr ha)) hw
      | write | readWrite =>
        simp only [writeSlots, hrole, bind, Except.bind] at hw
        cases hs : arg.store before slot.width (results.headD 0) physical with
        | error e =>
          rw [hs] at hw
          simp at hw
        | ok mid =>
          rw [hs] at hw
          have hmid := store_preserves_framesWith mapped
            (fun a ha => disjoint a (Or.inl (by simpa [hrole, Arg.access, hsb] using ha))) hs
          exact ih args results.tail hmid hrestv (fun a ha => disjoint a (Or.inr ha)) hw

private theorem stage_preserves_framesWith {program : Program} {plan : EncodingPlan} {base : Word}
    {frames : List ReturnFrame} {physical after : Core} {o : Op} {out : SemOut}
    (mapped : FramesMappedWith program plan base physical.memory frames)
    (disjoint : ∀ access ∈ o.pushes physical, FramesDisjoint frames access.address access.bytes)
    (hstage : o.stage physical out = .ok after) :
    FramesMappedWith program plan base after.memory frames := by
  unfold Op.stage at hstage
  unfold Op.pushes at disjoint
  cases hstack : (desc o).stack with
  | none =>
    simp only [hstack, pure, Except.pure, Except.ok.injEq] at hstage
    subst hstage; exact mapped
  | pop =>
    simp only [hstack, pure, Except.pure, Except.ok.injEq] at hstage
    subst hstage; exact mapped
  | push =>
    simp only [hstack, Memory.write64?, Memory.write?, Width.bytes] at hstage disjoint
    cases hallow : Memory.rangeAllowed physical.memory.writable (physical.readReg .rsp - 8) 8 with
    | false => simp [hallow] at hstage
    | true =>
      simp only [hallow, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hstage
      subst hstage
      exact mapped.write _ _ 8 (disjoint ⟨physical.readReg .rsp - 8, 8⟩ (by simp))

private theorem run_preserves_framesWith {program : Program} {plan : EncodingPlan} {base : Word}
    {frames : List ReturnFrame} {logical physical after : Core} {o : Op} {args : List Arg}
    {observed : ByteEval.Flags} {out : SemOut}
    (regs : logical.registers = physical.registers)
    (mapped : FramesMappedWith program plan base physical.memory frames)
    (disjoint : ∀ access ∈ o.writes args logical, FramesDisjoint frames access.address access.bytes)
    (hrun : o.run args physical observed = .ok (after, out)) :
    FramesMappedWith program plan base after.memory frames := by
  have hwritesEq : o.writes args logical = o.writes args physical := by
    simpa [operationWrites] using operationWrites_registers regs (.op o args)
  rw [hwritesEq] at disjoint
  simp only [Op.writes, List.mem_append] at disjoint
  unfold Op.run at hrun
  cases hvec : (desc o).vecSem with
  | some f =>
    simp only [hvec] at hrun
    cases hi : readVecSlots physical (desc o).slots args with
    | error e => simp [hi, Except.mapError] at hrun
    | ok inputs =>
      simp only [hi, Except.mapError, bind, Except.bind] at hrun
      cases hw : writeVecSlots physical physical (desc o).slots args (f inputs) with
      | error e => simp [hw] at hrun
      | ok written =>
        simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact writeVecSlots_preserves_framesWith (desc o).slots args (f inputs) mapped
          (fun a ha => disjoint a (Or.inr ha)) hw
  | none =>
    simp only [hvec] at hrun
    cases hi : o.inputs args physical with
    | error e => simp [hi, Except.mapError] at hrun
    | ok inputs =>
      simp only [hi, Except.mapError, bind, Except.bind] at hrun
      cases hs : (desc o).sem ⟨inputs, observed⟩ with
      | error e => simp [hs] at hrun
      | ok sout =>
        simp only [hs] at hrun
        cases hst : o.stage physical sout with
        | error e => simp [hst] at hrun
        | ok staged =>
          simp only [hst] at hrun
          cases hw : writeSlots physical staged (desc o).slots args sout.results with
          | error e => simp [hw] at hrun
          | ok written =>
            simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            rw [writeImplicits_memory]
            have hm1 := stage_preserves_framesWith mapped (fun a ha => disjoint a (Or.inl ha)) hst
            exact writeSlots_preserves_framesWith (desc o).slots args sout.results hm1 (o.scalar_noVec hvec)
              (fun a ha => disjoint a (Or.inr ha)) hw

def RunPairWith (program : Program) (plan : EncodingPlan) (base : Word) (holes : Holes)
    (frames : List ReturnFrame) :
    Except ExecFault (Core × SemOut) → Except ExecFault (Core × SemOut) → Prop
  | .ok (logical, left), .ok (physical, right) =>
      left = right ∧ CoreRelatedWith program plan base holes frames logical physical
  | .error left, .error right => left = right
  | _, _ => False

theorem run_pair_with {program : Program} {plan : EncodingPlan} {base : Word} {holes : Holes}
    {frames : List ReturnFrame} {logical physical : Core}
    (related : CoreRelatedWith program plan base holes frames logical physical)
    (o : Op) (args : List Arg) (observed : ByteEval.Flags)
    (safe : OperationSafe holes frames (.op o args) logical) :
    RunPairWith program plan base (nextHoles holes (.op o args) logical) frames
      (o.run args logical observed) (o.run args physical observed) := by
  have hbase := run_pair related.toEmpty o args observed (operationSafe_toEmpty safe)
  cases hl : o.run args logical observed with
  | error el =>
    cases hp : o.run args physical observed with
    | error ep => simpa [hl, hp, RunPair, RunPairWith] using hbase
    | ok _ => simp [hl, hp, RunPair] at hbase
  | ok resL =>
    cases hp : o.run args physical observed with
    | error _ => simp [hl, hp, RunPair] at hbase
    | ok resP =>
      obtain ⟨cL, oL⟩ := resL
      obtain ⟨cP, oP⟩ := resP
      simp only [hl, hp, RunPair, RunPairWith] at hbase ⊢
      refine ⟨hbase.1, hbase.2.registers, hbase.2.xmms, hbase.2.zmms, hbase.2.memory, ?_⟩
      exact run_preserves_framesWith related.registers related.frames
        (fun a ha => safe.2 a (by simpa [operationWrites] using ha)) hp

def CorePairWith (program : Program) (plan : EncodingPlan) (base : Word) (holes : Holes)
    (frames : List ReturnFrame) :
    Except ByteEval.Fault ByteEval.State → Except ByteEval.Fault ByteEval.State → Prop
  | .ok logical, .ok physical => CoreRelatedWith program plan base holes frames logical.core physical.core
  | .error left, .error right => left = right
  | _, _ => False

theorem operation_pair_with (program : Program) (plan : EncodingPlan) (base rip : Word)
    (flags : ByteEval.Flags) (holes : Holes) (frames : List ReturnFrame)
    (logical physical : Core)
    (related : CoreRelatedWith program plan base holes frames logical physical)
    (operation : Decode.Operation) (length : Nat) (linear : linearOperation operation = true)
    (safe : OperationSafe holes frames operation logical) :
    CorePairWith program plan base (nextHoles holes operation logical) frames
      (ByteEval.execute ⟨operation, length⟩ ⟨logical, rip, flags⟩)
      (ByteEval.execute ⟨operation, length⟩ ⟨physical, rip, flags⟩) := by
  cases operation with
  | op o args =>
    have hbase := operation_pair program base rip flags holes [] logical physical
      related.toEmpty (.op o args) length linear (operationSafe_toEmpty safe)
    simp only [linearOperation] at linear
    cases hl : ByteEval.execute ⟨.op o args, length⟩ ⟨logical, rip, flags⟩ with
    | error el =>
      cases hp : ByteEval.execute ⟨.op o args, length⟩ ⟨physical, rip, flags⟩ with
      | error ep => simpa [hl, hp, CorePair, CorePairWith] using hbase
      | ok _ => simp [hl, hp, CorePair] at hbase
    | ok sL =>
      cases hp : ByteEval.execute ⟨.op o args, length⟩ ⟨physical, rip, flags⟩ with
      | error _ => simp [hl, hp, CorePair] at hbase
      | ok sP =>
        simp only [hl, hp, CorePair, CorePairWith] at hbase ⊢
        refine ⟨hbase.registers, hbase.xmms, hbase.zmms, hbase.memory, ?_⟩
        simp only [Encode.execute_linear linear, Op.exec] at hp
        cases hrun : o.run args physical (flags.restrict (desc o).flagsIn) with
        | error e => simp [hrun] at hp
        | ok res =>
          simp only [hrun, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          exact run_preserves_framesWith related.registers related.frames
            (fun a ha => safe.2 a (by simpa [operationWrites] using ha)) hrun

/-- Compact-stream RIP and flag correspondence: outside an active `externBlob`,
`machine.kernel = none` and `AtPCWith` holds; inside one, `state.rip` sits at
`blockStartWith + instructionOffset + ks.relRip` and `ks.flags ⊑ state.flags`. -/
def AtPCWithKernel (program : Program) (plan : EncodingPlan) (base : Word) (pc : PC)
    (kernel : Option KernelState) (rip : Word) (flags : ByteEval.Flags) : Prop :=
  match kernel with
  | none => AtPCWith program plan base pc rip
  | some ks =>
      ∃ block, program.blocks[pc.block.toNat]? = some block ∧
        pc.offset.toNat = block.instructions.size ∧
        (∃ k, block.terminator = .externBlob k) ∧
        rip = base + UInt64.ofNat (blockStartWith program plan pc.block.toNat + instructionOffset block block.instructions.size) + ks.relRip ∧
        Flags.le ks.flags flags

theorem AtPCWithKernel.block_info {program : Program} {plan : EncodingPlan} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    (h : AtPCWithKernel program plan base pc kernel rip flags) :
    ∃ block, program.blocks[pc.block.toNat]? = some block ∧ pc.offset.toNat ≤ block.instructions.size := by
  cases kernel with
  | none =>
      obtain ⟨_, mapped, _⟩ := h
      obtain ⟨block, found, bound, _⟩ := pcOffsetWith_info mapped
      exact ⟨block, found, bound⟩
  | some ks =>
      obtain ⟨block, found, pos, _, _, _⟩ := h
      exact ⟨block, found, by omega⟩

theorem AtPCWithKernel.none_of_instr {program : Program} {plan : EncodingPlan} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    {block : Block} {instr : Instr}
    (h : AtPCWithKernel program plan base pc kernel rip flags)
    (found : program.blocks[pc.block.toNat]? = some block)
    (hi : block.instructions[pc.offset.toNat]? = some instr) :
    kernel = none ∧ AtPCWith program plan base pc rip := by
  cases kernel with
  | none => exact ⟨rfl, h⟩
  | some ks =>
      obtain ⟨b, fb, pos, _, _, _⟩ := h
      rw [found] at fb; cases fb
      have hlt := (Array.getElem?_eq_some_iff.mp hi).1
      omega

theorem AtPCWithKernel.none_of_not_kernel {program : Program} {plan : EncodingPlan} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    {block : Block}
    (h : AtPCWithKernel program plan base pc kernel rip flags)
    (found : program.blocks[pc.block.toNat]? = some block)
    (hnot : ∀ k, block.terminator ≠ .externBlob k) :
    kernel = none ∧ AtPCWith program plan base pc rip := by
  cases kernel with
  | none => exact ⟨rfl, h⟩
  | some ks =>
      obtain ⟨b, fb, _, ⟨k, hk⟩, _, _⟩ := h
      rw [found] at fb; cases fb
      exact absurd hk (hnot k)

theorem AtPCWithKernel.at_kernel {program : Program} {plan : EncodingPlan} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    {block : Block} {k : ExternBlob}
    (h : AtPCWithKernel program plan base pc kernel rip flags)
    (found : program.blocks[pc.block.toNat]? = some block)
    (pos : pc.offset.toNat = block.instructions.size)
    (_hterm : block.terminator = .externBlob k) :
    let ks := kernel.getD { relRip := 0, flags := {} }
    rip = base + UInt64.ofNat (blockStartWith program plan pc.block.toNat + instructionOffset block block.instructions.size) + ks.relRip ∧
    Flags.le ks.flags flags := by
  cases kernel with
  | none =>
      have addr := h.offset found (by omega)
      rw [pos] at addr
      exact ⟨by simpa using addr, Flags.le_empty flags⟩
  | some ks =>
      obtain ⟨b, fb, _, _, hrip, hfl⟩ := h
      rw [found] at fb; cases fb
      exact ⟨hrip, hfl⟩

structure RelatedWith (program : Program) (plan : EncodingPlan) (base : Word)
    (holes : Holes) (machine : Machine) (state : ByteEval.State) : Prop where
  core : CoreRelatedWith program plan base holes machine.returns machine.core state.core
  running : machine.status = .running
  pc : AtPCWithKernel program plan base machine.pc machine.kernel state.rip state.flags

theorem paired_linear_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {instruction : Instr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some instruction)
    (linear : Encode.linearInstruction instruction = true)
    (safe : OperationSafe holes machine.returns (Encode.instructionOperation instruction) machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RelatedWith checked.program plan base (nextHoles holes (Encode.instructionOperation instruction) machine.core)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have fetched := fetch_linear_with valid base state.rip machine.pc hatpc found foundInstruction linear
  have agreement := linear_step_with valid runtime machine related.running base state.rip state.flags
    hatpc found foundInstruction linear
  simp only [ByteEval.step, fetched] at agreement
  have pair := operation_pair_with checked.program plan base state.rip state.flags holes machine.returns
    machine.core state.core related.core (Encode.instructionOperation instruction) (instructionSize instruction)
    (instruction_linear_operation instruction linear) safe
  have sourceStep : step runtime checked machine = executeInstr runtime checked instruction machine := by
    simp [step, related.running, found, foundInstruction]
  have returns : (step runtime checked machine).returns = machine.returns := by
    rw [sourceStep, linear_returns runtime checked machine instruction linear]
  have hkern : (step runtime checked machine).kernel = none := by
    rw [sourceStep, linear_kernel runtime checked machine instruction linear, hknone]
  cases logicalStep : ByteEval.execute ⟨Encode.instructionOperation instruction, instructionSize instruction⟩
      ⟨machine.core, state.rip, state.flags⟩ with
  | error fault =>
      cases fault with
      | memory fault | undefinedCondition fault | divideError =>
          simp only [logicalStep, LinearResultWith] at agreement
          rw [agreement] at nextRunning
          contradiction
      | decode rip => simp [logicalStep, LinearResultWith] at agreement
      | reservedMxcsr _ => simp [logicalStep, LinearResultWith] at agreement
      | unaligned64 _ => simp [logicalStep, LinearResultWith] at agreement
  | ok logicalAfter =>
      simp only [logicalStep, LinearResultWith] at agreement
      cases physicalStep : ByteEval.execute ⟨Encode.instructionOperation instruction, instructionSize instruction⟩ state with
      | error fault => simp [logicalStep, physicalStep, CorePairWith] at pair
      | ok physicalAfter =>
          simp only [logicalStep, physicalStep, CorePairWith] at pair
          have sameRip := (linear_rip instruction linear state (instructionSize instruction) physicalStep).trans
            (linear_rip instruction linear ⟨machine.core, state.rip, state.flags⟩
              (instructionSize instruction) logicalStep).symm
          refine ⟨physicalAfter, by simp [ByteEval.step, fetched, physicalStep], ?_⟩
          refine ⟨?_, nextRunning, ?_⟩
          · rw [returns, agreement.1]
            exact pair
          · rw [hkern, sameRip]
            exact agreement.2.2

theorem paired_control_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (notRet : block.terminator ≠ .ret)
    (notKernel : ∀ k, block.terminator ≠ .externBlob k)
    (safe : TerminatorSafe holes machine.returns block.terminator machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ count after,
      (0 < count ∨ (0 < machine.pc.offset.toNat ∧ (step runtime checked machine).pc.offset.toNat = 0)) ∧
      count ≤ 3 + maxPadSteps plan ∧
      ByteEval.run output.text base count state = .ok after ∧
      RelatedWith checked.program plan base (terminatorHoles holes block.terminator machine.core machine.kernel)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_not_kernel found notKernel
  have sourceStep := source_terminator runtime machine related.running found position
  have address := hatpc.offset found (by omega)
  rw [position] at address
  have accepted := valid.terminator machine.pc.block.toNat block found
  have bound := terminator_bound_with (plan := plan) found
  have textBound := valid.textBound
  have wf := checked_terminator_wf found
  cases term : block.terminator with
  | ret => exact False.elim (notRet term)
  | externBlob k => exact False.elim (notKernel k term)
  | jump target =>
      rw [term] at accepted bound
      cases hfall : (plan.at machine.pc.block.toNat).jmpFall with
      | true =>
          simp only [terminatorMatchesWith, hfall, ↓reduceIte] at accepted
          obtain ⟨targetBound, targetSlot⟩ := fallsWith_sound accepted
          have hpad := valid.pad target.toNat targetBound
          have htargetBlock : checked.program.blocks[target.toNat]? = some checked.program.blocks[target.toNat] :=
            Array.getElem?_eq_getElem targetBound
          have hstartLt := valid.blockStartWith_lt htargetBlock
          have hpadSteps := maxPadSteps_ge plan target.toNat
          have hnonEmpty := valid.jmpFallNonEmpty machine.pc.block.toNat block found hfall
          have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
            simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
          have hpadRun := nopPad_run (base := base) (state := state) hpad
            (by simpa [targetSlot] using address)
            (by unfold blockStartWith at hstartLt; omega)
          refine ⟨(nopLengths (plan.at target.toNat).padBefore).length,
            { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) },
            .inr ⟨by omega, by rw [goEqual]; rfl⟩, by omega,
            by simpa [blockStartWith] using hpadRun, ?_⟩
          rw [goEqual]
          exact ⟨related.core, related.running, by rw [hknone]; exact ⟨_, target_entry_with targetBound, rfl⟩⟩
      | false =>
          have hpos := terminatorSizeWith_pos_of_ne_fall (plan.at machine.pc.block.toNat) (.jump target) (.inl hfall)
          have ⟨targetBound, jumped⟩ :
              target.toNat < checked.program.blocks.size ∧
                ByteEval.step output.text base state =
                  .ok { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) } := by
            cases hjp : (plan.at machine.pc.block.toNat).jmpShort with
            | true =>
              simp only [terminatorMatchesWith, hfall, hjp, Bool.false_eq_true, ↓reduceIte] at accepted
              exact ⟨(targets8_sound accepted).1, jump8_compact_at accepted base state address (by omega)⟩
            | false =>
              simp only [terminatorMatchesWith, hfall, hjp, Bool.false_eq_true, ↓reduceIte] at accepted
              exact ⟨(targets32_sound accepted).1, jump32_compact_at accepted base state address (by omega)⟩
          have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
            simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
          refine ⟨1, { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) },
            .inl (by omega), by omega, by simp [ByteEval.run, jumped], ?_⟩
          rw [goEqual]
          exact ⟨related.core, related.running, by rw [hknone]; exact ⟨_, target_entry_with targetBound, rfl⟩⟩
  | tailCall target =>
      rw [term] at accepted bound
      have hpos := terminatorSizeWith_pos_of_ne_fall (plan.at machine.pc.block.toNat) (.tailCall target)
        (.inr (by intro _; simp))
      have ⟨targetBound, jumped⟩ :
          target.toNat < checked.program.blocks.size ∧
            ByteEval.step output.text base state =
              .ok { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) } := by
        cases hjp : (plan.at machine.pc.block.toNat).jmpShort with
        | true =>
          simp only [terminatorMatchesWith, hjp, ↓reduceIte] at accepted
          exact ⟨(targets8_sound accepted).1, jump8_compact_at accepted base state address (by omega)⟩
        | false =>
          simp only [terminatorMatchesWith, hjp, Bool.false_eq_true, ↓reduceIte] at accepted
          exact ⟨(targets32_sound accepted).1, jump32_compact_at accepted base state address (by omega)⟩
      have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
        simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
      refine ⟨1, { state with rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat) },
        .inl (by omega), by omega, by simp [ByteEval.run, jumped], ?_⟩
      rw [goEqual]
      exact ⟨related.core, related.running, by rw [hknone]; exact ⟨_, target_entry_with targetBound, rfl⟩⟩
  | branch producer args condition yes no reach =>
      rw [term] at accepted bound wf safe
      obtain ⟨_, linear, free, _, fused⟩ := Encode.wellFormed_branch wf
      rw [term] at sourceStep
      rw [sourceStep] at nextRunning
      obtain ⟨core, flags, take, typed, tested, targetBound, goEqual⟩ := branch_running nextRunning
      obtain ⟨out, ranTyped, typedFlags⟩ := exec_run free typed
      have pair := run_pair_with related.core producer args {} safe
      rw [ranTyped] at pair
      cases ranByte : producer.run args state.core {} with
      | error fault => simp [ranByte, RunPairWith] at pair
      | ok result =>
          obtain ⟨physical, byteOut⟩ := result
          simp only [ranByte, RunPairWith] at pair
          obtain ⟨sameOut, coresRelated⟩ := pair
          subst sameOut
          have produced : producer.exec args state.core state.flags =
              .ok (physical, state.flags.merge (desc producer).flagsOut out.flags) := by
            rw [Encode.exec_flagsFree free, ranByte]
            rfl
          have byteTest : (state.flags.merge (desc producer).flagsOut out.flags).test condition = some take := by
            rw [ByteEval.test_merge_set (fun flag member => FusedOk.set fused flag (by simpa using member))
              state.flags {} out.flags, ← typedFlags, tested]
          obtain ⟨count, hpos, hle, branched⟩ :=
            branch_compact_at valid accepted linear base state address bound produced byteTest
          refine ⟨count, _, .inl hpos, hle, branched, ?_⟩
          rw [sourceStep, goEqual]
          exact ⟨coresRelated, related.running, by rw [hknone]; exact ⟨_, target_entry_with targetBound, rfl⟩⟩

theorem fused_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {producer consumer : Op} {pargs cargs : List Arg}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some (.fused producer pargs consumer cargs))
    (producerSafe : OperationSafe holes machine.returns (.op producer pargs) machine.core)
    (consumerSafe : OperationSafe holes machine.returns (.op consumer cargs) machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.run output.text base 2 state = .ok after ∧
      RelatedWith checked.program plan base (nextHoles holes (.op consumer cargs) machine.core)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have wf := checked_instruction_wf found foundInstruction
  obtain ⟨_, linear, free, only, _, _, consumes, _, fused⟩ := Encode.wellFormed_fused wf
  have sourceStep : step runtime checked machine =
      executeInstr runtime checked (.fused producer pargs consumer cargs) machine := by
    simp [step, related.running, found, foundInstruction]
  rw [sourceStep] at nextRunning ⊢
  obtain ⟨core1, flags1, core2, flags2, typedProducer, typedConsumer, stepEq⟩ := fused_running nextRunning
  rw [stepEq]
  obtain ⟨outP, ranP, flags1Eq⟩ := exec_run free typedProducer
  have core1Eq : core1 = machine.core := run_flagsOnly only ranP
  subst core1Eq
  have pairP := run_pair_with related.core producer pargs {} producerSafe
  rw [ranP] at pairP
  cases ranBP : producer.run pargs state.core {} with
  | error fault => simp [ranBP, RunPairWith] at pairP
  | ok resultB =>
    obtain ⟨phys1, outB⟩ := resultB
    simp only [ranBP, RunPairWith] at pairP
    obtain ⟨sameOut, _⟩ := pairP
    subst sameOut
    have phys1Eq : phys1 = state.core := run_flagsOnly only ranBP
    subst phys1Eq
    have observedEq : (state.flags.merge (desc producer).flagsOut outP.flags).restrict (desc consumer).flagsIn =
        flags1.restrict (desc consumer).flagsIn := by
      rw [flags1Eq]
      exact ByteEval.restrict_merge_set (FusedOk.set fused) _ _ _
    unfold Op.exec at typedConsumer
    cases ranC : consumer.run cargs machine.core (flags1.restrict (desc consumer).flagsIn) with
    | error fault => simp [ranC] at typedConsumer
    | ok resultC =>
      obtain ⟨typedCore, outC⟩ := resultC
      simp only [ranC, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at typedConsumer
      obtain ⟨rfl, _⟩ := typedConsumer
      have pairC := run_pair_with related.core consumer cargs (flags1.restrict (desc consumer).flagsIn) consumerSafe
      rw [ranC] at pairC
      cases ranBC : consumer.run cargs state.core (flags1.restrict (desc consumer).flagsIn) with
      | error fault => simp [ranBC, RunPairWith] at pairC
      | ok resultBC =>
        obtain ⟨phys2, outBC⟩ := resultBC
        simp only [ranBC, RunPairWith] at pairC
        obtain ⟨sameC, related2⟩ := pairC
        subst sameC
        have accepted := valid.instruction _ _ found _ _ foundInstruction
        simp only [instructionMatchesWith, Bool.and_eq_true, decodes, beq_iff_eq] at accepted
        obtain ⟨pDecoded, cDecoded⟩ := accepted
        have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
        have address := hatpc.offset found (by omega)
        have pSize := (Encode.encodeOp producer pargs).size
        have totalSize := instructionSize_fused producer consumer pargs cargs
        have next := pc_next found foundInstruction
        have nextMapped := pcOffsetWith_next (plan := plan) found foundInstruction
        have nextSmall : blockStartWith checked.program plan machine.pc.block.toNat +
            instructionOffset block machine.pc.offset.toNat +
            instructionSize (.fused producer pargs consumer cargs) < UInt64.size :=
          AtPCWith.small valid nextMapped
        have step1Fetch := step_decoded address (by omega) pDecoded
        let midFlags := state.flags.merge (desc producer).flagsOut outP.flags
        let midState : ByteEval.State :=
          ⟨state.core, base + UInt64.ofNat (blockStartWith checked.program plan machine.pc.block.toNat +
            instructionOffset block machine.pc.offset.toNat + (Encode.encodeOp producer pargs).size), midFlags⟩
        have step1 : ByteEval.step output.text base state = .ok midState := by
          rw [step1Fetch, Encode.execute_linear linear, Encode.exec_flagsFree free, ranBP]
          simp [midState, midFlags, address, UInt64.ofNat_add, UInt64.add_assoc]
        have step2Fetch := step_decoded (state := midState) rfl (by omega) cDecoded
        let endFlags := midFlags.merge (desc consumer).flagsOut outC.flags
        let endState : ByteEval.State :=
          ⟨phys2, base + UInt64.ofNat (blockStartWith checked.program plan machine.pc.block.toNat +
            instructionOffset block machine.pc.offset.toNat +
            ((Encode.encodeOp producer pargs).size + (Encode.encodeOp consumer cargs).size)), endFlags⟩
        have step2 : ByteEval.step output.text base midState = .ok endState := by
          rw [step2Fetch, Encode.execute_row (Op.control_of_consumer consumes)]
          unfold Op.exec
          rw [observedEq, ranBC]
          simp [endState, endFlags, midState, UInt64.ofNat_add, UInt64.add_assoc]
        refine ⟨endState, by simp [ByteEval.run, step1, step2], ?_⟩
        simp only [Machine.advanceWith, next.1]
        refine ⟨related2, related.running, by rw [hknone]; exact ⟨_, nextMapped, by simp only [endState, totalSize]⟩⟩

/-- `CoreRelatedWith` (with the mask unchanged) is kept by every chain row. -/
theorem runRel_coreRelatedWith {program : Program} {plan : EncodingPlan} {base : Word} {holes : Holes}
    {frames : List ReturnFrame} {logical physical : Core} (o : Op) (args : List Arg) (observed : ByteEval.Flags)
    (noMem : ∀ arg ∈ args, arg.isMem = false) (stack : (desc o).stack = .none)
    (related : CoreRelatedWith program plan base holes frames logical physical) :
    RunRel (CoreRelatedWith program plan base holes frames) (o.run args logical observed)
      (o.run args physical observed) := by
  have pair := run_pair_with related o args observed (chainRow_safe noMem stack holes frames logical)
  rw [chainRow_holes noMem stack] at pair
  cases hl : o.run args logical observed with
  | error el =>
      cases hp : o.run args physical observed with
      | error ep => rw [hl, hp] at pair; exact pair
      | ok _ => rw [hl, hp] at pair; exact (show False from pair).elim
  | ok a =>
      obtain ⟨l, outL⟩ := a
      cases hp : o.run args physical observed with
      | error _ => rw [hl, hp] at pair; exact (show False from pair).elim
      | ok b =>
          obtain ⟨p, outP⟩ := b
          rw [hl, hp] at pair
          exact pair

/-- E2 for a flag chain under a compact plan: its byte steps, one per row, keep
the machines related; the mask is unchanged (the rows write no memory). -/
theorem chain_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {first : Op × List Arg} {rest : List (Op × List Arg)}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some (.chain first rest))
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.run output.text base (first :: rest).length state = .ok after ∧
      RelatedWith checked.program plan base holes (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have wf := checked_instruction_wf found foundInstruction
  obtain ⟨_, _, rows, flagsOk⟩ := Encode.wellFormed_chain wf
  have sourceStep : step runtime checked machine = executeInstr runtime checked (.chain first rest) machine := by
    simp [step, related.running, found, foundInstruction]
  rw [sourceStep] at nextRunning ⊢
  obtain ⟨after, flags, typed, stepEq⟩ := chain_running nextRunning
  rw [stepEq]
  have accepted := valid.instruction _ _ found _ _ foundInstruction
  simp only [instructionMatchesWith] at accepted
  have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
  have address := hatpc.offset found (by omega)
  have nextMapped := pcOffsetWith_next (plan := plan) found foundInstruction
  have nextSmall := AtPCWith.small valid nextMapped
  rw [instructionSize_chain] at nextMapped nextSmall
  obtain ⟨final, ran, related', rip'⟩ := chainRows_run (fun o args observed noMem stack related =>
      runRel_coreRelatedWith o args observed noMem stack related) (first :: rest) _ state machine.core {} []
    accepted address nextSmall rows flagsOk (Flags.agreeOn_nil _ _) related.core typed
  refine ⟨final, ran, ?_⟩
  have next := pc_next found foundInstruction
  simp only [Machine.advanceWith, next.1]
  exact ⟨related', related.running, by rw [hknone]; exact ⟨_, nextMapped, rip'⟩⟩

theorem unwind_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {source : MemAddr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (located : block.instructions[machine.pc.offset.toNat]? = some (.unwind source))
    (data : ReadableData holes (source.eval machine.core) 8)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RelatedWith checked.program plan base holes (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found located
  have sourceStep : step runtime checked machine = executeInstr runtime checked (.unwind source) machine := by
    simp [step, related.running, found, located]
  have next := pc_next found located
  rw [sourceStep, executeInstr_unwind] at nextRunning ⊢
  revert nextRunning
  cases hread : machine.core.memory.read64? (source.eval machine.core) with
  | error fault => intro nextRunning; simp [Machine.trap] at nextRunning
  | ok sp =>
    simp only
    cases hcut : cutAt sp machine.returns with
    | none => intro nextRunning; simp [Machine.trap] at nextRunning
    | some rest =>
      intro nextRunning
      simp only [Machine.advanceWith, next.1] at nextRunning ⊢
      have accepted := valid.instruction _ _ found _ _ located
      simp only [instructionMatchesWith, decodes, beq_iff_eq, Encode.instructionOperation] at accepted
      have indexBound := (Array.getElem?_eq_some_iff.mp located).1
      have address := hatpc.offset found (by omega)
      have mapped : pcOffsetWith? checked.program plan machine.pc =
          some (blockStartWith checked.program plan machine.pc.block.toNat +
            instructionOffset block machine.pc.offset.toNat) := by
        simp [pcOffsetWith?, found, show machine.pc.offset.toNat ≤ block.instructions.size by omega]
      have small := AtPCWith.small valid mapped
      have sameAddr : source.eval state.core = source.eval machine.core := by
        simp [MemAddr.eval, related.core.readReg]
      have physicalRead : state.core.memory.read64? (source.eval state.core) = .ok sp := by
        rw [sameAddr]
        change state.core.memory.read? .w64 (source.eval machine.core) = .ok sp
        rw [← related.core.memory.read? .w64 _ data]
        exact hread
      have linear : unwindRow.linear = true := rfl
      refine ⟨⟨state.core.setReg .rsp sp, state.rip + UInt64.ofNat (instructionSize (.unwind source)), state.flags⟩,
        ?_, ?_, nextRunning, ?_⟩
      · rw [step_decoded address small accepted, Encode.execute_linear linear, unwindRow_exec, physicalRead]
      · refine ⟨(related.core.setReg .rsp sp).registers, related.core.xmms, related.core.zmms, related.core.memory, ?_⟩
        exact related.core.frames.suffix (cutAt_suffix hcut)
      · rw [hknone]
        refine ⟨_, pcOffsetWith_next (plan := plan) found located, ?_⟩
        simp [address, UInt64.ofNat_add, UInt64.add_assoc]

theorem call_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {target : BlockId}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some (.call target))
    (aligned : SysV.callSiteAligned (machine.core.readReg .rsp) = true)
    (writable : Memory.rangeAllowed machine.core.memory.writable (machine.core.readReg .rsp - 8) 8 = true)
    (disjoint : FramesDisjoint machine.returns (machine.core.readReg .rsp - 8) 8) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RelatedWith checked.program plan base (addRange holes (machine.core.readReg .rsp - 8) 8)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have accepted := valid.instruction _ _ found _ _ foundInstruction
  change targets32 _ _ _ _ .call 5 target = true at accepted
  obtain ⟨targetBound, fits, fetched⟩ := targets32_sound accepted
  have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
  have address := hatpc.offset found (by omega)
  have mapped : pcOffsetWith? checked.program plan machine.pc =
      some (blockStartWith checked.program plan machine.pc.block.toNat + instructionOffset block machine.pc.offset.toNat) := by
    simp [pcOffsetWith?, found, show machine.pc.offset.toNat ≤ block.instructions.size by omega]
  have physicalFetch := step_decoded address (AtPCWith.small valid mapped) fetched
  have next := pc_next found foundInstruction
  have continuation := pcOffsetWith_next (plan := plan) found foundInstruction
  have size : instructionSize (.call target) = 5 := rfl
  rw [size] at continuation
  let nextOffset := blockStartWith checked.program plan machine.pc.block.toNat +
    instructionOffset block machine.pc.offset.toNat + 5
  have nextAddress : state.rip + 5 = base + UInt64.ofNat nextOffset := by
    simp [nextOffset, address, UInt64.ofNat_add, UInt64.add_assoc]
  have resolved := Encode.relative_resolves_base base nextOffset (blockStartWith checked.program plan target.toNat) fits
  have sourceStep : step runtime checked machine =
      Encode.typedCallState machine target { machine.pc with offset := machine.pc.offset + 1 } := by
    simp [step, related.running, found, foundInstruction, executeInstr, aligned, hasBlock_of_bound targetBound,
      next.1, Memory.write64?, Memory.write?, Width.bytes, writable, Encode.typedCallState, Memory.write64]
  let physicalAfter : ByteEval.State := {
    core := { state.core.setReg .rsp (machine.core.readReg .rsp - 8) with
      memory := state.core.memory.write64 (machine.core.readReg .rsp - 8) (state.rip + 5) }
    rip := base + UInt64.ofNat (blockStartWith checked.program plan target.toNat), flags := state.flags }
  have physicalStep : ByteEval.step output.text base state = .ok physicalAfter := by
    rw [physicalFetch]
    simp only [ByteEval.execute, Memory.write64?, Memory.write?, Width.bytes, ← related.core.readReg .rsp,
      ← related.core.memory.writable, writable, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
    change Except.ok (ByteEval.State.mk physicalAfter.core
      (ByteEval.relative (state.rip + 5) (displacement nextOffset (blockStartWith checked.program plan target.toNat)))
      state.flags) = _
    rw [nextAddress]
    change Except.ok (ByteEval.State.mk physicalAfter.core
      (ByteEval.relative (base + UInt64.ofNat nextOffset)
        (Int32.ofInt ((blockStartWith checked.program plan target.toNat : Int) - nextOffset)).toUInt32)
      state.flags) = _
    rw [resolved]
  refine ⟨physicalAfter, physicalStep, ?_⟩
  rw [sourceStep]
  refine ⟨?_, related.running, by simp only [Encode.typedCallState, hknone]; exact ⟨_, target_entry_with targetBound, rfl⟩⟩
  refine ⟨(related.core.setReg .rsp _).registers, related.core.xmms, related.core.zmms, ?_, ?_⟩
  · exact related.core.memory.write_different _ _ _ 8
  · intro frame member
    change frame ∈ _ :: machine.returns at member
    rcases List.mem_cons.mp member with equal | member
    · subst frame
      exact ⟨nextOffset, continuation, by simpa [physicalAfter, Memory.read64_write64] using nextAddress⟩
    · exact related.core.frames.write _ _ 8 disjoint frame member

theorem ret_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (term : block.terminator = .ret)
    (frame : ReturnFrame) (rest : List ReturnFrame) (returns : machine.returns = frame :: rest)
    (stack : machine.core.readReg .rsp = frame.returnSlot)
    (typedRead : machine.core.memory.read64? frame.returnSlot = .ok frame.continuation.encode)
    (saved : machine.core.calleeSavedMatch frame.calleeSaved = true) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RelatedWith checked.program plan base holes (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_not_kernel found (by intro k h; rw [term] at h; cases h)
  obtain ⟨offset, continuation, slot⟩ := related.core.frames frame (by simp [returns])
  have allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true := by
    by_cases allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true
    · exact allowed
    · simp [Memory.read64?, Memory.read?, Width.bytes, allowed] at typedRead
  have physicalRead : state.core.memory.read64? frame.returnSlot = .ok (base + UInt64.ofNat offset) := by
    simp only [Memory.read64?, Memory.read?, ← related.core.memory.readable, Width.bytes, allowed, ↓reduceIte]
    exact congrArg Except.ok slot
  have sourceStep : step runtime checked machine =
      { machine with core := machine.core.setReg .rsp (frame.returnSlot + 8), pc := frame.continuation, returns := rest } := by
    rw [source_terminator runtime machine related.running found position, term]
    simp [executeTerminator, returns, stack, typedRead, saved]
  have fetched := valid.terminator _ _ found
  have decode : Decode.decodeAt output.text
      (blockStartWith checked.program plan machine.pc.block.toNat + instructionOffset block block.instructions.size) =
      some ⟨.ret, 1⟩ := by
    simpa [term, terminatorMatchesWith, decodes, beq_iff_eq] using fetched
  have address := hatpc.offset found (by omega)
  rw [position] at address
  have bound := terminator_bound_with (plan := plan) found
  have textBound := valid.textBound
  rw [term] at bound
  have one := step_decoded address (by simp only [terminatorSizeWith] at bound; omega) decode
  let after : ByteEval.State := ⟨state.core.setReg .rsp (frame.returnSlot + 8), base + UInt64.ofNat offset, state.flags⟩
  have executed : ByteEval.step output.text base state = .ok after := by
    rw [one]
    simp [Encode.execute_ret, ← related.core.readReg .rsp, stack, physicalRead, after]
  refine ⟨after, executed, ?_⟩
  rw [sourceStep]
  refine ⟨?_, related.running, by rw [hknone]; exact ⟨offset, continuation, rfl⟩⟩
  have core := related.core.setReg .rsp (frame.returnSlot + 8)
  refine ⟨core.registers, core.xmms, core.zmms, core.memory, ?_⟩
  intro remaining member
  exact core.frames remaining (by simp [returns, member])

/-- Certified `Terminator.externBlob k` return step under a compact `EncodingPlan`. -/
theorem externBlob_ret_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {k : ExternBlob}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (term : block.terminator = .externBlob k)
    (atRet : (machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat = k.retOffset)
    (frame : ReturnFrame) (rest : List ReturnFrame) (returns : machine.returns = frame :: rest)
    (stack : machine.core.readReg .rsp = frame.returnSlot)
    (typedRead : machine.core.memory.read64? frame.returnSlot = .ok frame.continuation.encode)
    (saved : machine.core.calleeSavedMatch frame.calleeSaved = true) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RelatedWith checked.program plan base holes (step runtime checked machine) after := by
  obtain ⟨hrip, _⟩ := related.pc.at_kernel found position term
  obtain ⟨offset, continuation, slot⟩ := related.core.frames frame (by simp [returns])
  have allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true := by
    by_cases allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true
    · exact allowed
    · simp [Memory.read64?, Memory.read?, Width.bytes, allowed] at typedRead
  have physicalRead : state.core.memory.read64? frame.returnSlot = .ok (base + UInt64.ofNat offset) := by
    simp only [Memory.read64?, Memory.read?, ← related.core.memory.readable, Width.bytes, allowed, ↓reduceIte]
    exact congrArg Except.ok slot
  have sourceStep : step runtime checked machine =
      { machine with
        core := machine.core.setReg .rsp (frame.returnSlot + 8)
        pc := frame.continuation
        returns := rest
        kernel := none } := by
    rw [source_terminator runtime machine related.running found position, term]
    simp [executeTerminator, atRet, returns, stack, typedRead, saved]
  have hwf := checked.externBlob_wf found term
  have fetched := valid.terminator _ _ found
  simp only [term, terminatorMatchesWith] at fetched
  have decode := decodeAt_ret_of_externBlob hwf fetched
  have bound := terminator_bound_with (plan := plan) found
  have textBound := valid.textBound
  rw [term] at bound
  have hrelEq : (machine.kernel.getD { relRip := 0, flags := {} }).relRip = UInt64.ofNat k.retOffset := by
    rw [← atRet, UInt64.ofNat_toNat]
  have address : state.rip = base + UInt64.ofNat
      (blockStartWith checked.program plan machine.pc.block.toNat + instructionOffset block block.instructions.size + k.retOffset) := by
    rw [hrip, hrelEq, UInt64.add_assoc, ← UInt64.ofNat_add]
  have hretLt : k.retOffset < k.size := k.retOffset_lt_of_wf hwf
  have hsmall : blockStartWith checked.program plan machine.pc.block.toNat +
      instructionOffset block block.instructions.size + k.retOffset < UInt64.size := by
    simp only [terminatorSizeWith] at bound; omega
  have one := step_decoded address hsmall decode
  let after : ByteEval.State := ⟨state.core.setReg .rsp (frame.returnSlot + 8), base + UInt64.ofNat offset, state.flags⟩
  have executed : ByteEval.step output.text base state = .ok after := by
    rw [one]
    simp [Encode.execute_ret, ← related.core.readReg .rsp, stack, physicalRead, after]
  refine ⟨after, executed, ?_⟩
  rw [sourceStep]
  refine ⟨?_, related.running, offset, continuation, rfl⟩
  have core := related.core.setReg .rsp (frame.returnSlot + 8)
  refine ⟨core.registers, core.xmms, core.zmms, core.memory, ?_⟩
  intro remaining member
  exact core.frames remaining (by simp [returns, member])

/-- Certified `Terminator.externBlob k` intra-kernel byte step under a compact `EncodingPlan`. -/
theorem externBlob_step_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {block : Block} {k : ExternBlob}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (term : block.terminator = .externBlob k)
    (notRet : (machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat ≠ k.retOffset)
    (safe : ByteStepSafe holes machine.returns k.bytes (machine.kernel.getD { relRip := 0, flags := {} }).relRip machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      RelatedWith checked.program plan base
        (byteStepHoles holes k.bytes (machine.kernel.getD { relRip := 0, flags := {} }).relRip machine.core)
        (step runtime checked machine) after := by
  obtain ⟨hrip, hfl⟩ := related.pc.at_kernel found position term
  have sourceStep := source_terminator runtime machine related.running found position
  rw [term] at sourceStep
  have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = false :=
    beq_false_of_ne notRet
  simp only [executeTerminator, hbeq, Bool.false_eq_true, ↓reduceIte] at sourceStep
  cases hstep : ByteEval.step k.bytes 0
      ⟨machine.core, (machine.kernel.getD { relRip := 0, flags := {} }).relRip,
        (machine.kernel.getD { relRip := 0, flags := {} }).flags⟩ with
  | error e =>
      rw [hstep] at sourceStep
      cases e <;> simp [sourceStep, Machine.trap] at nextRunning
  | ok next =>
      rw [hstep] at sourceStep
      have fetched := valid.terminator _ _ found
      simp only [term, terminatorMatchesWith] at fetched
      have hdrop : output.text.data.toList.drop
          (blockStartWith checked.program plan machine.pc.block.toNat + instructionOffset block block.instructions.size) =
          k.bytes.data.toList ++ output.text.data.toList.drop
            (blockStartWith checked.program plan machine.pc.block.toNat + instructionOffset block block.instructions.size + k.size) := by
        simpa [ExternBlob.size, ExternBlob.bytes] using bytesMatchList_drop fetched
      have bound := terminator_bound_with (plan := plan) found
      have textBound := valid.textBound
      rw [term] at bound
      have hbound : blockStartWith checked.program plan machine.pc.block.toNat +
          instructionOffset block block.instructions.size + k.size < UInt64.size := by
        simp only [terminatorSizeWith] at bound; omega
      have hrelCore : ByteCoreRel holes machine.core state.core :=
        ⟨related.core.registers, related.core.xmms, related.core.zmms, related.core.memory⟩
      obtain ⟨physAfter, hpStep, hpRip, hpFl, hpRel, hpOut⟩ :=
        byteStep_sim_core hdrop hbound hrelCore hfl safe hstep hrip
      refine ⟨physAfter, hpStep, ?_⟩
      rw [sourceStep]
      refine ⟨⟨hpRel.registers, hpRel.xmms, hpRel.zmms, hpRel.memory, ?_⟩, related.running,
        block, found, position, ⟨k, term⟩, hpRip, hpFl⟩
      intro frame member
      obtain ⟨foff, fcont, fslot⟩ := related.core.frames frame member
      refine ⟨foff, fcont, ?_⟩
      rw [← fslot]
      apply Memory.readLittle_congr
      intro i hi
      exact hpOut (frame.returnSlot + UInt64.ofNat i) (fun acc hacc j hj =>
        safe.2.2.2 acc hacc frame member i hi j hj)

theorem safe_progress_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    (safe : SafeAt checked.program holes machine)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ count after,
      (0 < count ∨ (0 < machine.pc.offset.toNat ∧ (step runtime checked machine).pc.offset.toNat = 0)) ∧
      count ≤ maxChain + maxPadSteps plan ∧
      ByteEval.run output.text base count state = .ok after ∧
      RelatedWith checked.program plan base (holeStep checked.program machine holes)
        (step runtime checked machine) after := by
  obtain ⟨block, found, _⟩ := related.pc.block_info
  cases foundInstruction : block.instructions[machine.pc.offset.toNat]? with
  | some instruction =>
      by_cases linear : Encode.linearInstruction instruction = true
      · have access : OperationSafe holes machine.returns (Encode.instructionOperation instruction) machine.core := by
          cases instruction <;> simp_all [SafeAt, Encode.linearInstruction]
        have changed : holeStep checked.program machine holes =
            nextHoles holes (Encode.instructionOperation instruction) machine.core := by
          cases instruction <;> simp_all [holeStep, Encode.linearInstruction]
        obtain ⟨after, executed, next⟩ := paired_linear_progress_with valid runtime machine base holes state related
          found foundInstruction linear access nextRunning
        exact ⟨1, after, .inl (by omega), by simp only [maxChain]; omega, by simp [ByteEval.run, executed], changed.symm ▸ next⟩
      · cases instruction
        case op o args => exact absurd (checked_linear found foundInstruction) linear
        case call target =>
          simp only [SafeAt, found, foundInstruction] at safe
          obtain ⟨after, executed, next⟩ := call_progress_with valid runtime machine base holes state related
            found foundInstruction safe.1 safe.2.1 safe.2.2
          refine ⟨1, after, .inl (by omega), by simp only [maxChain]; omega, by simp [ByteEval.run, executed], ?_⟩
          simpa only [holeStep, found, foundInstruction] using next
        case callRuntime intrinsic => simp [SafeAt, found, foundInstruction] at safe
        case fused producer pargs consumer cargs =>
          simp only [SafeAt, found, foundInstruction] at safe
          obtain ⟨after, executed, next⟩ := fused_progress_with valid runtime machine base holes state related
            found foundInstruction safe.1 safe.2 nextRunning
          refine ⟨2, after, .inl (by omega), by simp only [maxChain]; omega, executed, ?_⟩
          simpa only [holeStep, found, foundInstruction] using next
        case chain first rest =>
          have wf := checked_instruction_wf found foundInstruction
          obtain ⟨_, short, _, _⟩ := Encode.wellFormed_chain wf
          obtain ⟨after, executed, next⟩ := chain_progress_with valid runtime machine base holes state related
            found foundInstruction nextRunning
          refine ⟨(first :: rest).length, after, .inl (by simp), by omega,
            executed, ?_⟩
          simpa only [holeStep, found, foundInstruction] using next
        case unwind source =>
          simp only [SafeAt, found, foundInstruction] at safe
          have data : ReadableData holes (source.eval machine.core) 8 :=
            safe.1 ⟨source.eval machine.core, 8⟩ (by simp)
          obtain ⟨after, executed, next⟩ := unwind_progress_with valid runtime machine base holes state related
            found foundInstruction data nextRunning
          refine ⟨1, after, .inl (by omega), by simp only [maxChain]; omega, by simp [ByteEval.run, executed], ?_⟩
          have unchanged : holeStep checked.program machine holes = holes := by
            simp [holeStep, found, foundInstruction, nextHoles, clearAccesses]
          rwa [unchanged]
  | none =>
      simp only [SafeAt, found, foundInstruction] at safe
      cases hterm : block.terminator with
      | ret =>
          have access := safe.2
          rw [hterm] at access
          cases returns : machine.returns with
          | nil =>
              simp [source_terminator runtime machine related.running found safe.1, hterm,
                executeTerminator, returns] at nextRunning
          | cons frame rest =>
              simp only [returns] at access
              obtain ⟨after, executed, next⟩ := ret_progress_with valid runtime machine base holes state related
                found safe.1 hterm frame rest returns access.1 access.2.1 access.2.2
              refine ⟨1, after, .inl (by omega), by simp only [maxChain]; omega, by simp [ByteEval.run, executed], ?_⟩
              simpa only [holeStep, found, foundInstruction, hterm, terminatorHoles] using next
      | externBlob k =>
          have access := safe.2
          rw [hterm] at access
          dsimp only at access
          by_cases hatRet : (machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat = k.retOffset
          · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
              beq_iff_eq.mpr hatRet
            simp only [hbeq, ↓reduceIte] at access
            cases returns : machine.returns with
            | nil =>
                simp [source_terminator runtime machine related.running found safe.1, hterm,
                  executeTerminator, hbeq, returns] at nextRunning
            | cons frame rest =>
                simp only [returns] at access
                obtain ⟨after, executed, next⟩ := externBlob_ret_progress_with valid runtime machine base holes state related
                  found safe.1 hterm hatRet frame rest returns access.1 access.2.1 access.2.2
                refine ⟨1, after, .inl (by omega), by simp only [maxChain]; omega, by simp [ByteEval.run, executed], ?_⟩
                simpa only [holeStep, found, foundInstruction, hterm, terminatorHoles, hbeq, ↓reduceIte] using next
          · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = false :=
              beq_false_of_ne hatRet
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at access
            obtain ⟨after, executed, next⟩ := externBlob_step_progress_with valid runtime machine base holes state related
              found safe.1 hterm hatRet access nextRunning
            refine ⟨1, after, .inl (by omega), by simp only [maxChain]; omega, by simp [ByteEval.run, executed], ?_⟩
            simpa only [holeStep, found, foundInstruction, hterm, terminatorHoles, hbeq, Bool.false_eq_true, ↓reduceIte] using next
      | jump _ | tailCall _ | branch _ _ _ _ _ _ =>
          have access : TerminatorSafe holes machine.returns block.terminator machine.core := by
            have terminatorSafe := safe.2
            rw [hterm] at terminatorSafe ⊢
            exact terminatorSafe
          obtain ⟨count, after, positive, countBound, executed, next⟩ :=
            paired_control_progress_with valid runtime machine base holes state related found safe.1
              (by rw [hterm]; simp) (by intro k; rw [hterm]; simp) access nextRunning
          refine ⟨count, after, positive, by simp only [maxChain]; omega, executed, ?_⟩
          simpa only [holeStep, found, foundInstruction] using next

theorem final_ret_with {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (machine : Machine) (base : Word) (holes : Holes) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    (safe : SafeAt checked.program holes machine) {result returnAddress : Word}
    (halted : (step runtime checked machine).status = .halted result)
    (slot : (step runtime checked machine).core.memory.read64?
      ((step runtime checked machine).core.readReg .rsp) = .ok returnAddress) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧ after.rip = returnAddress ∧
      CoreRelatedWith checked.program plan base holes []
        ((step runtime checked machine).core.setReg .rsp ((step runtime checked machine).core.readReg .rsp + 8))
        after.core := by
  obtain ⟨block, found, position, term, returns, coreEqual⟩ := halting_shape runtime machine related.running halted
  have none : block.instructions[machine.pc.offset.toNat]? = none := by simp [position]
  have data : ReadableData holes (machine.core.readReg .rsp) 8 := by
    rcases term with hret | ⟨k, hk, hatRet⟩
    · simpa [SafeAt, found, none, hret, returns, position] using safe
    · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
        beq_iff_eq.mpr hatRet
      simpa [SafeAt, found, none, hk, hbeq, returns, position] using safe
  rw [coreEqual] at slot
  have readEqual := related.core.memory.read? .w64 (machine.core.readReg .rsp) data
  have physicalRead : state.core.memory.read64? (state.core.readReg .rsp) = .ok returnAddress := by
    rw [← related.core.readReg .rsp]
    change state.core.memory.read? .w64 (machine.core.readReg .rsp) = .ok returnAddress
    rw [← readEqual]
    exact slot
  have one : ByteEval.step output.text base state = ByteEval.execute ⟨.ret, 1⟩ state := by
    rcases term with hret | ⟨k, hk, hatRet⟩
    · obtain ⟨_, hatpc⟩ := related.pc.none_of_not_kernel found (by intro k h; rw [hret] at h; cases h)
      have decode := valid.terminator _ _ found
      simp only [hret, terminatorMatchesWith, decodes, beq_iff_eq] at decode
      have address := hatpc.offset found (by omega)
      rw [position] at address
      have bound := terminator_bound_with (plan := plan) found
      have textBound := valid.textBound
      rw [hret] at bound
      exact step_decoded address (by simp only [terminatorSizeWith] at bound; omega) decode
    · obtain ⟨hrip, _⟩ := related.pc.at_kernel found position hk
      have hwf := checked.externBlob_wf found hk
      have fetched := valid.terminator _ _ found
      simp only [hk, terminatorMatchesWith] at fetched
      have decode := decodeAt_ret_of_externBlob hwf fetched
      have bound := terminator_bound_with (plan := plan) found
      have textBound := valid.textBound
      rw [hk] at bound
      have hrelEq : (machine.kernel.getD { relRip := 0, flags := {} }).relRip = UInt64.ofNat k.retOffset := by
        rw [← hatRet, UInt64.ofNat_toNat]
      have address : state.rip = base + UInt64.ofNat
          (blockStartWith checked.program plan machine.pc.block.toNat + instructionOffset block block.instructions.size + k.retOffset) := by
        rw [hrip, hrelEq, UInt64.add_assoc, ← UInt64.ofNat_add]
      have hretLt : k.retOffset < k.size := k.retOffset_lt_of_wf hwf
      exact step_decoded address (by simp only [terminatorSizeWith] at bound; omega) decode
  let after : ByteEval.State := ⟨state.core.setReg .rsp (state.core.readReg .rsp + 8), returnAddress, state.flags⟩
  refine ⟨after, ?_, rfl, ?_⟩
  · rw [one]
    simp [Encode.execute_ret, physicalRead, after]
  · change CoreRelatedWith _ _ _ _ _ _ (state.core.setReg .rsp (state.core.readReg .rsp + 8))
    rw [coreEqual, ← related.core.readReg .rsp, ← returns]
    exact related.core.setReg .rsp _

/-- Complete terminating stream soundness with nested internal calls, `fused`
pairs, `unwind`, short `rel8` jumps/branches, and aligned multi-byte NOPs. -/
theorem run_with_calls_compact {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals)
    (runtime : Runtime) (base : Word) (fuel : Nat) (holes : Holes) (machine : Machine)
    (state : ByteEval.State) (related : RelatedWith checked.program plan base holes machine state)
    (safe : SafeTrace runtime checked fuel holes machine)
    {after : Machine} {result returnAddress : Word}
    (execution : X86.run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalHoles finalState, 0 < count ∧ count ≤ (maxChain + maxPadSteps plan) * fuel ∧
      ByteEval.run output.text base count state = .ok finalState ∧ finalState.rip = returnAddress ∧
      CoreRelatedWith checked.program plan base finalHoles []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core := by
  induction fuel generalizing holes machine state with
  | zero =>
      have same : machine = after := execution
      rw [← same, related.running] at halted
      contradiction
  | succ fuel ih =>
      rw [run_succ] at execution
      obtain ⟨safeAt, restSafe⟩ := safe
      cases nextStatus : (step runtime checked machine).status with
      | running =>
          obtain ⟨first, middle, positive, bound, one, next⟩ :=
            safe_progress_with valid runtime machine base holes state related safeAt nextStatus
          simp only [nextStatus] at restSafe
          obtain ⟨rest, finalHoles, finalState, restPositive, restBound, remaining, returned, core⟩ :=
            ih _ _ _ next restSafe execution
          refine ⟨first + rest, finalHoles, finalState, by omega, ?_, ?_, returned, core⟩
          · rw [Nat.mul_succ]; omega
          · rw [byte_run_add, one]
            exact remaining
      | trapped fault =>
          rw [run_of_not_running _ _ _ _ (by simp [nextStatus])] at execution
          rw [← execution, nextStatus] at halted
          contradiction
      | halted value =>
          rw [run_of_not_running _ _ _ _ (by simp [nextStatus])] at execution
          obtain ⟨finalState, last, returned, core⟩ :=
            final_ret_with valid runtime machine base holes state related safeAt nextStatus (execution ▸ slot)
          refine ⟨1, holes, finalState, by omega, ?_, by simp [ByteEval.run, last], returned, execution ▸ core⟩
          have : 1 ≤ maxChain + maxPadSteps plan := by simp only [maxChain]; omega
          exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos fuel))

/-! ### Initial states and ELF entry offset -/

theorem blockOffsetsWith_get {program : Program} {plan : EncodingPlan} {index : Nat}
    (bound : index < program.blocks.size) :
    (blockOffsetsWith program plan)[index]? = some (blockStartWith program plan index) := by
  simp [blockOffsetsWith, bound]

theorem Valid.entryOffset {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program plan output externals) :
    output.blockOffsets[checked.program.entry.toNat]? =
      some (blockStartWith checked.program plan checked.program.entry.toNat) := by
  rw [valid.offsets]
  exact blockOffsetsWith_get (checked_entry_bound checked)

theorem initial_running_with (checked : Checked) (plan : EncodingPlan) (base : Word)
    (core : Core) (flags : ByteEval.Flags) :
    RunningAtWith checked.program plan base (Machine.initial checked core)
      ⟨core, base + UInt64.ofNat (blockStartWith checked.program plan checked.program.entry.toNat), flags⟩ :=
  ⟨rfl, rfl, rfl, _, target_entry_with (checked_entry_bound checked), rfl⟩

theorem initial_related_with (checked : Checked) (plan : EncodingPlan) (base : Word)
    (core : Core) (flags : ByteEval.Flags) :
    RelatedWith checked.program plan base (fun _ => False) (Machine.initial checked core)
      ⟨core, base + UInt64.ofNat (blockStartWith checked.program plan checked.program.entry.toNat), flags⟩ :=
  ⟨⟨rfl, rfl, rfl, MemoryRelated.refl _, fun _ h => by cases h⟩,
    rfl, _, target_entry_with (checked_entry_bound checked), rfl⟩

end IxCC.X86.StreamCompact

/-! ## Whole-ELF-object execution for compact streams (`ObjectEval`) -/

namespace IxCC.X86.ObjectEval

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream IxCC.X86.StreamCompact

/-- Whole-object execution for every call-free terminating typed run encoded
with short `rel8` jumps/branches and/or aligned multi-byte NOP padding. -/
theorem run_from_typed_compact {checked : Checked} {plan : EncodingPlan} {input : ELF.Input} {bytes : ByteArray}
    (stream : StreamCompact.Valid checked.program plan input.encoded) (object : ELF.Valid input bytes)
    (entry : input.entryBlock = checked.program.entry) (free : Stream.CallFree checked.program)
    (runtime : Runtime) (base : Word) (fuel : Nat) (core : Core) (flags : ByteEval.Flags)
    {after : Machine} {result returnAddress : Word}
    (execution : X86.runFrom runtime checked fuel core = after) (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalState, 0 < count ∧ count ≤ (3 + maxPadSteps plan) * fuel ∧
      run bytes input.exportName base count core flags = .ok finalState ∧
      Stream.Returned after.core returnAddress finalState := by
  obtain ⟨count, finalState, positive, bound, executed, returned⟩ :=
    StreamCompact.run_to_return_compact stream free runtime base fuel (Machine.initial checked core) _
      (StreamCompact.initial_running_with checked plan base core flags) execution halted slot
  have selected := object.entry
  rw [entry, stream.entryOffset] at selected
  refine ⟨count, finalState, positive, bound, ?_, returned⟩
  simp [run, object.text, selected, executed, Except.mapError]

/-- Whole-object execution with nested internal calls, `fused` instructions,
`unwind`, short `rel8` jumps/branches, and aligned multi-byte NOP padding. -/
theorem run_with_calls_compact {checked : Checked} {plan : EncodingPlan} {input : ELF.Input} {bytes : ByteArray}
    (stream : StreamCompact.Valid checked.program plan input.encoded) (object : ELF.Valid input bytes)
    (entry : input.entryBlock = checked.program.entry)
    (runtime : Runtime) (base : Word) (fuel : Nat) (core : Core) (flags : ByteEval.Flags)
    (safe : Stream.SafeTrace runtime checked fuel (fun _ => False) (Machine.initial checked core))
    {after : Machine} {result returnAddress : Word}
    (execution : X86.runFrom runtime checked fuel core = after) (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count holes finalState, 0 < count ∧ count ≤ (maxChain + maxPadSteps plan) * fuel ∧
      run bytes input.exportName base count core flags = .ok finalState ∧ finalState.rip = returnAddress ∧
      StreamCompact.CoreRelatedWith checked.program plan base holes []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core := by
  obtain ⟨count, holes, finalState, positive, bound, executed, returned, related⟩ :=
    StreamCompact.run_with_calls_compact stream runtime base fuel (fun _ => False) (Machine.initial checked core) _
      (StreamCompact.initial_related_with checked plan base core flags) safe execution halted slot
  have selected := object.entry
  rw [entry, stream.entryOffset] at selected
  refine ⟨count, holes, finalState, positive, bound, ?_, returned, related⟩
  simp [run, object.text, selected, executed, Except.mapError]

end IxCC.X86.ObjectEval
