import IxCC.X86.Exe.Shell
import IxCC.X86.EncodeK

/-!
# The shell's encoder in kernel-evaluable style (`Shell.encodeK`)

`Shell.encode` appends `ByteArray`s chunk by chunk and patches the text with `ByteArray.set!`;
in a kernel a `ByteArray` is a list whose reference `append` copies it element by element through
`Array.extract`, so the encoder is quadratic there (the executable writer's plan of fib: about
2.7e10 IxVM instructions, three times the certificate checker). `encodeK` is the same encoder over
lists (`ChunkK`, the text a `List UInt8` patched by `Encode.patchK`), with the `ByteArray` and the
`Array`s of `Encoded` built only at the end. `encodeK_eq` proves the two equal; the planner
(`X86.Exe.planK`) runs `encodeK`.
-/

namespace IxCC.X86.Exe.Shell

/-- A chunk over lists. -/
structure ChunkK where
  bytes : List UInt8 := []
  fixups : List Fixup := []

def Chunk.toK (c : Chunk) : ChunkK := ⟨c.bytes.data.toList, c.fixups.toList⟩

def ChunkK.append (left right : ChunkK) : ChunkK :=
  { bytes := left.bytes ++ right.bytes
    fixups := left.fixups ++ right.fixups.map fun f => { f with offset := left.bytes.length + f.offset } }

theorem Chunk.toK_append (a b : Chunk) : (a.append b).toK = a.toK.append b.toK := by
  simp only [Chunk.append, ChunkK.append, Chunk.toK, ByteArray.toList_data_append, Array.toList_append,
    Array.toList_map, Encode.size_eq_length]

/-- `ofEncode` over lists. -/
def ofEncodeK (c : Encode.ChunkK) : ChunkK :=
  { bytes := c.bytes
    fixups := c.fixups.filterMap fun f =>
      match f.target with
      | .block b => some { offset := f.offset, target := .block b }
      | .intrinsic _ => none }

theorem ofEncode_toK (c : Encode.Chunk) : (ofEncode c).toK = ofEncodeK c.toK := by
  simp only [ofEncode, ofEncodeK, Chunk.toK, Encode.Chunk.toK, Array.toList_filterMap]
  rfl

def encodeInstrK : Instr → ChunkK
  | .instr i => ofEncodeK (Encode.encodeInstrK i)
  | .syscall => ⟨[0x0f, 0x05], []⟩
  | .ud2 => ⟨[0x0f, 0x0b], []⟩
  | .callExport symbol =>
    let bytes := Encode.encodeList Op.callRel32 [.imm 0]
    ⟨bytes, [{ offset := bytes.length - 4, target := .export symbol }]⟩

theorem encodeInstr_toK (i : Instr) : (encodeInstr i).toK = encodeInstrK i := by
  cases i with
  | instr i => simp only [encodeInstr, encodeInstrK, ofEncode_toK, Encode.encodeInstr_toK]
  | syscall => rfl
  | ud2 => rfl
  | callExport s => rfl

def encodeBlockK (b : Block) : ChunkK :=
  (b.instructions.toList.foldl (fun (c : ChunkK) i => c.append (encodeInstrK i)) ({} : ChunkK)).append
    (ofEncodeK (Encode.encodeTerminatorK b.terminator))

private theorem foldl_toK (instructions : List Instr) (acc : Chunk) :
    (instructions.foldl (fun c i => c.append (encodeInstr i)) acc).toK =
      instructions.foldl (fun c i => c.append (encodeInstrK i)) acc.toK := by
  induction instructions generalizing acc with
  | nil => rfl
  | cons i is ih => simp only [List.foldl_cons, ih, Chunk.toK_append, encodeInstr_toK]

theorem encodeBlock_toK (b : Block) : (encodeBlock b).toK = encodeBlockK b := by
  unfold encodeBlock encodeBlockK
  rw [Chunk.toK_append, ← Array.foldl_toList, foldl_toK, ofEncode_toK, Encode.encodeTerminator_toK]
  rfl

/-- Each chunk's offset: the lengths of the chunks before it. -/
def layoutK : List ChunkK → Nat → List Nat
  | [], _ => []
  | chunk :: chunks, cursor => cursor :: layoutK chunks (cursor + chunk.bytes.length)

private theorem layout_foldl (chunks : List Chunk) (offsets : Array Nat) (cursor : Nat) :
    (chunks.foldl (fun acc c => (acc.fst.push acc.snd, acc.snd + c.bytes.size)) (offsets, cursor)).fst.toList =
      offsets.toList ++ layoutK (chunks.map Chunk.toK) cursor := by
  induction chunks generalizing offsets cursor with
  | nil => simp [layoutK]
  | cons chunk chunks ih =>
    rw [List.foldl_cons, ih]
    simp only [Array.toList_push, List.map_cons, layoutK, List.append_assoc, List.singleton_append]
    rfl

private theorem concat_foldl (chunks : List Chunk) (acc : ByteArray) :
    (chunks.foldl (fun out c => out ++ c.bytes) acc).data.toList =
      acc.data.toList ++ (chunks.map Chunk.toK).flatMap (·.bytes) := by
  induction chunks generalizing acc with
  | nil => simp
  | cons chunk chunks ih =>
    simp only [List.foldl_cons, ih, ByteArray.toList_data_append, List.map_cons, List.flatMap_cons,
      List.append_assoc, Chunk.toK]

/-- A loop step's result with its state mapped. -/
def stepMap {σ τ : Type} (ψ : τ → σ) : ForInStep τ → ForInStep σ
  | .done b => .done (ψ b)
  | .yield b => .yield (ψ b)

/-- **Two loops in `Except` agree through a state map** when every step does. -/
theorem forIn_map {α σ τ ε : Type} (ψ : τ → σ) (f : α → σ → Except ε (ForInStep σ))
    (g : α → τ → Except ε (ForInStep τ)) (h : ∀ a s, f a (ψ s) = (g a s).map (stepMap ψ)) :
    ∀ (l : List α) (s : τ), forIn l (ψ s) f = (forIn l s g).map ψ
  | [], _ => rfl
  | a :: l, s => by
    simp only [List.forIn_cons, h]
    cases g a s with
    | error e => rfl
    | ok r =>
      cases r with
      | done b => rfl
      | yield b => exact forIn_map ψ f g h l b

/-- The encoder's loop state over lists: the text and the export calls. -/
abbrev StateK := List UInt8 × List (Nat × String)

/-- One fixup of a chunk at `base` (the inner loop of `encode`, over lists). -/
def fixupStepK (offsets : List Nat) (base : Nat) (f : Fixup) (s : StateK) :
    Except Error (ForInStep StateK) :=
  let pos := base + f.offset
  match f.target with
  | .export symbol => pure (.yield (s.1, s.2 ++ [(pos, symbol)]))
  | .block b =>
    match offsets[b.toNat]? with
    | some target =>
      let displacement := Int.ofNat target - Int.ofNat (pos + 4)
      if Encode.fitsSigned32 displacement = true then
        match Encode.patchK s.1 pos displacement with
        | .ok text => pure (.yield (text, s.2))
        | .error _ => throw (Error.displacement pos)
      else throw (Error.displacement pos)
    | none => throw Error.invalid

/-- One chunk at its offset (the outer loop of `encode`, over lists). -/
def chunkStepK (offsets : List Nat) (x : ChunkK × Nat) (s : StateK) : Except Error (ForInStep StateK) := do
  let s ← forIn x.1.fixups s (fixupStepK offsets x.2)
  pure (.yield s)

/-- `encode` over lists (`encodeK_eq`). -/
def encodeK (p : Program) : Except Error Encoded :=
  if p.valid = true then
    let chunks := p.blocks.toList.map encodeBlockK
    let offsets := layoutK chunks 0
    match forIn (chunks.zip offsets) (chunks.flatMap (·.bytes), []) (chunkStepK offsets) with
    | .ok (text, calls) => .ok { text := ⟨⟨text⟩⟩, blockOffsets := ⟨offsets⟩, exportCalls := ⟨calls⟩ }
    | .error e => .error e
  else .error .invalid

/-! ## `encodeK = encode` -/

/-- The state map from the list loop's to `encode`'s. -/
def stateOf (s : StateK) : ByteArray × Array (Nat × String) := (⟨⟨s.1⟩⟩, ⟨s.2⟩)

private theorem stateOf_toList (b : ByteArray) (a : Array (Nat × String)) :
    stateOf (b.data.toList, a.toList) = (b, a) := by
  obtain ⟨⟨l⟩⟩ := b
  obtain ⟨m⟩ := a
  rfl

theorem encodeK_eq (p : Program) : encodeK p = encode p := by
  unfold encodeK encode
  by_cases hv : p.valid = true
  · simp only [hv, ↓reduceIte]
    have hc : List.map encodeBlockK p.blocks.toList = (Array.map encodeBlock p.blocks).toList.map Chunk.toK := by
      simp [Array.toList_map, List.map_map, Function.comp_def, encodeBlock_toK]
    have ho : layoutK ((Array.map encodeBlock p.blocks).toList.map Chunk.toK) 0 =
        (Array.foldl (fun acc c => (acc.fst.push acc.snd, acc.snd + c.bytes.size)) (#[], 0)
          (Array.map encodeBlock p.blocks)).fst.toList := by
      rw [← Array.foldl_toList, layout_foldl]
      rfl
    have ht : ((Array.map encodeBlock p.blocks).toList.map Chunk.toK).flatMap (·.bytes) =
        (Array.foldl (fun out c => out ++ c.bytes) ByteArray.empty (Array.map encodeBlock p.blocks)).data.toList := by
      rw [← Array.foldl_toList, concat_foldl]
      rfl
    rw [hc, ho, ht]
    generalize Array.map encodeBlock p.blocks = chunks
    generalize (Array.foldl (fun acc c => (acc.fst.push acc.snd, acc.snd + c.bytes.size)) (#[], 0) chunks).fst = offsets
    generalize Array.foldl (fun out c => out ++ c.bytes) ByteArray.empty chunks = text
    obtain ⟨ol⟩ := offsets
    rw [List.zip_map_left, List.forIn_map, ← Array.forIn_toList, Array.toList_zip,
      show (text, (#[] : Array (Nat × String))) = stateOf (text.data.toList, []) from (stateOf_toList text #[]).symm]
    rw [forIn_map stateOf _ (fun a => chunkStepK ol (Prod.map Chunk.toK id a)) ?step]
    · cases forIn (chunks.toList.zip ol) (text.data.toList, []) (fun a => chunkStepK ol (Prod.map Chunk.toK id a)) with
      | error e => rfl
      | ok s =>
        obtain ⟨tl, cl⟩ := s
        rfl
    · intro ⟨c, base⟩ s
      simp only [Prod.map, id, chunkStepK, Chunk.toK]
      rw [← Array.forIn_toList, show ((stateOf s).fst, (stateOf s).snd) = stateOf s from rfl]
      rw [forIn_map stateOf _ (fixupStepK ol base) ?fix]
      · cases forIn c.fixups.toList s (fixupStepK ol base) with
        | error e => rfl
        | ok s' => rfl
      · intro f s'
        obtain ⟨tl, cl⟩ := s'
        obtain ⟨off, target⟩ := f
        cases target with
        | «export» sym =>
          simp only [fixupStepK, stateOf, Except.map, stepMap, pure, Except.pure, Array.push,
            List.concat_eq_append]
        | block b =>
          simp only [fixupStepK, stateOf, ← Array.getElem?_toList]
          cases ol[b.toNat]? with
          | none => rfl
          | some tgt =>
            by_cases hf : Encode.fitsSigned32 (Int.ofNat tgt - Int.ofNat (base + off + 4)) = true
            · simp only [hf, ↓reduceIte]
              have hp := Encode.patchK_eq (⟨⟨tl⟩⟩ : ByteArray) (base + off) (Int.ofNat tgt - Int.ofNat (base + off + 4))
              rw [show Encode.patchK tl (base + off) (Int.ofNat tgt - Int.ofNat (base + off + 4)) =
                (Encode.patchSigned32 ⟨⟨tl⟩⟩ (base + off) (Int.ofNat tgt - Int.ofNat (base + off + 4))).map
                  (·.data.toList) from hp.symm]
              cases Encode.patchSigned32 ⟨⟨tl⟩⟩ (base + off) (Int.ofNat tgt - Int.ofNat (base + off + 4)) with
              | error e => rfl
              | ok bytes =>
                simp only [Except.map, stepMap]
                rfl
            · simp only [hf]
              rfl
  · simp only [hv]
    rfl

end IxCC.X86.Exe.Shell
