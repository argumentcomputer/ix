import IxCC.Backend

/-!
# Compiler-Inserted Cooperative Fuel/Yield Safepoints for IxOS (`IxCC.X86.FuelSafepoint`)

Instruments a checked, laid-out `IxCC.X86.Program` so every loop back-edge (`target ≤ blockIdx`),
every tail call (`Terminator.tailCall`), and every internal function call (`Instr.call`) outside
export wrappers and `cx_init` executes a zero-GPR-clobber cooperative fuel check before its body:

```text
  ; Fast path at block entry (11 bytes; EFLAGS is dead at every X86.Block boundary by construction,
  ; zero GPRs clobbered, zero XMMs clobbered, branch-predicted not-taken):
  sub qword ptr [r15 - 16], 1     ; 49 83 6F F0 01  (ctx - 16 = fuelRemaining in Rt.Layout.reservedOffs)
  jle .Lslow_yield_i              ; 0F 8E disp32

  ; Cold out-of-line slow stub at end of `.text` (12 bytes):
.Lslow_yield_i:
  push rax                        ; 50              (preserve live %rax across yield)
  call ixos_yield                 ; E8 00 00 00 00  + R_X86_64_PC32 reloc("ixos_yield", -4)
  pop rax                         ; 58              (restore %rax)
  jmp .Lbody_i                    ; E9 disp32       (resume block `i` body after the 11-byte header)
```

Every inserted instruction is direct control or unprivileged data (preserving D20: zero indirect
calls/jumps, zero `syscall`), emits exclusively `"ixos_yield"` `R_X86_64_PC32` relocations with
canonical addend `-4`, and emits a fail-closed validated ELF64 object via `X86.ELF.writeCheckedK`.
-/

set_option autoImplicit false

namespace IxCC.X86.FuelSafepoint

open IxCC.X86
open IxCC.X86.Encode

/-! ## Safepoint Instruction Templates -/

/-- Context-block fuel slot `[r15 - 16]` (first slot of `IxCC.Rt.reservedOffs = [-16, -8]`). -/
def fuelCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-16)).toUInt32 }

/-- `sub qword ptr [r15 - 16], 1` (5 bytes, zero GPRs clobbered). -/
def subFuelOp : Op := { mn := .sub, w := .w64, form := .MI8 }
def subFuelArgs : List Arg := [.mem fuelCell, .imm 1]
def subFuelBytes : ByteArray := encodeOp subFuelOp subFuelArgs

/-- `jle rel32` placeholder (6 bytes, 4-byte displacement at offset +2). -/
def jleFuelOp : Op := Op.jccRel32 .signedLe
def jleFuelBytes : ByteArray := encodeOp jleFuelOp [.imm 0]

/-- `push rax` (1 byte). -/
def pushRaxOp : Op := { mn := .push, w := .w64, form := .O }
def pushRaxBytes : ByteArray := encodeOp pushRaxOp [.reg .rax]

/-- `call rel32` placeholder (5 bytes, 4-byte displacement at offset +1). -/
def callYieldBytes : ByteArray := encodeOp Op.callRel32 [.imm 0]

/-- `pop rax` (1 byte). -/
def popRaxOp : Op := { mn := .pop, w := .w64, form := .O }
def popRaxBytes : ByteArray := encodeOp popRaxOp [.reg .rax]

/-- `jmp rel32` placeholder (5 bytes, 4-byte displacement at offset +1). -/
def jmpBodyBytes : ByteArray := encodeOp Op.jmpRel32 [.imm 0]

/-- 11-byte fast-path header prepended to each metered block (`sub [r15-16], 1; jle rel32`). -/
def fastHeaderBytes : ByteArray := subFuelBytes ++ jleFuelBytes

/-- Byte length of the fast-path safepoint header (`11`). -/
def fastHeaderLen : Nat := fastHeaderBytes.size

/-- 12-byte cold slow-path stub template (`push rax; call ixos_yield; pop rax; jmp rel32`). -/
def slowStubTemplate : ByteArray :=
  pushRaxBytes ++ callYieldBytes ++ popRaxBytes ++ jmpBodyBytes

/-- Byte length of each cold slow-path stub (`12`). -/
def slowStubLen : Nat := slowStubTemplate.size

/-- Canonical IxOS cooperative yield runtime symbol (`StubId.yield = 0`). -/
def yieldSymbol : String := "ixos_yield"

theorem subFuelBytes_eq : subFuelBytes.data.toList = [0x49, 0x83, 0x6F, 0xF0, 0x01] := by
  decide

theorem jleFuelBytes_eq : jleFuelBytes.data.toList = [0x0F, 0x8E, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem fastHeaderLen_eq : fastHeaderLen = 11 := by
  decide

theorem slowStubTemplate_eq :
    slowStubTemplate.data.toList =
      [0x50, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x58, 0xE9, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem slowStubLen_eq : slowStubLen = 12 := by
  decide

/-! ## Safepoint Block Identification -/

/-- Find the wrapper block of `cx_init`, if exported by the object. -/
def initWrapperBlock? (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) : Option Nat :=
  if exportName == "cx_init" then some prog.entry.toNat
  else (exports.find? (fun e => e.1 == "cx_init")).map (fun e => e.2.toNat)

/-- Blocks excluded from safepoint insertion:
1. All SysV export wrappers (`prog.entry` and every `exports` entry), because they execute
   before `lea r15, [rdi + 64]` initializes `ctx`.
2. Direct `Instr.call` callees of `cx_init`, because `cx_init` zeroes `[r15 - 16]` before
   the runtime initializes the SIP's fuel quantum. -/
def excludedBlocks (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) : List Nat :=
  let wrappers := prog.entry.toNat :: exports.map (fun e => e.2.toNat)
  let initBodies :=
    match initWrapperBlock? prog exportName exports with
    | none => []
    | some w =>
      match prog.blocks[w]? with
      | none => []
      | some blk =>
        blk.instructions.toList.filterMap fun
          | .call t => some t.toNat
          | _ => none
  wrappers ++ initBodies

/-- Safepoint targets induced by block `i`:
- Every internal `Instr.call t` destination;
- Every `Terminator.tailCall t` destination (covering mutual tail recursion in any block order);
- Every backward (`t ≤ i`) `Terminator.jump` or `Terminator.branch` edge (covering every
  intraprocedural cycle / loop header). -/
def blockSafepointTargets (i : Nat) (blk : Block) : List Nat :=
  let callTargets := blk.instructions.toList.filterMap fun
    | .call t => some t.toNat
    | _ => none
  let termTargets :=
    match blk.terminator with
    | .jump t => if t.toNat ≤ i then [t.toNat] else []
    | .branch _ _ _ t f _ =>
      (if t.toNat ≤ i then [t.toNat] else []) ++
      (if f.toNat ≤ i then [f.toNat] else [])
    | .tailCall t => [t.toNat]
    | .ret => []
  callTargets ++ termTargets

/-- Set `arr[b] := v` when `b < arr.size`, leaving `arr` unchanged otherwise. -/
def setBoolInBounds (v : Bool) (arr : Array Bool) (b : Nat) : Array Bool :=
  if h : b < arr.size then arr.set b v h else arr

/-- Linear-time safepoint mask: `mask[b] = true` iff block `b` is targeted by an internal `call`,
`tailCall`, or backward `jump`/`branch` edge and is not in `excludedBlocks`. -/
def meteredMask (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) : Array Bool :=
  let n := prog.blocks.size
  let excl := excludedBlocks prog exportName exports
  let init : Array Bool := Array.replicate n false
  let marked := (List.range n).foldl (init := init) fun acc i =>
    match prog.blocks[i]? with
    | none => acc
    | some blk => (blockSafepointTargets i blk).foldl (setBoolInBounds true) acc
  excl.foldl (setBoolInBounds false) marked

/-! ## Encoding & Validated ELF64 Emission -/

/-- Build the per-block chunks, prepending the 11-byte fuel check to every metered block.
Original internal fixups inside a metered block shift by `+11` automatically via `Chunk.append`. -/
def buildBlockChunks (prog : Program) (mask : Array Bool) : Array Chunk :=
  (List.range prog.blocks.size).toArray.map fun i =>
    let orig := encodeBlock prog.blocks[i]!
    if mask[i]?.getD false then
      (Chunk.raw fastHeaderBytes).append orig
    else
      orig

/-- Encode `prog` with fuel/yield safepoints on every block marked in `mask`, appending one
12-byte out-of-line cold stub (`push rax; call ixos_yield; pop rax; jmp body`) per metered block
and patching all `rel32` jumps, branches, and calls. Returns `(encodedOutput, safepointCount)`. -/
def encodeWithMask (prog : Program) (mask : Array Bool) :
    Except Encode.Error (Encode.Output × Nat) := do
  let chunks := buildBlockChunks prog mask
  let offsets := layout chunks
  let mut text := concatenate chunks
  let mut relocations : Array Relocation := #[]

  -- 1. Resolve all original block and runtime-intrinsic fixups.
  for fixup in locatedFixups chunks offsets do
    match fixup.target with
    | .intrinsic intrinsic =>
      relocations := relocations.push
        { offset := fixup.offset, symbol := intrinsicSymbol intrinsic, addend := -4 }
    | .block target =>
      let some targetOffset := offsets[target.toNat]?
        | throw (.missingBlock target)
      let afterPatch := fixup.offset + 4
      let displacement := Int.ofNat targetOffset - Int.ofNat afterPatch
      if fitsSigned32 displacement then
        text ← patchSigned32 text fixup.offset displacement
      else
        throw (.displacementOutOfRange afterPatch targetOffset)

  -- 2. Append one 12-byte cold slow-path stub per metered block and patch its `jle` + `jmp`.
  let mut safepoints : Nat := 0
  for i in List.range prog.blocks.size do
    if mask[i]?.getD false then
      let blockOff := offsets[i]!
      let bodyOff := blockOff + fastHeaderLen
      let stubOff := text.size
      -- Patch `jle rel32` at `blockOff + 7` (instruction ends at `bodyOff = blockOff + 11`).
      let jleDelta := Int.ofNat stubOff - Int.ofNat bodyOff
      if !fitsSigned32 jleDelta then
        throw (.displacementOutOfRange bodyOff stubOff)
      text ← patchSigned32 text (blockOff + 7) jleDelta
      -- Append 12-byte cold stub and patch `jmp bodyOff` at `stubOff + 8` (ends at `stubOff + 12`).
      text := text ++ slowStubTemplate
      let jmpDelta := Int.ofNat bodyOff - Int.ofNat (stubOff + slowStubLen)
      if !fitsSigned32 jmpDelta then
        throw (.displacementOutOfRange (stubOff + slowStubLen) bodyOff)
      text ← patchSigned32 text (stubOff + 8) jmpDelta
      -- Record canonical R_X86_64_PC32 relocation targeting `ixos_yield` at `stubOff + 2`
      -- (immediately following `0xE8` at `stubOff + 1`).
      relocations := relocations.push
        { offset := stubOff + 2, symbol := yieldSymbol, addend := -4 }
      safepoints := safepoints + 1

  return ({ text, blockOffsets := offsets, relocations }, safepoints)

/-- Instrument a compiled `Backend.Artifact` with IxOS cooperative fuel/yield safepoints
and emit a fail-closed validated ELF64 relocatable object via `ELF.writeCheckedK`. -/
def instrumentObject (art : Backend.Artifact) (provenance : ELF.Provenance) :
    Except String (ByteArray × Nat) := do
  let mask := meteredMask art.program art.exportName art.exports
  let (encoded, safepoints) ← (encodeWithMask art.program mask).mapError
    (fun e => s!"ixos-fuel encode error: {repr e}")
  let elf ← (ELF.writeCheckedK
    { encoded
      entryBlock := art.program.entry
      exportName := art.exportName
      exports := art.exports.filter (·.1 != art.exportName)
      provenance }).mapError (fun e => s!"ixos-fuel ELF error: {repr e}")
  pure (elf.bytes, safepoints)

/-! ## Machine-Checked Coverage & Exclusion Proofs -/

private theorem setBoolInBounds_size (v : Bool) (arr : Array Bool) (b : Nat) :
    (setBoolInBounds v arr b).size = arr.size := by
  unfold setBoolInBounds
  split <;> simp

private theorem setBoolInBounds_self (v : Bool) (arr : Array Bool) (b : Nat) (h : b < arr.size) :
    (setBoolInBounds v arr b)[b]? = some v := by
  unfold setBoolInBounds
  simp [h]

private theorem setBoolInBounds_ne (v : Bool) (arr : Array Bool) (b k : Nat) (hne : k ≠ b) :
    (setBoolInBounds v arr b)[k]? = arr[k]? := by
  unfold setBoolInBounds
  split
  · rename_i h
    by_cases hk : k < arr.size
    · rw [Array.getElem?_eq_getElem (by simpa using hk),
          Array.getElem?_eq_getElem hk, Array.getElem_set_ne h hk (Ne.symm hne)]
    · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk),
          Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  · rfl

private theorem foldl_setBool_size (v : Bool) (xs : List Nat) (arr : Array Bool) :
    (xs.foldl (setBoolInBounds v) arr).size = arr.size := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, ih, setBoolInBounds_size]

private theorem foldl_setBool_preserves (v : Bool) (xs : List Nat) (arr : Array Bool) (k : Nat)
    (h : arr[k]? = some v) : (xs.foldl (setBoolInBounds v) arr)[k]? = some v := by
  induction xs generalizing arr with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hkx : k = x
    · subst hkx
      have hk : k < arr.size := by
        cases hlt : decide (k < arr.size)
        · exfalso
          have hge : arr.size ≤ k := Nat.le_of_not_lt (of_decide_eq_false hlt)
          rw [Array.getElem?_eq_none hge] at h
          cases h
        · exact of_decide_eq_true hlt
      exact setBoolInBounds_self v arr k hk
    · rw [setBoolInBounds_ne v arr x k hkx]; exact h

private theorem foldl_setBool_mem (v : Bool) (xs : List Nat) (arr : Array Bool) (k : Nat)
    (hmem : k ∈ xs) (hk : k < arr.size) : (xs.foldl (setBoolInBounds v) arr)[k]? = some v := by
  induction xs generalizing arr with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact foldl_setBool_preserves v xs _ k (setBoolInBounds_self v arr k hk)
    · exact ih (setBoolInBounds v arr x) htail (by rwa [setBoolInBounds_size])

private theorem foldl_setBool_not_mem (v : Bool) (xs : List Nat) (arr : Array Bool) (k : Nat)
    (hnot : k ∉ xs) : (xs.foldl (setBoolInBounds v) arr)[k]? = arr[k]? := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hne : k ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : k ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [ih (setBoolInBounds v arr x) hnot', setBoolInBounds_ne v arr x k hne]

private def markStep (prog : Program) (acc : Array Bool) (i : Nat) : Array Bool :=
  match prog.blocks[i]? with
  | none => acc
  | some blk => (blockSafepointTargets i blk).foldl (setBoolInBounds true) acc

private theorem markStep_size (prog : Program) (acc : Array Bool) (i : Nat) :
    (markStep prog acc i).size = acc.size := by
  unfold markStep
  split
  · rfl
  · exact foldl_setBool_size true _ acc

private theorem markStep_preserves_true (prog : Program) (acc : Array Bool) (i k : Nat)
    (h : acc[k]? = some true) : (markStep prog acc i)[k]? = some true := by
  unfold markStep
  split
  · exact h
  · exact foldl_setBool_preserves true _ acc k h

private theorem foldl_markStep_size (prog : Program) (idxs : List Nat) (acc : Array Bool) :
    (idxs.foldl (markStep prog) acc).size = acc.size := by
  induction idxs generalizing acc with
  | nil => rfl
  | cons i is ih => simp [List.foldl_cons, ih, markStep_size]

private theorem foldl_markStep_preserves_true (prog : Program) (idxs : List Nat)
    (acc : Array Bool) (k : Nat) (h : acc[k]? = some true) :
    (idxs.foldl (markStep prog) acc)[k]? = some true := by
  induction idxs generalizing acc with
  | nil => exact h
  | cons i is ih =>
    simp only [List.foldl_cons]
    exact ih (markStep prog acc i) (markStep_preserves_true prog acc i k h)

private theorem foldl_markStep_sets (prog : Program) (idxs : List Nat) (acc : Array Bool)
    (i k : Nat) (blk : Block) (hi : i ∈ idxs) (hblk : prog.blocks[i]? = some blk)
    (ht : k ∈ blockSafepointTargets i blk) (hk : k < acc.size) :
    (idxs.foldl (markStep prog) acc)[k]? = some true := by
  induction idxs generalizing acc with
  | nil => cases hi
  | cons j js ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | htail
    · apply foldl_markStep_preserves_true
      unfold markStep
      rw [hblk]
      exact foldl_setBool_mem true _ acc k ht hk
    · exact ih (markStep prog acc j) htail (by rwa [markStep_size])

/-- Exact size preservation of `meteredMask`. -/
theorem meteredMask_size (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) :
    (meteredMask prog exportName exports).size = prog.blocks.size := by
  unfold meteredMask
  dsimp only
  change ((excludedBlocks prog exportName exports).foldl (setBoolInBounds false)
    ((List.range prog.blocks.size).foldl (markStep prog)
      (Array.replicate prog.blocks.size false))).size = prog.blocks.size
  rw [foldl_setBool_size, foldl_markStep_size, Array.size_replicate]

/-- Every excluded block (export wrappers and `cx_init`'s body) is never instrumented before
`r15 = ctx` is initialized. -/
theorem meteredMask_excludes (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {b : Nat}
    (hb : b < prog.blocks.size) (hexcl : b ∈ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[b]? = some false := by
  unfold meteredMask
  dsimp only
  change ((excludedBlocks prog exportName exports).foldl (setBoolInBounds false)
    ((List.range prog.blocks.size).foldl (markStep prog)
      (Array.replicate prog.blocks.size false)))[b]? = some false
  apply foldl_setBool_mem
  · exact hexcl
  · rw [foldl_markStep_size, Array.size_replicate]; exact hb

/-- General coverage lemma: every non-excluded target in `blockSafepointTargets i blk` receives
a fuel/yield safepoint in `meteredMask`. -/
theorem meteredMask_covers_target (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i b : Nat} {blk : Block}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hb : b < prog.blocks.size) (ht : b ∈ blockSafepointTargets i blk)
    (hnotExcl : b ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[b]? = some true := by
  unfold meteredMask
  dsimp only
  change ((excludedBlocks prog exportName exports).foldl (setBoolInBounds false)
    ((List.range prog.blocks.size).foldl (markStep prog)
      (Array.replicate prog.blocks.size false)))[b]? = some true
  rw [foldl_setBool_not_mem false _ _ b hnotExcl]
  exact foldl_markStep_sets prog (List.range prog.blocks.size)
    (Array.replicate prog.blocks.size false) i b blk
    (List.mem_range.mpr hi) hblk ht (by simp [hb])

/-- Every internal `Instr.call` outside `excludedBlocks` lands on a fuel/yield safepoint. -/
theorem meteredMask_covers_call (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block} {t : BlockId}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hcall : Instr.call t ∈ blk.instructions.toList)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  unfold blockSafepointTargets
  apply List.mem_append_left
  exact List.mem_filterMap.mpr ⟨Instr.call t, hcall, rfl⟩

/-- Every `Terminator.tailCall` outside `excludedBlocks` lands on a fuel/yield safepoint. -/
theorem meteredMask_covers_tailCall (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block} {t : BlockId}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .tailCall t)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  unfold blockSafepointTargets
  rw [hterm]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- Every backward `Terminator.jump` (`t ≤ i`) outside `excludedBlocks` lands on a fuel/yield safepoint. -/
theorem meteredMask_covers_backedge_jump (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block} {t : BlockId}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .jump t) (hback : t.toNat ≤ i)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  simp [blockSafepointTargets, hterm, hback]

/-- Every backward `Terminator.branch` true-edge (`t ≤ i`) outside `excludedBlocks` lands on a
fuel/yield safepoint. -/
theorem meteredMask_covers_backedge_branch_true (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block}
    {p : Op} {args : List Arg} {cond : Condition} {t f : BlockId} {r : Reach}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .branch p args cond t f r) (hback : t.toNat ≤ i)
    (ht : t.toNat < prog.blocks.size)
    (hnotExcl : t.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[t.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk ht _ hnotExcl
  simp [blockSafepointTargets, hterm, hback]

/-- Every backward `Terminator.branch` false-edge (`f ≤ i`) outside `excludedBlocks` lands on a
fuel/yield safepoint. -/
theorem meteredMask_covers_backedge_branch_false (prog : Program) (exportName : String)
    (exports : List (String × BlockId)) {i : Nat} {blk : Block}
    {p : Op} {args : List Arg} {cond : Condition} {t f : BlockId} {r : Reach}
    (hi : i < prog.blocks.size) (hblk : prog.blocks[i]? = some blk)
    (hterm : blk.terminator = .branch p args cond t f r) (hback : f.toNat ≤ i)
    (hf : f.toNat < prog.blocks.size)
    (hnotExcl : f.toNat ∉ excludedBlocks prog exportName exports) :
    (meteredMask prog exportName exports)[f.toNat]? = some true := by
  apply meteredMask_covers_target prog exportName exports hi hblk hf _ hnotExcl
  simp [blockSafepointTargets, hterm, hback]

end IxCC.X86.FuelSafepoint
