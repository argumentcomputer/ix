import IxCC.Backend

/-!
# Compiler-Inserted Weighted Cooperative Fuel/Yield Safepoints (`IxCC.X86.FuelSafepoint`)

Instruments a checked, laid-out `IxCC.X86.Program` so every loop back-edge (`target ≤ blockIdx`),
every tail call (`Terminator.tailCall`), and every internal function call (`Instr.call`) outside
export wrappers and `cx_init` executes a zero-GPR-clobber, **op-weighted DAG-cost** cooperative
fuel check before its body:

```text
  ; Fast path at block entry (2 instructions, ZERO GPRs / XMMs clobbered; EFLAGS is dead at
  ; every X86.Block boundary by construction; 11 bytes when cost ≤ 127, 14 bytes when cost > 127):
  subq $cost, -16(%r15)           ; 49 83 6F F0 <imm8>  (5B for 1..127)
                                  ; 49 81 6F F0 <imm32> (8B for 128..2^31-1)
  jbe  .Lslow_yield_i             ; 0F 86 disp32        (6B: CF=1 || ZF=1 <=> unsigned fuel ≤ cost!)

  ; Cold out-of-line slow stub at end of `.text` (12 bytes):
.Lslow_yield_i:
  push rax                        ; 50                  (preserve live %rax across yield)
  call ixos_yield                 ; E8 00 00 00 00      + R_X86_64_PC32 reloc("ixos_yield", -4)
  pop rax                         ; 58                  (restore %rax)
  jmp .Lbody_i                    ; E9 disp32           (resume block `i` body after fast header)
```

**Weighted DAG cost (`regionCosts`):**
Because `meteredMask` cuts every cycle (`t ≤ i`, `call`, `tailCall`), unmetered forward edges
between safepoints form a DAG ordered by increasing block index. One `O(V + E)` reverse sweep
computes each block's worst-case static op-weighted path cost `cost ∈ [1, 2^31 - 1]` up to the
next safepoint or return (`div/idiv = 12`, crypto = `4`, `mul/imul = 3`, SIMD = `2`, memory `+1`,
scalar ALU = `1`). Unsigned `jbe` avoids all wraparound edge cases, while the runtime tender
carries any signed negative overshoot (`rem = fuel - cost ≤ 0`) forward as deficit round-robin
debt across subsequent quanta.
-/

set_option autoImplicit false

namespace IxCC.X86.FuelSafepoint

open IxCC.X86
open IxCC.X86.Encode

/-! ## Static Op-Weighted Cost Model -/

/-- Maximum single-safepoint cost fitting signed `imm32` (`2^31 - 1`). -/
def maxFuelCost : Nat := 0x7FFFFFFF

/-- Deterministic static weight for one x86-64 instruction row (always `≥ 1`). -/
def opWeight (o : Op) (args : List Arg) : Nat :=
  let memBonus := if args.any Arg.isMem then 1 else 0
  match o.mn with
  | .div | .idiv => 12 + memBonus
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc | .aeskeygenassist | .pclmulqdq =>
      4 + memBonus
  | .imul | .mul | .mulx => 3 + memBonus
  | .movdqu | .movdqa | .pxor | .por | .pand | .paddb | .paddd | .paddq | .psubb | .psubd
  | .pslld | .psrld | .punpckldq | .punpckhdq | .pshufd | .pcmpeqb | .pcmpeqd | .pmovmskb
  | .movd | .movq | .pshufb | .popcnt => 2 + memBonus
  | _ => 1 + memBonus

/-- Static weight of one typed x86-64 instruction. -/
def instrWeight : Instr → Nat
  | .op o args => opWeight o args
  | .fused p pa q qa => opWeight p pa + opWeight q qa
  | .chain first rest =>
      opWeight first.1 first.2 + rest.foldl (fun acc r => acc + opWeight r.1 r.2) 0
  | .call _ | .callRuntime _ | .unwind _ => 2

/-- Static weight of one block terminator (always `≥ 1`). -/
def termWeight : Terminator → Nat
  | .branch p args _ _ _ _ => opWeight p args + 1
  | .jump _ | .tailCall _ | .ret => 1

/-- Static weight of one basic block (always `≥ 1`). -/
def blockWeight (blk : Block) : Nat :=
  blk.instructions.foldl (fun acc i => acc + instrWeight i) 0 + termWeight blk.terminator

theorem termWeight_pos (t : Terminator) : 1 ≤ termWeight t := by
  cases t <;> simp [termWeight]

theorem blockWeight_pos (blk : Block) : 1 ≤ blockWeight blk := by
  unfold blockWeight
  have ht := termWeight_pos blk.terminator
  omega

/-- Clamp a positive static weight to `[1, maxFuelCost]`. -/
def clampCost (w : Nat) : Nat :=
  if w == 0 then 1 else min maxFuelCost w

theorem clampCost_bounds (w : Nat) : 1 ≤ clampCost w ∧ clampCost w ≤ maxFuelCost := by
  unfold clampCost maxFuelCost
  by_cases h : w = 0
  · simp [h]
  · have hpos : 1 ≤ w := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
    simp only [beq_iff_eq, h, ↓reduceIte]
    omega

theorem clampCost_ge_min {a b : Nat} (ha : 1 ≤ a) (hle : a ≤ b) :
    min maxFuelCost a ≤ clampCost b := by
  unfold clampCost
  have hb0 : b ≠ 0 := by omega
  simp only [beq_iff_eq, hb0, ↓reduceIte]
  omega

/-! ## Safepoint Instruction Templates -/

/-- Context-block fuel slot `[r15 - 16]` (first slot of `IxCC.Rt.reservedOffs = [-16, -8]`). -/
def fuelCell : MemAddr :=
  { base := some .r15, displacement := (Int32.ofInt (-16)).toUInt32 }

/-- Encode `sub qword ptr [r15 - 16], cost` using compact 5-byte `MI8` for `cost ≤ 127`
and 8-byte `MI` (`imm32`) for `128 ≤ cost ≤ 2^31 - 1`. -/
def subFuelBytesFor (cost : Nat) : ByteArray :=
  let c := clampCost cost
  if c ≤ 127 then
    encodeOp { mn := .sub, w := .w64, form := .MI8 } [.mem fuelCell, .imm (UInt64.ofNat c)]
  else
    encodeOp { mn := .sub, w := .w64, form := .MI } [.mem fuelCell, .imm (UInt64.ofNat c)]

/-- `jbe rel32` placeholder (6 bytes, 4-byte displacement at offset +2):
branches on `CF = 1 || ZF = 1`, i.e., unsigned pre-subtraction `fuel ≤ cost`! -/
def jbeFuelOp : Op := Op.jccRel32 .unsignedLe
def jbeFuelBytes : ByteArray := encodeOp jbeFuelOp [.imm 0]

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

/-- Fast-path header prepended to a metered block with static weight `cost`:
`subq $cost, -16(%r15); jbe rel32` (11 bytes for `cost ≤ 127`, 14 bytes for `cost > 127`). -/
def fastHeaderBytesFor (cost : Nat) : ByteArray :=
  subFuelBytesFor cost ++ jbeFuelBytes

/-- 12-byte cold slow-path stub template (`push rax; call ixos_yield; pop rax; jmp rel32`). -/
def slowStubTemplate : ByteArray :=
  pushRaxBytes ++ callYieldBytes ++ popRaxBytes ++ jmpBodyBytes

/-- Byte length of each cold slow-path stub (`12`). -/
def slowStubLen : Nat := slowStubTemplate.size

/-- Canonical IxOS cooperative yield runtime symbol (`StubId.yield = 0`). -/
def yieldSymbol : String := "ixos_yield"

theorem subFuelBytesFor_1_eq :
    (subFuelBytesFor 1).data.toList = [0x49, 0x83, 0x6F, 0xF0, 0x01] := by
  decide

theorem subFuelBytesFor_127_eq :
    (subFuelBytesFor 127).data.toList = [0x49, 0x83, 0x6F, 0xF0, 0x7F] := by
  decide

theorem subFuelBytesFor_128_eq :
    (subFuelBytesFor 128).data.toList = [0x49, 0x81, 0x6F, 0xF0, 0x80, 0x00, 0x00, 0x00] := by
  decide

theorem jbeFuelBytes_eq :
    jbeFuelBytes.data.toList = [0x0F, 0x86, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem slowStubTemplate_eq :
    slowStubTemplate.data.toList =
      [0x50, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x58, 0xE9, 0x00, 0x00, 0x00, 0x00] := by
  decide

theorem slowStubLen_eq : slowStubLen = 12 := by
  decide

/-! ## Safepoint Block Identification & Acyclic DAG Region Costing -/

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

/-- Follow one forward unmetered successor `t > i` with `mask[t] = false`, returning its
already-computed DP region cost (or `0` if `t` is a back-edge, out of bounds, or starts a new
metered safepoint). -/
def forwardUnmeteredCost (mask : Array Bool) (dp : Array Nat) (i : Nat) (t : BlockId) : Nat :=
  let tid := t.toNat
  if i < tid && tid < dp.size && !(mask[tid]?.getD false) then
    dp[tid]?.getD 0
  else
    0

/-- Compute the worst-case forward unmetered successor cost of `term` from block `i`. -/
def tailCostOf (mask : Array Bool) (dp : Array Nat) (i : Nat) : Terminator → Nat
  | .jump t => forwardUnmeteredCost mask dp i t
  | .branch _ _ _ t f _ =>
      max (forwardUnmeteredCost mask dp i t) (forwardUnmeteredCost mask dp i f)
  | .tailCall _ | .ret => 0

/-- Reverse-sweep DP step computing worst-case acyclic op-weighted cost from block `i` to the
next safepoint, `tailCall`, or `ret`. -/
def regionCostStep (prog : Program) (mask : Array Bool) (dp : Array Nat) (i : Nat) : Array Nat :=
  match prog.blocks[i]? with
  | none => dp
  | some blk =>
    let w := clampCost (blockWeight blk + tailCostOf mask dp i blk.terminator)
    if h : i < dp.size then dp.set i w h else dp

/-- Linear-time `O(V + E)` reverse DAG sweep computing the worst-case static op-weighted cost
for every block `i ∈ [0, prog.blocks.size)`. Every entry is guaranteed in `[1, maxFuelCost]`
and `≥ min maxFuelCost (blockWeight prog.blocks[i])`. -/
def regionCosts (prog : Program) (mask : Array Bool) : Array Nat :=
  let n := prog.blocks.size
  (List.range n).reverse.foldl (regionCostStep prog mask) (Array.replicate n 1)

/-! ## Encoding & Validated ELF64 Emission -/

/-- Diagnostic summary of compiler-inserted weighted safepoints. -/
structure FuelStats where
  safepoints : Nat
  minCost    : Nat
  maxCost    : Nat
  totalCost  : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Build per-block chunks, prepending each metered block's weighted `subq $cost, -16(%r15); jbe`
header. Original internal fixups shift automatically by `hdr.size` via `Chunk.append`. -/
def buildBlockChunks (prog : Program) (mask : Array Bool) (costs : Array Nat) : Array Chunk :=
  (List.range prog.blocks.size).toArray.map fun i =>
    let orig := encodeBlock prog.blocks[i]!
    if mask[i]?.getD false then
      (Chunk.raw (fastHeaderBytesFor (costs[i]?.getD 1))).append orig
    else
      orig

/-- Encode `prog` with op-weighted DAG fuel/yield safepoints on every block in `mask`,
appending one 12-byte out-of-line cold stub (`push rax; call ixos_yield; pop rax; jmp body`)
per metered block and patching all `rel32` jumps, branches, and calls. -/
def encodeWithMask (prog : Program) (mask : Array Bool) (costs : Array Nat) :
    Except Encode.Error (Encode.Output × FuelStats) := do
  let chunks := buildBlockChunks prog mask costs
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

  -- 2. Append one 12-byte cold slow-path stub per metered block and patch its `jbe` + `jmp`.
  let mut safepoints : Nat := 0
  let mut minCost : Nat := 0
  let mut maxCost : Nat := 0
  let mut totalCost : Nat := 0
  for i in List.range prog.blocks.size do
    if mask[i]?.getD false then
      let cost := clampCost (costs[i]?.getD 1)
      let hdrLen := (fastHeaderBytesFor cost).size
      let blockOff := offsets[i]!
      let bodyOff := blockOff + hdrLen
      let stubOff := text.size
      -- Patch `jbe rel32` at `bodyOff - 4` (instruction ends at `bodyOff`).
      let jbeDelta := Int.ofNat stubOff - Int.ofNat bodyOff
      if !fitsSigned32 jbeDelta then
        throw (.displacementOutOfRange bodyOff stubOff)
      text ← patchSigned32 text (bodyOff - 4) jbeDelta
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
      if safepoints == 0 then
        minCost := cost
        maxCost := cost
      else
        minCost := min minCost cost
        maxCost := max maxCost cost
      totalCost := totalCost + cost
      safepoints := safepoints + 1

  return ({ text, blockOffsets := offsets, relocations },
          { safepoints, minCost, maxCost, totalCost })

/-- Instrument a compiled `Backend.Artifact` with IxOS op-weighted cooperative fuel/yield
safepoints and emit a fail-closed validated ELF64 relocatable object via `ELF.writeCheckedK`. -/
def instrumentObject (art : Backend.Artifact) (provenance : ELF.Provenance) :
    Except String (ByteArray × FuelStats) := do
  let mask := meteredMask art.program art.exportName art.exports
  let costs := regionCosts art.program mask
  let (encoded, stats) ← (encodeWithMask art.program mask costs).mapError
    (fun e => s!"ixos-fuel encode error: {repr e}")
  let elf ← (ELF.writeCheckedK
    { encoded
      entryBlock := art.program.entry
      exportName := art.exportName
      exports := art.exports.filter (·.1 != art.exportName)
      provenance }).mapError (fun e => s!"ixos-fuel ELF error: {repr e}")
  pure (elf.bytes, stats)

/-! ## Machine-Checked Coverage, Exclusion & Cost-Bound Proofs -/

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

/-! ## Weighted DAG Region Cost Invariants -/

private theorem regionCostStep_size (prog : Program) (mask : Array Bool) (dp : Array Nat) (i : Nat) :
    (regionCostStep prog mask dp i).size = dp.size := by
  unfold regionCostStep
  split
  · rfl
  · split <;> simp

private theorem foldl_regionCostStep_size (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat) :
    (idxs.foldl (regionCostStep prog mask) dp).size = dp.size := by
  induction idxs generalizing dp with
  | nil => rfl
  | cons i is ih => simp [List.foldl_cons, ih, regionCostStep_size]

private theorem regionCostStep_bounds (prog : Program) (mask : Array Bool) (dp : Array Nat)
    (i : Nat) (hdp : ∀ (k c : Nat), dp[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost) :
    ∀ (k c : Nat), (regionCostStep prog mask dp i)[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost := by
  intro k c hk
  unfold regionCostStep at hk
  split at hk
  · exact hdp k c hk
  · split at hk
    · rename_i hlt
      by_cases hki : k = i
      · subst hki
        rw [Array.getElem?_eq_getElem (by simpa using hlt), Array.getElem_set_self] at hk
        cases hk
        exact clampCost_bounds _
      · by_cases hklt : k < dp.size
        · rw [Array.getElem?_eq_getElem (by simpa using hklt),
              Array.getElem_set_ne hlt hklt (Ne.symm hki)] at hk
          cases hk
          exact hdp k dp[k] (Array.getElem?_eq_getElem hklt)
        · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hklt)] at hk
          cases hk
    · exact hdp k c hk

private theorem foldl_regionCostStep_bounds (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat)
    (hdp : ∀ (k c : Nat), dp[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost) :
    ∀ (k c : Nat), (idxs.foldl (regionCostStep prog mask) dp)[k]? = some c → 1 ≤ c ∧ c ≤ maxFuelCost := by
  induction idxs generalizing dp with
  | nil => exact hdp
  | cons i is ih =>
    simp only [List.foldl_cons]
    exact ih (regionCostStep prog mask dp i) (regionCostStep_bounds prog mask dp i hdp)

private theorem regionCostStep_ne (prog : Program) (mask : Array Bool) (dp : Array Nat)
    (i k : Nat) (hne : k ≠ i) :
    (regionCostStep prog mask dp i)[k]? = dp[k]? := by
  unfold regionCostStep
  split
  · rfl
  · split
    · rename_i hlt
      by_cases hklt : k < dp.size
      · rw [Array.getElem?_eq_getElem (by simpa using hklt),
            Array.getElem?_eq_getElem hklt, Array.getElem_set_ne hlt hklt (Ne.symm hne)]
      · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hklt),
            Array.getElem?_eq_none (Nat.le_of_not_lt hklt)]
    · rfl

private theorem foldl_regionCostStep_not_mem (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat) (k : Nat) (hnot : k ∉ idxs) :
    (idxs.foldl (regionCostStep prog mask) dp)[k]? = dp[k]? := by
  induction idxs generalizing dp with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons]
    have hne : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : k ∉ is := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [ih (regionCostStep prog mask dp i) hnot', regionCostStep_ne prog mask dp i k hne]

private theorem foldl_regionCostStep_ge_blockWeight (prog : Program) (mask : Array Bool)
    (idxs : List Nat) (dp : Array Nat) (k : Nat) (blk : Block)
    (hnd : idxs.Nodup) (hmem : k ∈ idxs) (hblk : prog.blocks[k]? = some blk)
    (hk : k < dp.size) :
    ∃ c, (idxs.foldl (regionCostStep prog mask) dp)[k]? = some c ∧
      min maxFuelCost (blockWeight blk) ≤ c := by
  induction idxs generalizing dp with
  | nil => cases hmem
  | cons i is ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [foldl_regionCostStep_not_mem prog mask is _ k hnd.1]
      unfold regionCostStep
      rw [hblk]
      simp only [hk, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem (by simpa using hk), Array.getElem_set_self]
      exact ⟨_, rfl, clampCost_ge_min (blockWeight_pos blk) (Nat.le_add_right _ _)⟩
    · exact ih (regionCostStep prog mask dp i) hnd.2 htail (by rwa [regionCostStep_size])

/-- Exact size preservation of `regionCosts`. -/
theorem regionCosts_size (prog : Program) (mask : Array Bool) :
    (regionCosts prog mask).size = prog.blocks.size := by
  unfold regionCosts
  rw [foldl_regionCostStep_size, Array.size_replicate]

/-- Every computed weighted DAG cost lies strictly in `[1, maxFuelCost]` (fitting `imm32`
and guaranteeing positive fuel expenditure on every safepoint). -/
theorem regionCosts_bounds (prog : Program) (mask : Array Bool) {k c : Nat}
    (h : (regionCosts prog mask)[k]? = some c) :
    1 ≤ c ∧ c ≤ maxFuelCost := by
  unfold regionCosts at h
  apply foldl_regionCostStep_bounds prog mask (List.range prog.blocks.size).reverse
    (Array.replicate prog.blocks.size 1) _ k c h
  intro j v hj
  by_cases hjlt : j < prog.blocks.size
  · rw [Array.getElem?_eq_getElem (by simpa using hjlt), Array.getElem_replicate] at hj
    cases hj
    unfold maxFuelCost; omega
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hjlt)] at hj
    cases hj

private theorem nodup_reverse_aux {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨nodup_reverse_aux h.2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    subst hxy
    exact h.1 (List.mem_reverse.mp hx)

/-- The DAG cost of every block `k` is at least its own static op-weighted block cost (clamped
to `maxFuelCost`): no safepoint ever undercharges the block it guards. -/
theorem regionCosts_ge_blockWeight (prog : Program) (mask : Array Bool) {k : Nat} {blk : Block}
    (hk : k < prog.blocks.size) (hblk : prog.blocks[k]? = some blk) :
    ∃ c, (regionCosts prog mask)[k]? = some c ∧ min maxFuelCost (blockWeight blk) ≤ c := by
  unfold regionCosts
  apply foldl_regionCostStep_ge_blockWeight prog mask (List.range prog.blocks.size).reverse
    (Array.replicate prog.blocks.size 1) k blk
  · exact nodup_reverse_aux List.nodup_range
  · exact List.mem_reverse.mpr (List.mem_range.mpr hk)
  · exact hblk
  · simpa using hk

end IxCC.X86.FuelSafepoint
