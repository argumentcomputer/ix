import IxCCArgument.AccFfi.Claim
import IxCC.X86.DecodeWindow
import IxCC.X86.Fp.Decode

set_option autoImplicit false

/-!
# Pure Decidable Machine-Code Safety Validator (`IxCCArgument.AccFfi.StaticCheck`)

Implements `checkCodeSafe (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) : Bool`
directly over `IxCC.X86.Decode.decodeWindowAt` (`= Decode.decodeAt`) and `IxCC.X86.Fp.isDeniedControlAt`:

1. Verifies `0 < codeBytes.size`, `retOffset < codeBytes.size`, `codeBytes[retOffset]? == some 0xC3`,
   and that any trailing bytes after `retOffset + 1` are strictly `0x90` (`nop`) or `0xCC` (`int3`).
2. Linearly decodes every instruction in `[0, retOffset)`:
   - Exact length `1 ≤ len ≤ 15` (and no instruction straddles `retOffset`),
   - Rejects `call`, premature `ret`, `syscall` (`0F 05`), `int` (`CD`), `int3` (`CC`),
     x87/AMX/MXCSR control opcodes (`Fp.isDeniedControlAt`), and any unmodeled opcode,
   - Enforces ISA tier gating against `abi.isaFeatureMask` (`isaTierAllowed`),
   - Validates every intra-kernel `.jmp` / `.jcc` branch target lands on an exact
     instruction boundary in `[0, retOffset]` (including `retOffset`).
3. Runs a decidable exact `rsp` stack-depth CFG dataflow analysis from entry depth `0`:
   - Tracks `push` (`+8`), `pop` (`-8`), `sub rsp, imm` (`+imm`), `add rsp, imm` (`-imm`),
     `lea rsp, [rsp + disp]` (`-disp`), and rejects arbitrary writes to `rsp`,
   - Enforces `0 ≤ depth ≤ abi.maxStackBytes` at every reachable point,
   - Enforces identical exact depth on every CFG merge and loop back-edge,
   - Enforces `retOffset` is reachable with exact stack depth `0`.
-/

namespace IxCC.Argument.AccFfi

open IxCC.X86

/-! ## Decoded Instruction Record & Helpers -/

/-- One decoded x86-64 instruction inside `[0, retOffset)`. -/
structure CheckedInsn where
  offset : Nat
  len : Nat
  op : Op
  args : List Arg
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Interpret a 64-bit two's-complement `Word` as a signed `Int`. -/
def wordToSignedInt (w : Word) : Int :=
  if w.toNat < 2 ^ 63 then Int.ofNat w.toNat
  else Int.ofNat w.toNat - Int.ofNat (2 ^ 64)

/-- Interpret a 32-bit two's-complement `Imm32` as a signed `Int`. -/
def imm32ToSignedInt (v : Imm32) : Int :=
  if v.toNat < 2 ^ 31 then Int.ofNat v.toNat
  else Int.ofNat v.toNat - Int.ofNat (2 ^ 32)

/-- True iff slot-arg pair writes to `.rsp`. -/
def slotWritesRsp : List Slot → List Arg → Bool
  | [], _ => false
  | _, [] => false
  | sl :: sls, arg :: args =>
      (sl.role.writes && (arg == .reg .rsp)) || slotWritesRsp sls args

/-- True iff any implicit operand of `o` writes to `.rsp`. -/
def implicitWritesRsp (o : Op) : Bool :=
  (desc o).implicit.any fun imp => imp.role.writes && imp.reg == .rsp

/-- Exact signed change in stack depth (`depth = rsp₀ - rsp`, so `push` is `+8`, `pop` is `-8`).
Returns `none` if `o` mutates `rsp` in an unmodeled way (e.g., `mov rsp, reg`). -/
def rspDepthDelta (o : Op) (args : List Arg) : Option Int :=
  match o.mn, args with
  | .push, _ => some 8
  | .pop, _ => some (-8)
  | .sub, [.reg .rsp, .imm v] =>
      if o.w == .w64 && v.toNat < 2 ^ 31 then some (Int.ofNat v.toNat) else none
  | .add, [.reg .rsp, .imm v] =>
      if o.w == .w64 && v.toNat < 2 ^ 31 then some (-(Int.ofNat v.toNat)) else none
  | .lea, [.reg .rsp, .mem addr] =>
      if o.w == .w64 && addr.base == some .rsp && addr.index.isNone then
        some (-(imm32ToSignedInt addr.displacement))
      else none
  | _, _ =>
      if (desc o).stack != .none || slotWritesRsp (desc o).slots args || implicitWritesRsp o then
        none
      else
        some 0

/-- True iff `o` is a disallowed control instruction before `retOffset` (`call` or premature `ret`). -/
def isForbiddenBeforeRet (o : Op) : Bool :=
  match o.mn with
  | .call | .ret => true
  | _ => false

/-- Check that every byte in `[start, codeBytes.size)` is strictly `0x90` (`nop`) or `0xCC` (`int3`). -/
def checkTailPaddingAux (codeBytes : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
      match codeBytes[idx]? with
      | some 0x90 | some 0xCC => checkTailPaddingAux codeBytes rem (idx + 1)
      | _ => false

def checkTailPadding (codeBytes : ByteArray) (start : Nat) : Bool :=
  if codeBytes.size ≤ start then true
  else checkTailPaddingAux codeBytes (codeBytes.size - start) start

/-! ## Pass 1: Linear Instruction Sweep `[0, retOffset)` -/

/-- Sweep `[off, retOffset)` decoding every instruction with `Decode.decodeWindowAt`
(bounded by `fuel`), enforcing:
- `1 ≤ len ≤ 15` and `off + len ≤ retOffset`,
- no denied FP/x87/AMX control opcodes,
- no `call` or premature `ret`,
- `isaTierAllowed abi.isaFeatureMask o.isaTier`,
- exact landing at `off == retOffset`. -/
def scanInstructionsAux (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) :
    Nat → Nat → List CheckedInsn → Option (List CheckedInsn)
  | 0, off, acc =>
      if off == retOffset then some acc.reverse else none
  | fuel + 1, off, acc =>
      if off == retOffset then some acc.reverse
      else if off > retOffset then none
      else
        match Decode.decodeWindowAt codeBytes off with
        | none => none
        | some ⟨.op o args, len⟩ =>
            if !(0 < len && len ≤ 15 && off + len ≤ retOffset) then none
            else if (Fp.isDeniedControlAt (codeBytes.extract off (off + len)).data.toList).isSome then
              none
            else if isForbiddenBeforeRet o then none
            else if !isaTierAllowed abi.isaFeatureMask o.isaTier then none
            else
              scanInstructionsAux abi retOffset codeBytes fuel (off + len)
                ({ offset := off, len, op := o, args } :: acc)

def scanInstructions (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) :
    Option (List CheckedInsn) :=
  scanInstructionsAux abi retOffset codeBytes retOffset 0 []

/-! ## Pass 2: Branch-Target Boundary Resolution & Exact `rsp` Stack-Depth CFG Verification -/

/-- Lookup the node index (`0 .. insns.size` where `insns.size` is `retOffset`) of byte offset `tgt`. -/
def findNodeByOffset (insns : Array CheckedInsn) (retOffset : Nat) (tgt : Nat) : Option Nat :=
  if tgt == retOffset then some insns.size
  else
    let rec go : Nat → Nat → Option Nat
      | 0, _ => none
      | rem + 1, i =>
          match insns[i]? with
          | none => none
          | some ins => if ins.offset == tgt then some i else go rem (i + 1)
    go insns.size 0

/-- Compute the successor node indices of instruction `i` (`i < insns.size`), failing closed if
any `.jmp`/`.jcc` branch target is out of range or does not land on an exact instruction boundary
(or `retOffset`). -/
def succNodes (insns : Array CheckedInsn) (retOffset : Nat) (i : Nat) (ins : CheckedInsn) :
    Option (List Nat) :=
  let nextOff := ins.offset + ins.len
  match ins.op.mn, ins.args with
  | .jmp, [.imm disp] =>
      let tgtInt := Int.ofNat nextOff + wordToSignedInt disp
      if tgtInt < 0 then none
      else
        match findNodeByOffset insns retOffset tgtInt.toNat with
        | some idx => some [idx]
        | none => none
  | .jcc _, [.imm disp] =>
      let tgtInt := Int.ofNat nextOff + wordToSignedInt disp
      if tgtInt < 0 then none
      else
        match findNodeByOffset insns retOffset tgtInt.toNat with
        | some idx => some [i + 1, idx]
        | none => none
  | .jmp, _ | .jcc _, _ | .call, _ | .ret, _ => none
  | _, _ => some [i + 1]

/-- Verify that EVERY instruction in `insns` (even unreachable code) has valid intra-kernel
branch targets and a well-defined `rspDepthDelta`. -/
def checkAllBranchesAndDeltas (insns : Array CheckedInsn) (retOffset : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
        match insns[i]? with
        | none => false
        | some ins =>
            (succNodes insns retOffset i ins).isSome &&
            (rspDepthDelta ins.op ins.args).isSome &&
            go rem (i + 1)
  go insns.size 0

/-- Push a successor `(succIdx, depth)` into the `depths` array and worklist, failing closed if
`succIdx` already has a different stack depth. -/
def propagateEdge (depths : Array (Option Nat)) (wl : List (Nat × Nat))
    (succIdx depth : Nat) : Option (Array (Option Nat) × List (Nat × Nat)) :=
  match depths[succIdx]? with
  | none => none
  | some none => some (depths.set! succIdx (some depth), (succIdx, depth) :: wl)
  | some (some prev) => if prev == depth then some (depths, wl) else none

def propagateEdges (depths : Array (Option Nat)) (wl : List (Nat × Nat))
    (depth : Nat) : List Nat → Option (Array (Option Nat) × List (Nat × Nat))
  | [] => some (depths, wl)
  | s :: rest => do
      let (depths', wl') ← propagateEdge depths wl s depth
      propagateEdges depths' wl' depth rest

/-- Exact CFG worklist verifying:
- entry node `0` starts at `depth = 0`,
- every reachable node satisfies `0 ≤ depth ≤ maxStackBytes`,
- every merge / loop back-edge agrees on exact `rsp` depth,
- `retOffset` node (`insns.size`) is reached with exact `depth = 0`. -/
def verifyStackCfgAux (insns : Array CheckedInsn) (retOffset maxStack : Nat) :
    Nat → Array (Option Nat) → List (Nat × Nat) → Bool
  | 0, _, _ => false
  | _ + 1, depths, [] =>
      depths[insns.size]? == some (some 0)
  | fuel + 1, depths, (idx, d) :: wl =>
      if idx == insns.size then
        if d == 0 then verifyStackCfgAux insns retOffset maxStack fuel depths wl
        else false
      else
        match insns[idx]? with
        | none => false
        | some ins =>
            match rspDepthDelta ins.op ins.args, succNodes insns retOffset idx ins with
            | some delta, some succs =>
                let dNextInt := Int.ofNat d + delta
                if dNextInt < 0 || dNextInt.toNat > maxStack then false
                else
                  match propagateEdges depths wl dNextInt.toNat succs with
                  | none => false
                  | some (depths', wl') =>
                      verifyStackCfgAux insns retOffset maxStack fuel depths' wl'
            | _, _ => false

def verifyStackCfg (insns : Array CheckedInsn) (retOffset maxStack : Nat) : Bool :=
  let nNodes := insns.size + 1
  let initDepths : Array (Option Nat) := (Array.replicate nNodes none).set! 0 (some 0)
  -- Each node is pushed onto the worklist at most once (when transitioning `none → some d`),
  -- so `nNodes + 1` steps always suffice to drain the worklist completely.
  verifyStackCfgAux insns retOffset maxStack (nNodes + 1) initDepths [(0, 0)]

/-! ## Top-Level Decidable Safety Validator (`checkCodeSafe`) -/

/-- Pure decidable x86-64 machine-code safety validator for `AccFfi`.
Verifies:
1. `0 < codeBytes.size`, `retOffset < codeBytes.size`, `codeBytes[retOffset]? == some 0xC3`,
   and tail padding after `retOffset + 1` is strictly `0x90`/`0xCC`;
2. Every instruction in `[0, retOffset)` decodes via `IxCC.X86.Decode` with length `1..15`,
   zero `call`/`syscall`/`int`/premature `ret`/denied FP control opcodes, and satisfies
   `abi.isaFeatureMask`;
3. Every intra-kernel branch lands on an exact decoded instruction boundary (or `retOffset`);
4. Exact `rsp` stack depth stays within `[0, abi.maxStackBytes]` on all paths and returns to
   `0` at `retOffset`. -/
def checkCodeSafe (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) : Bool :=
  if !(0 < codeBytes.size && retOffset < codeBytes.size) then false
  else if codeBytes[retOffset]? != some 0xC3 then false
  else if !checkTailPadding codeBytes (retOffset + 1) then false
  else
    match scanInstructions abi retOffset codeBytes with
    | none => false
    | some insnList =>
        let insns := insnList.toArray
        checkAllBranchesAndDeltas insns retOffset &&
        verifyStackCfg insns retOffset abi.maxStackBytes.toNat

/-! ## Structural Soundness & Negative Control Theorems for `checkCodeSafe` -/

/-- Any blob accepted by `checkCodeSafe` is non-empty, has `retOffset < codeBytes.size`,
has `0xC3` (`ret`) at `retOffset`, and has valid tail padding. -/
theorem checkCodeSafe_ok_bounds {abi : ExternAbi} {retOffset : Nat} {codeBytes : ByteArray}
    (hok : checkCodeSafe abi retOffset codeBytes = true) :
    0 < codeBytes.size ∧ retOffset < codeBytes.size ∧
    codeBytes[retOffset]? = some 0xC3 ∧
    checkTailPadding codeBytes (retOffset + 1) = true := by
  unfold checkCodeSafe at hok
  by_cases h1 : (0 < codeBytes.size && retOffset < codeBytes.size) = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : (codeBytes[retOffset]? != some 0xC3) = true
    · simp [h2] at hok
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : checkTailPadding codeBytes (retOffset + 1) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hret : codeBytes[retOffset]? = some 0xC3 := by
          cases hb : (codeBytes[retOffset]? == some 0xC3) with
          | false => simp [bne, hb] at h2
          | true => exact beq_iff_eq.mp hb
        exact ⟨h1.1, h1.2, hret, h3⟩
      · simp [h3] at hok
  · simp [h1] at hok

/-- Empty machine-code blobs always fail closed. -/
theorem checkCodeSafe_rejects_empty (abi : ExternAbi) (retOffset : Nat) :
    checkCodeSafe abi retOffset ByteArray.empty = false := by
  unfold checkCodeSafe
  simp [ByteArray.size]

/-- Missing `0xC3` (`ret`) at `retOffset` always fails closed. -/
theorem checkCodeSafe_rejects_missing_ret {abi : ExternAbi} {retOffset : Nat}
    {codeBytes : ByteArray} (hno : codeBytes[retOffset]? ≠ some 0xC3) :
    checkCodeSafe abi retOffset codeBytes = false := by
  cases hc : checkCodeSafe abi retOffset codeBytes with
  | false => rfl
  | true => exact absurd (checkCodeSafe_ok_bounds hc).2.2.1 hno

/-- Concrete kernel-checked negative controls: `syscall`, `int 0x80`, `call rel32`,
premature `ret`, unaligned mid-instruction branch target, ISA violation (`mulx` under
`isaMaskBase = 0`), and unbalanced stack (`push rbx; ret`) are all rejected fail-closed! -/
private def ncBaseAbi : ExternAbi :=
  { regArity := 1, argRegMask := 1, maxStackBytes := 0, isaFeatureMask := isaMaskBase }

private def ncStack8Abi : ExternAbi :=
  { regArity := 1, argRegMask := 1, maxStackBytes := 8, isaFeatureMask := isaMaskBase }

-- 1. `syscall` (`0F 05`) before `ret` (`C3`) -> REJECTED
theorem checkCodeSafe_rejects_syscall_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0x0F, 0x05, 0xC3]) = false := by decide +kernel

-- 2. `int 0x80` (`CD 80`) before `ret` (`C3`) -> REJECTED
theorem checkCodeSafe_rejects_int80_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0xCD, 0x80, 0xC3]) = false := by decide +kernel

-- 3. `call +0` (`E8 00 00 00 00`) before `ret` (`C3`) -> REJECTED
theorem checkCodeSafe_rejects_call_sample :
    checkCodeSafe ncBaseAbi 5 (ByteArray.mk #[0xE8, 0x00, 0x00, 0x00, 0x00, 0xC3]) = false := by
  decide +kernel

-- 4. Premature `ret` (`C3`) before `retOffset = 1` -> REJECTED
theorem checkCodeSafe_rejects_premature_ret_sample :
    checkCodeSafe ncBaseAbi 1 (ByteArray.mk #[0xC3, 0xC3]) = false := by decide +kernel

-- 5. Unbalanced stack (`push rbx; ret` = `53 C3`) -> REJECTED even with maxStackBytes = 8
theorem checkCodeSafe_rejects_unbalanced_stack_sample :
    checkCodeSafe ncStack8Abi 1 (ByteArray.mk #[0x53, 0xC3]) = false := by decide +kernel

-- 6. Stack budget overflow (`push rbx; pop rbx; ret` = `53 5B C3`) rejected under maxStackBytes = 0,
--    accepted under maxStackBytes = 8!
theorem checkCodeSafe_stack_budget_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0x53, 0x5B, 0xC3]) = false ∧
    checkCodeSafe ncStack8Abi 2 (ByteArray.mk #[0x53, 0x5B, 0xC3]) = true := by decide +kernel

-- 7. Mid-instruction jump (`jmp +1` over 2-byte `xor eax, eax` landing at offset 3 inside `31 C0`) -> REJECTED
theorem checkCodeSafe_rejects_mid_insn_jump_sample :
    checkCodeSafe ncBaseAbi 4 (ByteArray.mk #[0xEB, 0x01, 0x31, 0xC0, 0xC3]) = false := by
  decide +kernel

-- 8. ISA gating: `adcx rax, rbx` (`66 48 0F 38 F6 C3`) rejected under `isaMaskBase`, accepted under `isaMaskAdxBmi2`!
theorem checkCodeSafe_isa_gating_sample :
    checkCodeSafe ncBaseAbi 6 (ByteArray.mk #[0x66, 0x48, 0x0F, 0x38, 0xF6, 0xC3, 0xC3]) = false ∧
    checkCodeSafe { ncBaseAbi with isaFeatureMask := isaMaskAdxBmi2 } 6
      (ByteArray.mk #[0x66, 0x48, 0x0F, 0x38, 0xF6, 0xC3, 0xC3]) = true := by
  decide +kernel

end IxCC.Argument.AccFfi
