import IxCC.X86.Decode
import IxCC.X86.Eval
import IxCC.X86.Fp.Decode

/-! Local execution of independently decoded instructions with byte RIP and
the four condition flags read by the emitted branches. Linear rows run the
table's executor `Op.exec` on the machine's flags, exactly the executor and
semantic function the typed machine uses; control rows move RIP and the
stack. Memory permissions are the per-byte local model. Undefined flags
(IMUL's SF and ZF, a shift's OF) stay unknown, so an unsupported read is a fault rather
than a guess. -/

namespace IxCC.X86

namespace Decode.Operation

/-- `call rel32` with a displacement's 32-bit pattern. -/
def call (displacement : Imm32) : Operation := .op Op.callRel32 [.imm (signExtend32 displacement)]
/-- `jmp rel32`. -/
def jump (displacement : Imm32) : Operation := .op Op.jmpRel32 [.imm (signExtend32 displacement)]
/-- `jcc rel32`. -/
def branch (condition : Condition) (displacement : Imm32) : Operation :=
  .op (Op.jccRel32 condition) [.imm (signExtend32 displacement)]
/-- `jmp rel8` (`EB ib`). -/
def jump8 (displacement : UInt8) : Operation := .op Op.jmpRel8 [.imm (signExtend8 displacement)]
/-- `jcc rel8` (`70+cc ib`). -/
def branch8 (condition : Condition) (displacement : UInt8) : Operation :=
  .op (Op.jccRel8 condition) [.imm (signExtend8 displacement)]
/-- 2-byte `nop` (`66 90`). -/
def nop2 : Operation := .op Op.nop2 []
/-- `ret`. -/
def ret : Operation := .op Op.retZO []

end Decode.Operation

namespace ByteEval

structure State where
  core : Core
  rip : Word
  flags : Flags := {}

inductive Fault where
  | memory (fault : MemoryFault)
  | decode (rip : Word)
  | undefinedCondition (condition : Condition)
  /-- `#DE` from `div`. -/
  | divideError
  /-- `#GP(0)` from `ldmxcsr` with reserved MXCSR bits `[31:16]` nonzero. -/
  | reservedMxcsr (val : UInt32)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def Fault.ofExec : ExecFault → Fault
  | .memory fault => .memory fault
  | .semantic (.undefinedCondition condition) => .undefinedCondition condition
  | .semantic .divideError => .divideError

/-- Arithmetic RIP addition wraps at 64 bits, as do effective addresses. -/
def relative (next : Word) (displacement : Imm32) : Word := next + signExtend32 displacement

/-- Short 8-bit PC-relative RIP addition. -/
def relative8 (next : Word) (displacement : UInt8) : Word := next + signExtend8 displacement

/-- Execute one decoded row. Control rows use their canonical rel32 value;
a conditional row asks its semantics whether it is taken. -/
def execute (decoded : Decode.Decoded) (state : State) : Except Fault State := do
  let core := state.core
  let next := state.rip + UInt64.ofNat decoded.length
  match decoded.operation with
  | .op o args =>
    match o.mn, args with
    | .call, [.imm displacement] =>
        let stack := core.readReg .rsp - 8
        let memory ← (core.memory.write64? stack next).mapError Fault.memory
        return { state with core := { core.setReg .rsp stack with memory }, rip := next + displacement }
    | .jmp, [.imm displacement] => return { state with rip := next + displacement }
    | .jcc _, [.imm displacement] =>
        let out ← ((desc o).sem ⟨[displacement], state.flags.restrict (desc o).flagsIn⟩).mapError
          (Fault.ofExec ∘ ExecFault.semantic)
        return { state with rip := if out.taken == some true then next + displacement else next }
    | .ret, [] =>
        let stack := core.readReg .rsp
        let target ← (core.memory.read64? stack).mapError Fault.memory
        return { state with core := core.setReg .rsp (stack + 8), rip := target }
    | _, _ =>
        let (core, flags) ← (o.exec args core state.flags).mapError Fault.ofExec
        return { core, rip := next, flags }

def step (text : ByteArray) (textBase : Word) (state : State) : Except Fault State :=
  match Decode.decodeAt text (state.rip - textBase).toNat with
  | none => .error (.decode state.rip)
  | some decoded => execute decoded state

def run (text : ByteArray) (textBase : Word) : Nat → State → Except Fault State
  | 0, state => .ok state
  | fuel + 1, state => do
      let next ← step text textBase state
      run text textBase fuel next

/-! ## MXCSR-Extended State (`FpState`) & `ldmxcsr` Execution -/

/-- Canonical deterministic MXCSR default (`0x1F80`: RNE, all exceptions masked,
`FTZ = 0`, `DAZ = 0`). -/
def defaultMxcsr : UInt32 := Fp.defaultMxcsr

/-- Extended byte-machine state carrying `mxcsr : UInt32 := 0x1F80` alongside the
existing 3-field `ByteEval.State` (keeping all existing `ByteEval.State`
positional literals and downstream proofs intact). -/
structure FpState where
  base : State
  mxcsr : UInt32 := 0x1F80

namespace FpState

def ofState (state : State) (mxcsr : UInt32 := defaultMxcsr) : FpState :=
  { base := state, mxcsr }

def core (s : FpState) : Core := s.base.core
def rip (s : FpState) : Word := s.base.rip
def flags (s : FpState) : Flags := s.base.flags

end FpState

/-- Single step on `FpState`: decodes and executes all standard `X86.Op` rows
via `Decode.decodeAt` / `execute` (preserving `state.mxcsr`), and falls back to
`X86.Fp.decodeLdmxcsrAt` (`0F AE /2`) updating `state.mxcsr` from a checked
32-bit memory read (failing closed on unreadable memory). -/
def fpStep (text : ByteArray) (textBase : Word) (state : FpState) : Except Fault FpState :=
  let off := (state.base.rip - textBase).toNat
  match Decode.decodeAt text off with
  | some decoded => do
      let nextBase ← execute decoded state.base
      return { state with base := nextBase }
  | none =>
      match Fp.decodeLdmxcsrAt text off with
      | some (addr, len) => do
          let ea := addr.eval state.base.core
          let word ← (state.base.core.memory.read? .w32 ea).mapError Fault.memory
          let val := word.toUInt32
          if (val &&& 0xFFFF0000) != 0 then
            .error (.reservedMxcsr val)
          else
            return {
              base := { state.base with rip := state.base.rip + UInt64.ofNat len }
              mxcsr := val
            }
      | none => .error (.decode state.base.rip)

/-- Multi-step execution on `FpState`. -/
def fpRun (text : ByteArray) (textBase : Word) : Nat → FpState → Except Fault FpState
  | 0, state => .ok state
  | fuel + 1, state => do
      let next ← fpStep text textBase state
      fpRun text textBase fuel next

/-- Any successful standard `ByteEval.step` lifts identically onto `FpState`,
preserving `mxcsr`. -/
theorem fpStep_lift_step {text : ByteArray} {textBase : Word} {state : FpState} {next : State}
    (h : step text textBase state.base = .ok next) :
    fpStep text textBase state = .ok { state with base := next } := by
  unfold step at h
  unfold fpStep
  dsimp only
  cases hd : Decode.decodeAt text (state.base.rip - textBase).toNat with
  | none => rw [hd] at h; cases h
  | some decoded =>
      rw [hd] at h
      simp only [h, bind, Except.bind, pure, Except.pure]

/-- Any `Decode.decodeAt` row preserves `mxcsr` under `fpStep`. -/
theorem fpStep_preserves_mxcsr {text : ByteArray} {textBase : Word} {state next : FpState}
    {decoded : Decode.Decoded}
    (hd : Decode.decodeAt text (state.base.rip - textBase).toNat = some decoded)
    (h : fpStep text textBase state = .ok next) :
    next.mxcsr = state.mxcsr := by
  unfold fpStep at h
  dsimp only at h
  rw [hd] at h
  cases hx : execute decoded state.base with
  | error e => simp [hx, bind, Except.bind] at h
  | ok b =>
      simp [hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      rfl

/-- `fpStep` executes `ldmxcsr [addr]` (`0F AE /2`) updating `state.mxcsr` to
the loaded 32-bit word when readable and reserved MXCSR bits `[31:16]` are zero. -/
theorem fpStep_ldmxcsr {text : ByteArray} {textBase : Word} {state : FpState}
    {addr : MemAddr} {len : Nat} {word : Word}
    (hnone : Decode.decodeAt text (state.base.rip - textBase).toNat = none)
    (hld : Fp.decodeLdmxcsrAt text (state.base.rip - textBase).toNat = some (addr, len))
    (hread : state.base.core.memory.read? .w32 (addr.eval state.base.core) = .ok word)
    (hvalid : ((word.toUInt32 &&& 0xFFFF0000) != 0) = false) :
    fpStep text textBase state =
      .ok { base := { state.base with rip := state.base.rip + UInt64.ofNat len }
            mxcsr := word.toUInt32 } := by
  simp [fpStep, hnone, hld, hread, hvalid, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- `fpStep` raises `.reservedMxcsr` (`#GP(0)`) on `ldmxcsr [addr]` whenever reserved MXCSR
bits `[31:16]` of the loaded 32-bit word are nonzero (Intel SDM `LDMXCSR`). -/
theorem fpStep_ldmxcsr_reserved_fault {text : ByteArray} {textBase : Word} {state : FpState}
    {addr : MemAddr} {len : Nat} {word : Word}
    (hnone : Decode.decodeAt text (state.base.rip - textBase).toNat = none)
    (hld : Fp.decodeLdmxcsrAt text (state.base.rip - textBase).toNat = some (addr, len))
    (hread : state.base.core.memory.read? .w32 (addr.eval state.base.core) = .ok word)
    (hres : ((word.toUInt32 &&& 0xFFFF0000) != 0) = true) :
    fpStep text textBase state = .error (.reservedMxcsr word.toUInt32) := by
  simp [fpStep, hnone, hld, hread, hres, bind, Except.bind, Except.mapError]

/-- `fpStep` fails closed on `ldmxcsr [addr]` when the 4-byte memory read faults. -/
theorem fpStep_ldmxcsr_fault {text : ByteArray} {textBase : Word} {state : FpState}
    {addr : MemAddr} {len : Nat} {fault : MemoryFault}
    (hnone : Decode.decodeAt text (state.base.rip - textBase).toNat = none)
    (hld : Fp.decodeLdmxcsrAt text (state.base.rip - textBase).toNat = some (addr, len))
    (hread : state.base.core.memory.read? .w32 (addr.eval state.base.core) = .error fault) :
    fpStep text textBase state = .error (.memory fault) := by
  simp [fpStep, hnone, hld, hread, bind, Except.bind, Except.mapError]

/-- Any successful `ByteEval.run` lifts identically onto `FpState`, preserving `mxcsr`. -/
theorem fpRun_lift_run {text : ByteArray} {textBase : Word} :
    ∀ (fuel : Nat) {state : FpState} {next : State},
      run text textBase fuel state.base = .ok next →
      fpRun text textBase fuel state = .ok { state with base := next }
  | 0, state, next, h => by
      simp [run] at h
      subst h
      rfl
  | fuel + 1, state, next, h => by
      unfold run at h
      unfold fpRun
      cases hs : step text textBase state.base with
      | error e => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp [hs, bind, Except.bind] at h
          rw [fpStep_lift_step hs]
          exact fpRun_lift_run fuel h

end ByteEval
end IxCC.X86
