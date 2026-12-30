import IxCC.X86.ByteEval

/-!
# Microarchitectural Constant-Time Leakage Model for x86-64 Machine Code

Defines the security lattice (`Sec`), function-level constant-time policy (`CtPolicy`),
step-by-step microarchitectural observation trace (`CtObs`, `CtTrace`) directly over
decoded x86-64 machine instructions executed by `ByteEval`, and the formal
non-interference predicate `ConstantTime`.

## Leakage Channels Modeled

At every decoded x86-64 instruction step (`stepTrace`), an attacker observes:
1. **Control-flow PC & branch outcome**: the fetched `rip` and the step `outcome`
   (`.ok nextRip`, revealing taken vs not-taken branch targets and return targets,
   or `.error fault`, revealing any architectural fault).
2. **Memory access addresses**: every effective address and byte width read
   (`memReads`: explicit loads, `pop`, `ret`) or written (`memWrites`: explicit
   stores, `push`, `call`). `lea` computes an address without touching memory and
   emits no memory access, matching x86-64 hardware.
3. **Variable-time instruction operands**: operand values of `div` (divisor and
   `rdx:rax` dividend) and `bsr` (source operand), which have data-dependent
   latency and/or data-dependent fault conditions on x86-64.
4. **Shift and rotate counts**: masked counts of `shl`/`shr`/`sar`/`rol`/`ror`,
   BMI2 `shlx`/`shrx`/`sarx`/`rorx`, and SSE2 `pslld`/`psrld`.
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## Security Lattice -/

/-- Two-point information-flow security lattice: public (`pub`) ≤ secret (`secret`). -/
inductive Sec where
  | pub
  | secret
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace Sec

/-- Least upper bound (taint propagation join). -/
def join : Sec → Sec → Sec
  | .pub, .pub => .pub
  | _, _ => .secret

/-- Partial order (`pub ≤ pub`, `pub ≤ secret`, `secret ≤ secret`). -/
def le : Sec → Sec → Bool
  | .pub, _ => true
  | .secret, .secret => true
  | .secret, .pub => false

@[simp] theorem join_pub_left (s : Sec) : join .pub s = s := by cases s <;> rfl
@[simp] theorem join_pub_right (s : Sec) : join s .pub = s := by cases s <;> rfl
@[simp] theorem join_secret_left (s : Sec) : join .secret s = .secret := by cases s <;> rfl
@[simp] theorem join_secret_right (s : Sec) : join s .secret = .secret := by cases s <;> rfl
@[simp] theorem join_self (s : Sec) : join s s = s := by cases s <;> rfl

theorem join_comm (a b : Sec) : join a b = join b a := by cases a <;> cases b <;> rfl
theorem join_assoc (a b c : Sec) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_eq_pub {a b : Sec} (h : join a b = .pub) : a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp_all [join]

@[simp] theorem le_refl (s : Sec) : le s s = true := by cases s <;> rfl

theorem le_trans {a b c : Sec} (h₁ : le a b = true) (h₂ : le b c = true) : le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le]

theorem le_pub_left (s : Sec) : le .pub s = true := by cases s <;> rfl
theorem le_secret_right (s : Sec) : le s .secret = true := by cases s <;> rfl

theorem eq_pub_of_le_pub {a b : Sec} (hle : le a b = true) (hb : b = .pub) : a = .pub := by
  cases a <;> cases b <;> simp_all [le]

theorem le_join_left (a b : Sec) : le a (join a b) = true := by cases a <;> cases b <;> rfl
theorem le_join_right (a b : Sec) : le b (join a b) = true := by cases a <;> cases b <;> rfl

theorem join_le {a b c : Sec} (ha : le a c = true) (hb : le b c = true) :
    le (join a b) c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [join, le]

end Sec

/-! ## Microarchitectural Observations & Trace -/

/-- Outcome of one x86-64 machine step: either the next instruction pointer
(revealing branch target / taken vs not-taken / return target) or the architectural
fault raised. -/
inductive StepOutcome where
  | next (rip : Word)
  | fault (fault : ByteEval.Fault)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Microarchitectural observation emitted by one decoded x86-64 machine step. -/
structure CtObs where
  /-- Instruction pointer fetched at the start of the step. -/
  rip : Word
  /-- Memory read effective addresses and byte counts (explicit loads, `pop`, `ret`). -/
  memReads : List Access
  /-- Memory write effective addresses and byte counts (explicit stores, `push`, `call`). -/
  memWrites : List Access
  /-- Operands leaked by variable-time instructions (`div`, `bsr`). -/
  varTimeOperands : List Word
  /-- Shift or rotate count leaked by shift/rotate instructions. -/
  shiftCount : Option Nat
  /-- Step outcome: either the next instruction pointer or the architectural fault. -/
  outcome : StepOutcome
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A complete microarchitectural execution trace (one `CtObs` per executed instruction). -/
abbrev CtTrace := List CtObs

/-- Shift or rotate count observed by hardware on a non-control row. -/
def opShiftCount (o : Op) (args : List Arg) (core : Core) : Option Nat :=
  match o.mn with
  | .shl | .shr | .sar | .rol | .ror =>
      match o.form, args with
      | .MC, _ => some (X86.shiftCount o.w (core.readReg .rcx))
      | _, [_, .imm count] => some (X86.shiftCount o.w count)
      | _, _ => none
  | .shlx | .shrx | .sarx =>
      match args with
      | [_, _, .reg cnt] => some (X86.shiftCount o.w (core.readReg cnt))
      | _ => none
  | .rorx =>
      match args with
      | [_, _, .imm count] => some (X86.shiftCount o.w count)
      | _ => none
  | .pslld | .psrld =>
      match args with
      | [_, .imm count] => some count.toUInt8.toNat
      | _ => none
  | _ => none

/-- Variable-time operands leaked by `div` (divisor, low dividend, high dividend)
or `bsr` (source operand). -/
def opVarTimeOperands (o : Op) (args : List Arg) (core : Core) : List Word :=
  match o.mn with
  | .div | .idiv =>
      match o.inputs args core with
      | .ok inputs => inputs
      | .error _ => []
  | .bsr =>
      match o.inputs args core with
      | .ok inputs => inputs.drop 1
      | .error _ => []
  | _ => []

/-- Memory reads, memory writes, variable-time operands, and shift count observed
when executing one decoded x86-64 instruction on `state`. -/
def obsFields (decoded : Decode.Decoded) (state : ByteEval.State) :
    List Access × List Access × List Word × Option Nat :=
  let core := state.core
  match decoded.operation with
  | .op o args =>
      match o.mn, args with
      | .call, [.imm _] => ([], [⟨core.readReg .rsp - 8, 8⟩], [], none)
      | .jmp, [.imm _] => ([], [], [], none)
      | .jcc _, [.imm _] => ([], [], [], none)
      | .ret, [] => ([⟨core.readReg .rsp, 8⟩], [], [], none)
      | _, _ =>
          (o.reads args core, o.writes args core,
           opVarTimeOperands o args core, opShiftCount o args core)

/-- Execute one decoded x86-64 step directly via `ByteEval.execute`, returning
both its microarchitectural observation `CtObs` and the next machine state (if no fault). -/
def executeTrace (decoded : Decode.Decoded) (state : ByteEval.State) :
    CtObs × Option ByteEval.State :=
  let (reads, writes, varTime, sc) := obsFields decoded state
  match ByteEval.execute decoded state with
  | .error fault =>
      ({ rip := state.rip, memReads := reads, memWrites := writes,
         varTimeOperands := varTime, shiftCount := sc,
         outcome := .fault fault }, none)
  | .ok next =>
      ({ rip := state.rip, memReads := reads, memWrites := writes,
         varTimeOperands := varTime, shiftCount := sc,
         outcome := .next next.rip }, some next)

/-- Memory reads and writes observed when executing one decoded AVX-512 instruction. -/
def avx512ObsFields (decoded : ByteEval.DecodedAvx512) (state : ByteEval.State) :
    List Access × List Access :=
  let core := state.core
  match decoded with
  | .core (.vmovdqu64Load _ addr) _ | .core (.vmovdqa64Load _ addr) _ =>
      ([⟨addr.eval core, 64⟩], [])
  | .core (.vmovdqu64Store addr _) _ | .core (.vmovdqa64Store addr _) _ =>
      ([], [⟨addr.eval core, 64⟩])
  | .core (.vpbroadcastqMem _ addr) _ => ([⟨addr.eval core, 8⟩], [])
  | .core (.vpbroadcastdMem _ addr) _ => ([⟨addr.eval core, 4⟩], [])
  | .core (.vpbroadcastbMem _ addr) _ => ([⟨addr.eval core, 1⟩], [])
  | .ext (.vinserti64x2Mem _ _ addr _) _ => ([⟨addr.eval core, 16⟩], [])
  | _ => ([], [])

/-- Execute one decoded AVX-512 instruction directly via `ByteEval.executeAvx512`,
returning both its microarchitectural observation `CtObs` and the next machine state. -/
def executeAvx512Trace (decoded : ByteEval.DecodedAvx512) (state : ByteEval.State) :
    CtObs × Option ByteEval.State :=
  let (reads, writes) := avx512ObsFields decoded state
  match ByteEval.executeAvx512 decoded state with
  | .error fault =>
      ({ rip := state.rip, memReads := reads, memWrites := writes,
         varTimeOperands := [], shiftCount := none,
         outcome := .fault fault }, none)
  | .ok next =>
      ({ rip := state.rip, memReads := reads, memWrites := writes,
         varTimeOperands := [], shiftCount := none,
         outcome := .next next.rip }, some next)

/-- Fetch, decode, and execute one x86-64 instruction from compiled machine code
bytes `text` mapped at `textBase`, recording its microarchitectural observation. -/
def stepTrace (text : ByteArray) (textBase : Word) (state : ByteEval.State) :
    CtObs × Option ByteEval.State :=
  let off := (state.rip - textBase).toNat
  match Decode.decodeAt text off with
  | some decoded => executeTrace decoded state
  | none =>
      match ByteEval.decodeAvx512At text off with
      | some decoded512 => executeAvx512Trace decoded512 state
      | none =>
          ({ rip := state.rip, memReads := [], memWrites := [],
             varTimeOperands := [], shiftCount := none,
             outcome := .fault (.decode state.rip) }, none)

/-- `stepTrace` computes the exact same state transition as `ByteEval.step`. -/
theorem stepTrace_snd_eq_byteEval (text : ByteArray) (textBase : Word) (state : ByteEval.State) :
    (stepTrace text textBase state).2 = (ByteEval.step text textBase state).toOption := by
  unfold stepTrace ByteEval.step
  dsimp only
  cases hdec : Decode.decodeAt text (state.rip - textBase).toNat with
  | none =>
      cases h512 : ByteEval.decodeAvx512At text (state.rip - textBase).toNat with
      | none => rfl
      | some decoded512 =>
          simp only [executeAvx512Trace]
          cases ByteEval.executeAvx512 decoded512 state <;> rfl
  | some decoded =>
      simp only [executeTrace]
      cases hexec : ByteEval.execute decoded state <;> rfl

/-- Run compiled x86-64 machine code for up to `fuel` steps, stopping when execution
reaches the caller's return address `returnRip` or raises an architectural fault, and
returning the full microarchitectural observation trace `CtTrace`. -/
def runTrace (text : ByteArray) (textBase returnRip : Word) :
    Nat → ByteEval.State → CtTrace
  | 0, _ => []
  | fuel + 1, state =>
      if state.rip == returnRip then []
      else
        let (obs, next?) := stepTrace text textBase state
        match next? with
        | none => [obs]
        | some next => obs :: runTrace text textBase returnRip fuel next

/-! ## Security Policy & Low-Equivalence -/

/-- A static byte-address region `[base, base + size)` with a security classification. -/
structure MemRegion where
  base : Word
  size : Nat
  sec : Sec
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Whether byte address `addr` lies in `[base, base + size)` (modulo `2^64`). -/
def inByteRange (base : Word) (size : Nat) (addr : Word) : Bool :=
  (addr - base).toNat < size

/-- An entry-register memory buffer `[reg₀, reg₀ + size)` guaranteed disjoint
from the protected stack/return-address region `[rsp₀ - stackReserve, rsp₀ + 8)`. -/
structure DisjointBuffer where
  reg : GPR
  size : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Constant-time security policy for a compiled x86-64 function entry point. -/
structure CtPolicy where
  /-- Initial security level of each GPR (`rsp` must be `.pub`). -/
  gpr : GPR → Sec := fun _ => .pub
  /-- Initial security level of each XMM register. -/
  xmm : XMM → Sec := fun _ => .pub
  /-- Initial security level of each condition flag. -/
  flag : Flag → Sec := fun _ => .pub
  /-- Default security level of writable memory outside explicit public stack/regions. -/
  memDefault : Sec := .secret
  /-- Security level of read-only memory (`memory.writable a = false`, e.g., `.rodata`). -/
  roMem : Sec := .pub
  /-- Explicit address-range memory regions. Public regions must agree at entry. -/
  regions : List MemRegion := []
  /-- Explicit stack slot classifications `(offsetFromRsp0, byteLen, sec)`. -/
  stackSlots : List (Word × Nat × Sec) := []
  /-- Explicit entry-register buffers guaranteed disjoint from
  `[rsp₀ - stackReserve .. rsp₀ + 8)`. Empty by default (fail-closed: stores
  through general pointers invalidate tracked return slots unless proven within
  a declared disjoint buffer). -/
  disjointBuffers : List DisjointBuffer := []
  /-- Number of stack bytes below `rsp₀` protected alongside `[rsp₀ .. rsp₀ + 7]`
  against aliasing with declared `disjointBuffers`. -/
  stackReserve : Nat := 0

/-- Two flag registers have identical definedness (`isSome`) on every modeled flag. -/
def FlagsSameDefined (f₁ f₂ : ByteEval.Flags) : Prop :=
  ∀ fl : Flag, (f₁.get fl).isSome = (f₂.get fl).isSome

/-- Initial low-equivalence of two concrete x86-64 machine states at function entry
with respect to `policy`, compiled code base `textBase`, entry offset `entryOff`,
caller return address `returnRip`, and initial stack pointer `rsp₀`.

Two states are low-equivalent when they agree on:
- entry `rip = textBase + entryOff` and stack pointer `rsp = rsp₀`;
- every public GPR, public XMM register, and public condition flag (plus identical
  definedness on all flags);
- memory read/write permission maps;
- the 8-byte return address `returnRip` stored at `[rsp₀ .. rsp₀ + 7]`;
- explicit non-aliasing between each declared `DisjointBuffer` and the stack
  return/reserve region `[rsp₀ - policy.stackReserve .. rsp₀ + 8)`;
- every byte classified as public by `policy` (read-only memory when `roMem = .pub`,
  writable memory when `memDefault = .pub`, explicit public `stackSlots`, and
  explicit public `regions`).

All secret registers, secret XMMs, secret flags, and secret memory/stack bytes may
differ arbitrarily between `s₁` and `s₂`. -/
structure InitialLowEquiv (policy : CtPolicy) (textBase : Word) (entryOff : Nat)
    (returnRip rsp₀ : Word) (s₁ s₂ : ByteEval.State) : Prop where
  rip₁ : s₁.rip = textBase + UInt64.ofNat entryOff
  rip₂ : s₂.rip = textBase + UInt64.ofNat entryOff
  rsp₁ : s₁.core.readReg .rsp = rsp₀
  rsp₂ : s₂.core.readReg .rsp = rsp₀
  gpr : ∀ r : GPR, policy.gpr r = .pub → s₁.core.readReg r = s₂.core.readReg r
  xmm : ∀ x : XMM, policy.xmm x = .pub → s₁.core.readXmm x = s₂.core.readXmm x
  flagDef : FlagsSameDefined s₁.flags s₂.flags
  flagPub : ∀ fl : Flag, policy.flag fl = .pub → s₁.flags.get fl = s₂.flags.get fl
  readable : s₁.core.memory.readable = s₂.core.memory.readable
  writable : s₁.core.memory.writable = s₂.core.memory.writable
  roMem : policy.roMem = .pub →
    ∀ a : Word, s₁.core.memory.writable a = false →
      s₁.core.memory.bytes a = s₂.core.memory.bytes a
  rwMem : policy.memDefault = .pub →
    ∀ a : Word, s₁.core.memory.writable a = true →
      s₁.core.memory.bytes a = s₂.core.memory.bytes a
  retSlot₁ : s₁.core.memory.read64 rsp₀ = returnRip
  retSlot₂ : s₂.core.memory.read64 rsp₀ = returnRip
  retSlotBytes : ∀ i < 8,
    s₁.core.memory.bytes (rsp₀ + UInt64.ofNat i) = s₂.core.memory.bytes (rsp₀ + UInt64.ofNat i)
  disjointBufs : ∀ buf ∈ policy.disjointBuffers,
    ∀ i < buf.size, ∀ j < policy.stackReserve + 8,
      s₁.core.readReg buf.reg + UInt64.ofNat i ≠
        (rsp₀ - UInt64.ofNat policy.stackReserve) + UInt64.ofNat j
  stackPub : ∀ slot ∈ policy.stackSlots, slot.2.2 = .pub →
    ∀ i < slot.2.1,
      s₁.core.memory.bytes (rsp₀ + (slot.1 + UInt64.ofNat i)) =
        s₂.core.memory.bytes (rsp₀ + (slot.1 + UInt64.ofNat i))
  regionPub : ∀ reg ∈ policy.regions, reg.sec = .pub →
    ∀ a : Word, inByteRange reg.base reg.size a = true →
      s₁.core.memory.bytes a = s₂.core.memory.bytes a

/-- **Constant-Time Non-Interference Predicate** on compiled x86-64 machine code:
every pair of low-equivalent initial machine states (differing arbitrarily in all
secret registers, XMMs, flags, and memory/stack slots) produces bit-identical
microarchitectural observation traces `CtTrace` at every step budget `fuel`. -/
def ConstantTime (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : CtPolicy) : Prop :=
  ∀ (returnRip rsp₀ : Word) (s₁ s₂ : ByteEval.State),
    InitialLowEquiv policy textBase entryOff returnRip rsp₀ s₁ s₂ →
    ∀ (fuel : Nat),
      runTrace text textBase returnRip fuel s₁ =
      runTrace text textBase returnRip fuel s₂

end IxCC.X86.Ct
