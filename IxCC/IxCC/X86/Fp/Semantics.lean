import IxCC.X86.Fp.Syntax

/-!
# Deterministic Semantics for SSE2/FMA3/AVX2/AVX-512 FP & MXCSR (`IxCC.X86.Fp.Semantics`)

Pure deterministic state transition semantics parameterized by an explicit
`FpSemantics` table and `mxcsr : UInt32` (default `0x1F80`). Zero `Float`
nondeterminism, zero `extern`/FFI, zero `sorry`.
-/

set_option autoImplicit false

namespace IxCC.X86.Fp

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## Pure Lane Helpers -/

def xmmIdx : XMM → Nat
  | .xmm0  => 0  | .xmm1  => 1  | .xmm2  => 2  | .xmm3  => 3
  | .xmm4  => 4  | .xmm5  => 5  | .xmm6  => 6  | .xmm7  => 7
  | .xmm8  => 8  | .xmm9  => 9  | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

def xmmToZmm (x : XMM) : Zmm := (Zmm.ofCode? (xmmIdx x)).getD .zmm0
def ymmToZmm (y : Ymm) : Zmm := Zmm.ofYmm y

def lane32Of512 (v : Vec512) (i : Nat) : UInt32 :=
  UInt32.ofNat ((v.toNat >>> (32 * i)) % 2 ^ 32)

def lane64Of512 (v : Vec512) (i : Nat) : UInt64 :=
  UInt64.ofNat ((v.toNat >>> (64 * i)) % 2 ^ 64)

def setLane32Of512 (v : Vec512) (i : Nat) (x : UInt32) : Vec512 :=
  let shift := 32 * i
  let mask : Nat := ((2 ^ 32 - 1) <<< shift)
  BitVec.ofNat 512 ((v.toNat &&& (2 ^ 512 - 1 - mask)) ||| ((x.toNat % 2 ^ 32) <<< shift))

def setLane64Of512 (v : Vec512) (i : Nat) (x : UInt64) : Vec512 :=
  let shift := 64 * i
  let mask : Nat := ((2 ^ 64 - 1) <<< shift)
  BitVec.ofNat 512 ((v.toNat &&& (2 ^ 512 - 1 - mask)) ||| ((x.toNat % 2 ^ 64) <<< shift))

def zeroHi384 (v : Vec512) : Vec512 :=
  BitVec.ofNat 512 (v.toNat % 2 ^ 128)

def zeroHi256 (v : Vec512) : Vec512 :=
  BitVec.ofNat 512 (v.toNat % 2 ^ 256)

def vec512OfLanes32 (f : Nat → UInt32) : Vec512 :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n ((acc <<< 32) ||| (f n).toNat % 2 ^ 32)
  BitVec.ofNat 512 (go 16 0)

def vec512OfLanes64 (f : Nat → UInt64) : Vec512 :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n ((acc <<< 64) ||| (f n).toNat % 2 ^ 64)
  BitVec.ofNat 512 (go 8 0)

def vec256InZmmOfLanes32 (f : Nat → UInt32) : Vec512 :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n ((acc <<< 32) ||| (f n).toNat % 2 ^ 32)
  BitVec.ofNat 512 (go 8 0)

def vec256InZmmOfLanes64 (f : Nat → UInt64) : Vec512 :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | n + 1 => go n ((acc <<< 64) ||| (f n).toNat % 2 ^ 64)
  BitVec.ofNat 512 (go 4 0)

def readBytesLE (mem : Memory) (addr : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => readBytesLE mem addr n ||| ((mem.bytes (addr + UInt64.ofNat n)).toNat <<< (8 * n))

def writeBytesLE (mem : Memory) (addr : Word) (val : Nat) : Nat → Memory
  | 0 => mem
  | n + 1 =>
      (writeBytesLE mem addr val n).writeByte
        (addr + UInt64.ofNat n)
        (UInt8.ofNat ((val >>> (8 * n)) % 256))

/-- Permission-checked byte-array read for FP loads (fails closed on any unmapped byte). -/
def readFpBytes? (mem : Memory) (addr : Word) (width : Nat) : Except MemoryFault ByteArray :=
  if Memory.rangeAllowed mem.readable addr width then
    .ok (ByteArray.mk ((List.range width).map fun i => mem.bytes (addr + UInt64.ofNat i)).toArray)
  else
    .error { access := .read, address := addr, bytes := width }

/-- Any safe mapped FP memory read succeeds without faulting. -/
theorem readFpBytes?_ok_of_allowed {mem : Memory} {addr : Word} {width : Nat}
    (hsafe : Memory.rangeAllowed mem.readable addr width = true) :
    ∃ bs, readFpBytes? mem addr width = .ok bs ∧ bs.size = width := by
  refine ⟨ByteArray.mk ((List.range width).map fun i => mem.bytes (addr + UInt64.ofNat i)).toArray, ?_, ?_⟩
  · simp [readFpBytes?, hsafe]
  · change (((List.range width).map fun i => mem.bytes (addr + UInt64.ofNat i)).toArray).size = width
    simp

/-! ## Architectural FP Machine State -/

structure FpState where
  gprs : Registers
  zmms : Zmm → Vec512
  mem : Memory
  rip : Word
  mxcsr : UInt32 := defaultMxcsr

namespace FpState

def readZmm (s : FpState) (z : Zmm) : Vec512 := s.zmms z
def setZmm (s : FpState) (z : Zmm) (v : Vec512) : FpState :=
  { s with zmms := fun c => if c == z then v else s.zmms c }

def readYmmZ (s : FpState) (y : Ymm) : Vec512 := s.zmms (ymmToZmm y)
def setYmmZ (s : FpState) (y : Ymm) (v : Vec512) : FpState :=
  s.setZmm (ymmToZmm y) (zeroHi256 v)

def readXmmZ (s : FpState) (x : XMM) : Vec512 := s.zmms (xmmToZmm x)
def setXmmKeepUpper (s : FpState) (x : XMM) (v : Vec512) : FpState :=
  let old := s.readXmmZ x
  let lo := v.toNat % 2 ^ 128
  let hi := (old.toNat >>> 128) <<< 128
  s.setZmm (xmmToZmm x) (BitVec.ofNat 512 (hi ||| lo))

def setXmmZeroUpper (s : FpState) (x : XMM) (v : Vec512) : FpState :=
  s.setZmm (xmmToZmm x) (zeroHi384 v)

def evalAddr (s : FpState) (a : MemAddr) : Word :=
  a.eval { registers := s.gprs, memory := s.mem, xmms := fun _ => 0 }

def loadVec (s : FpState) (addr : Word) (width : Nat) : Except MemoryFault Vec512 :=
  if Memory.rangeAllowed s.mem.readable addr width then
    .ok (BitVec.ofNat 512 (readBytesLE s.mem addr width))
  else
    .error { access := .read, address := addr, bytes := width }

def storeVec (s : FpState) (addr : Word) (width : Nat) (val : Nat) : Except MemoryFault Memory :=
  if Memory.rangeAllowed s.mem.writable addr width then
    .ok (writeBytesLE s.mem addr val width)
  else
    .error { access := .write, address := addr, bytes := width }

end FpState

/-- Faults raised by FP/MXCSR instruction execution (`execFpInstr`). -/
inductive FpFault where
  | memory (fault : MemoryFault)
  /-- `#GP(0)` from `ldmxcsr` when reserved MXCSR bits `[31:16]` are nonzero (Intel SDM `LDMXCSR`). -/
  | reservedMxcsr (val : UInt32)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Mask of architecturally reserved MXCSR bits `[31:16]` (`0xFFFF0000`). -/
def mxcsrReservedMask : UInt32 := 0xFFFF0000

/-- True iff `val` has at least one reserved MXCSR bit `[31:16]` set (`#GP(0)` on `LDMXCSR`). -/
def hasReservedMxcsrBits (val : UInt32) : Bool :=
  (val &&& mxcsrReservedMask) != 0

/-! ## Deterministic Instruction Execution -/

def execFpInstr (sem : FpSemantics) (instr : FpInstr) (s : FpState) :
    Except FpFault FpState :=
  let m := s.mxcsr
  match instr with
  -- SSE2 scalar binary32 (preserves dst[511:32])
  | .addss d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane32Of512 vd 0 (sem.add32 m (lane32Of512 vd 0) (lane32Of512 vs 0))))
  | .subss d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane32Of512 vd 0 (sem.sub32 m (lane32Of512 vd 0) (lane32Of512 vs 0))))
  | .mulss d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane32Of512 vd 0 (sem.mul32 m (lane32Of512 vd 0) (lane32Of512 vs 0))))
  | .divss d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane32Of512 vd 0 (sem.div32 m (lane32Of512 vd 0) (lane32Of512 vs 0))))
  | .sqrtss d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane32Of512 vd 0 (sem.sqrt32 m (lane32Of512 vs 0))))
  -- SSE2 scalar binary64 (preserves dst[511:64])
  | .addsd d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane64Of512 vd 0 (sem.add64 m (lane64Of512 vd 0) (lane64Of512 vs 0))))
  | .subsd d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane64Of512 vd 0 (sem.sub64 m (lane64Of512 vd 0) (lane64Of512 vs 0))))
  | .mulsd d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane64Of512 vd 0 (sem.mul64 m (lane64Of512 vd 0) (lane64Of512 vs 0))))
  | .divsd d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane64Of512 vd 0 (sem.div64 m (lane64Of512 vd 0) (lane64Of512 vs 0))))
  | .sqrtsd d src =>
      let vd := s.readXmmZ d
      let vs := s.readXmmZ src
      .ok (s.setZmm (xmmToZmm d) (setLane64Of512 vd 0 (sem.sqrt64 m (lane64Of512 vs 0))))
  -- SSE2 moves
  | .movssRR d src =>
      .ok (s.setZmm (xmmToZmm d) (setLane32Of512 (s.readXmmZ d) 0 (lane32Of512 (s.readXmmZ src) 0)))
  | .movssLoad d addr => do
      let v ← (s.loadVec (s.evalAddr addr) 4).mapError FpFault.memory
      .ok (s.setXmmKeepUpper d (zeroHi384 v))
  | .movssStore addr src => do
      let mem' ← (s.storeVec (s.evalAddr addr) 4 (lane32Of512 (s.readXmmZ src) 0).toNat).mapError FpFault.memory
      .ok { s with mem := mem' }
  | .movsdRR d src =>
      .ok (s.setZmm (xmmToZmm d) (setLane64Of512 (s.readXmmZ d) 0 (lane64Of512 (s.readXmmZ src) 0)))
  | .movsdLoad d addr => do
      let v ← (s.loadVec (s.evalAddr addr) 8).mapError FpFault.memory
      .ok (s.setXmmKeepUpper d (zeroHi384 v))
  | .movsdStore addr src => do
      let mem' ← (s.storeVec (s.evalAddr addr) 8 (lane64Of512 (s.readXmmZ src) 0).toNat).mapError FpFault.memory
      .ok { s with mem := mem' }
  | .movupsRR d src | .movupdRR d src =>
      .ok (s.setXmmKeepUpper d (s.readXmmZ src))
  | .movupsLoad d addr | .movupdLoad d addr => do
      let v ← (s.loadVec (s.evalAddr addr) 16).mapError FpFault.memory
      .ok (s.setXmmKeepUpper d v)
  | .movupsStore addr src | .movupdStore addr src => do
      let mem' ← (s.storeVec (s.evalAddr addr) 16 ((s.readXmmZ src).toNat % 2 ^ 128)).mapError FpFault.memory
      .ok { s with mem := mem' }
  -- FMA3 (`213`: `dst := src1 * dst + src2`, VEX zeroes upper bits above active width)
  | .vfmadd213ss d s1 s2 =>
      let vd := s.readXmmZ d
      let v1 := s.readXmmZ s1
      let v2 := s.readXmmZ s2
      let res := setLane32Of512 vd 0 (sem.fma32 m (lane32Of512 v1 0) (lane32Of512 vd 0) (lane32Of512 v2 0))
      .ok (s.setXmmZeroUpper d res)
  | .vfmadd213sd d s1 s2 =>
      let vd := s.readXmmZ d
      let v1 := s.readXmmZ s1
      let v2 := s.readXmmZ s2
      let res := setLane64Of512 vd 0 (sem.fma64 m (lane64Of512 v1 0) (lane64Of512 vd 0) (lane64Of512 v2 0))
      .ok (s.setXmmZeroUpper d res)
  | .vfmadd213ps d s1 s2 =>
      let vd := s.readYmmZ d
      let v1 := s.readYmmZ s1
      let v2 := s.readYmmZ s2
      .ok (s.setYmmZ d (vec256InZmmOfLanes32 fun i => sem.fma32 m (lane32Of512 v1 i) (lane32Of512 vd i) (lane32Of512 v2 i)))
  | .vfmadd213pd d s1 s2 =>
      let vd := s.readYmmZ d
      let v1 := s.readYmmZ s1
      let v2 := s.readYmmZ s2
      .ok (s.setYmmZ d (vec256InZmmOfLanes64 fun i => sem.fma64 m (lane64Of512 v1 i) (lane64Of512 vd i) (lane64Of512 v2 i)))
  -- AVX2 256-bit FP
  | .vaddps d s1 s2 =>
      let v1 := s.readYmmZ s1
      let v2 := s.readYmmZ s2
      .ok (s.setYmmZ d (vec256InZmmOfLanes32 fun i => sem.add32 m (lane32Of512 v1 i) (lane32Of512 v2 i)))
  | .vaddpd d s1 s2 =>
      let v1 := s.readYmmZ s1
      let v2 := s.readYmmZ s2
      .ok (s.setYmmZ d (vec256InZmmOfLanes64 fun i => sem.add64 m (lane64Of512 v1 i) (lane64Of512 v2 i)))
  | .vmulps d s1 s2 =>
      let v1 := s.readYmmZ s1
      let v2 := s.readYmmZ s2
      .ok (s.setYmmZ d (vec256InZmmOfLanes32 fun i => sem.mul32 m (lane32Of512 v1 i) (lane32Of512 v2 i)))
  | .vmulpd d s1 s2 =>
      let v1 := s.readYmmZ s1
      let v2 := s.readYmmZ s2
      .ok (s.setYmmZ d (vec256InZmmOfLanes64 fun i => sem.mul64 m (lane64Of512 v1 i) (lane64Of512 v2 i)))
  | .vmovupsRR d src =>
      .ok (s.setYmmZ d (s.readYmmZ src))
  | .vmovupsLoad d addr => do
      let v ← (s.loadVec (s.evalAddr addr) 32).mapError FpFault.memory
      .ok (s.setYmmZ d v)
  | .vmovupsStore addr src => do
      let mem' ← (s.storeVec (s.evalAddr addr) 32 ((s.readYmmZ src).toNat % 2 ^ 256)).mapError FpFault.memory
      .ok { s with mem := mem' }
  -- AVX-512 512-bit FP
  | .vaddps512 d s1 s2 =>
      let v1 := s.readZmm s1
      let v2 := s.readZmm s2
      .ok (s.setZmm d (vec512OfLanes32 fun i => sem.add32 m (lane32Of512 v1 i) (lane32Of512 v2 i)))
  | .vaddpd512 d s1 s2 =>
      let v1 := s.readZmm s1
      let v2 := s.readZmm s2
      .ok (s.setZmm d (vec512OfLanes64 fun i => sem.add64 m (lane64Of512 v1 i) (lane64Of512 v2 i)))
  | .vmulps512 d s1 s2 =>
      let v1 := s.readZmm s1
      let v2 := s.readZmm s2
      .ok (s.setZmm d (vec512OfLanes32 fun i => sem.mul32 m (lane32Of512 v1 i) (lane32Of512 v2 i)))
  | .vmulpd512 d s1 s2 =>
      let v1 := s.readZmm s1
      let v2 := s.readZmm s2
      .ok (s.setZmm d (vec512OfLanes64 fun i => sem.mul64 m (lane64Of512 v1 i) (lane64Of512 v2 i)))
  | .vfmadd213ps512 d s1 s2 =>
      let vd := s.readZmm d
      let v1 := s.readZmm s1
      let v2 := s.readZmm s2
      .ok (s.setZmm d (vec512OfLanes32 fun i => sem.fma32 m (lane32Of512 v1 i) (lane32Of512 vd i) (lane32Of512 v2 i)))
  | .vfmadd213pd512 d s1 s2 =>
      let vd := s.readZmm d
      let v1 := s.readZmm s1
      let v2 := s.readZmm s2
      .ok (s.setZmm d (vec512OfLanes64 fun i => sem.fma64 m (lane64Of512 v1 i) (lane64Of512 vd i) (lane64Of512 v2 i)))
  | .vmovups512Load d addr => do
      let v ← (s.loadVec (s.evalAddr addr) 64).mapError FpFault.memory
      .ok (s.setZmm d v)
  | .vmovups512Store addr src => do
      let mem' ← (s.storeVec (s.evalAddr addr) 64 (s.readZmm src).toNat).mapError FpFault.memory
      .ok { s with mem := mem' }
  -- MXCSR control (Intel SDM LDMXCSR: `#GP(0)` if reserved bits `[31:16]` are nonzero)
  | .ldmxcsr addr => do
      let v ← (s.loadVec (s.evalAddr addr) 4).mapError FpFault.memory
      let val := UInt32.ofNat (v.toNat % 2 ^ 32)
      if hasReservedMxcsrBits val then
        .error (.reservedMxcsr val)
      else
        .ok { s with mxcsr := val }
  | .stmxcsr addr => do
      let mem' ← (s.storeVec (s.evalAddr addr) 4 s.mxcsr.toNat).mapError FpFault.memory
      .ok { s with mem := mem' }

/-- `execFpInstr .ldmxcsr` raises `.reservedMxcsr` (`#GP(0)`) whenever reserved bits `[31:16]`
of the loaded 32-bit MXCSR word are nonzero. -/
theorem execFpInstr_ldmxcsr_reserved_fault (sem : FpSemantics) (addr : MemAddr) (s : FpState)
    {v : Vec512}
    (hload : s.loadVec (s.evalAddr addr) 4 = .ok v)
    (hres : hasReservedMxcsrBits (UInt32.ofNat (v.toNat % 2 ^ 32)) = true) :
    execFpInstr sem (.ldmxcsr addr) s = .error (.reservedMxcsr (UInt32.ofNat (v.toNat % 2 ^ 32))) := by
  simp [execFpInstr, hload, hres, Except.mapError, bind, Except.bind]

/-- `execFpInstr .ldmxcsr` loads `val` into `mxcsr` when readable and reserved bits `[31:16]` are zero. -/
theorem execFpInstr_ldmxcsr_valid (sem : FpSemantics) (addr : MemAddr) (s : FpState)
    {v : Vec512}
    (hload : s.loadVec (s.evalAddr addr) 4 = .ok v)
    (hvalid : hasReservedMxcsrBits (UInt32.ofNat (v.toNat % 2 ^ 32)) = false) :
    execFpInstr sem (.ldmxcsr addr) s = .ok { s with mxcsr := UInt32.ofNat (v.toNat % 2 ^ 32) } := by
  simp [execFpInstr, hload, hvalid, Except.mapError, bind, Except.bind]

/-- Executing any `FpInstr` is purely deterministic. -/
theorem execFpInstr_deterministic (sem : FpSemantics) (instr : FpInstr) (s : FpState)
    {s₁ s₂ : FpState}
    (h₁ : execFpInstr sem instr s = .ok s₁) (h₂ : execFpInstr sem instr s = .ok s₂) :
    s₁ = s₂ := by
  rw [h₁] at h₂
  exact Except.ok.inj h₂

/-- Executing any `FpInstr` preserves all GPRs and memory permissions. -/
theorem execFpInstr_preserves_gprs_perms (sem : FpSemantics) (instr : FpInstr) (s s' : FpState)
    (h : execFpInstr sem instr s = .ok s') :
    s'.gprs = s.gprs ∧ s'.mem.readable = s.mem.readable ∧ s'.mem.writable = s.mem.writable := by
  have hwrite : ∀ (mem : Memory) (addr : Word) (val width : Nat),
      (writeBytesLE mem addr val width).readable = mem.readable ∧
      (writeBytesLE mem addr val width).writable = mem.writable := by
    intro mem addr val width
    induction width with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => exact ih
  have hstore : ∀ (addr : Word) (width val : Nat) (mem' : Memory),
      (s.storeVec addr width val).mapError FpFault.memory = .ok mem' →
      mem'.readable = s.mem.readable ∧ mem'.writable = s.mem.writable := by
    intro addr width val mem' hs
    unfold FpState.storeVec at hs
    split at hs
    · simp [Except.mapError] at hs; cases hs; exact hwrite s.mem addr val width
    · simp [Except.mapError] at hs
  cases instr <;> simp only [execFpInstr, bind, Except.bind] at h
  case ldmxcsr addr =>
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl⟩
  all_goals try (cases h; exact ⟨rfl, rfl, rfl⟩)
  all_goals try (
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩)
  all_goals try (
    split at h
    · cases h
    · next m' hs => cases h; exact ⟨rfl, hstore _ _ _ m' hs⟩)

/-- Executing any non-`ldmxcsr` `FpInstr` preserves `mxcsr`. -/
theorem execFpInstr_preserves_mxcsr (sem : FpSemantics) (instr : FpInstr) (s s' : FpState)
    (hne : ∀ addr, instr ≠ .ldmxcsr addr)
    (h : execFpInstr sem instr s = .ok s') :
    s'.mxcsr = s.mxcsr := by
  cases instr <;> simp only [execFpInstr, bind, Except.bind] at h
  case ldmxcsr a => exact absurd rfl (hne a)
  all_goals try (cases h; rfl)
  all_goals try (
    split at h
    · cases h
    · cases h; rfl)

end IxCC.X86.Fp
