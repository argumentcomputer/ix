import IxCC.Ring0.Proof.UpperHalf

/-!
# Ring-0 Upper-Half Canonical Layout, Fuel Metering & Strict RW Confinement Tests

Exercises:
1. Canonical Linux x86-64 upper-half layout (`0xFFFF800000000000+`, high-16-bit
   `0xFFFF` sign extension) and exhaustive negative controls (lower-half,
   non-canonical hole, `2^64` wraparound across `.text`/`.rodata`/heap/stack,
   W^X overlap, return-in-text).
2. Deterministic `.fuel` termination on live `X86.ByteEval` infinite loops
   (`jmp self` and `add rax, 1; jmp loop`) loaded at upper-half `0xFFFFFFFFC0000000`.
3. All five `Ring0FuelOutcome`s (`.ok`, `.fuel`, `.heap`, `.stack`, `.cancelled`)
   live on upper-half `ByteEval`, including out-of-region read trap (peer SIP
   secret), W^X write traps (`.rodata`, `.text`, kernel table), and stack guard
   overflow trap (`.stack`).
4. Live read non-interference check confirming peer SIP and kernel secrets
   cannot influence execution.
5. Exact `#guard_msgs in #print axioms` fences on the main theorems.
-/

set_option autoImplicit false

namespace IxCCTests.Ring0.UpperHalf

open IxCC.Ring0
open IxCC.X86 (Word Memory Core)

/-! ## 1. Canonical Upper-Half Layout & Negative Controls -/

def testRegion (textSize rodataSize : Nat := 0x1000) : SipRegion :=
  upperHalfRegion_default (fun _ => 0) textSize rodataSize

#guard checkUpperCanonical (testRegion 0x1000 0x1000) == true
#guard isUpperCanonical (testRegion).driver.base == true
#guard isUpperCanonical (testRegion).rodataBase == true
#guard isUpperCanonical (testRegion).driver.region == true
#guard isUpperCanonical (testRegion).driver.sp == true
#guard isUpperCanonical (testRegion).driver.ret == true
#guard ((testRegion).driver.base >>> 48) == 0xFFFF
#guard ((testRegion).driver.base >>> 47) == 0x1FFFF
#guard ((testRegion).driver.region >>> 48) == 0xFFFF
#guard ((testRegion).driver.region >>> 47) == 0x1FFFF

-- Negative control: lower-half `.text` base rejected
#guard checkUpperCanonical
  { testRegion with driver := { (testRegion).driver with base := 0x00100000 } } == false

-- Negative control: non-canonical address hole rejected
#guard checkUpperCanonical
  { testRegion with driver := { (testRegion).driver with region := 0x0001000000000000 } } == false

-- Negative control: `2^64` wraparound on `.text` rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with base := 0xFFFFFFFFFFFFFFF0 }
    textSize := 32 } == false

-- Negative control: `2^64` wraparound on `.rodata` rejected
#guard checkUpperCanonical
  { testRegion with rodataBase := 0xFFFFFFFFFFFFFFF0, rodataSize := 32 } == false

-- Negative control: `2^64` wraparound on heap `region` rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with region := 0xFFFFFFFFFFFFF000, size := 0x2000 } } == false

-- Negative control: `2^64` wraparound on stack return slot rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with sp := 0xFFFFFFFFFFFFFFF9 } } == false

-- Negative control: W^X overlap (`.text` overlapping heap `region`) rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with base := (testRegion).driver.region } } == false

-- Negative control: W^X overlap (`.rodata` overlapping heap `region`) rejected
#guard checkUpperCanonical
  { testRegion with rodataBase := (testRegion).driver.region } == false

-- Negative control: W^X overlap (`.text` overlapping stack) rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with base := (testRegion).driver.sp - 0x100 } } == false

-- Negative control: `.text` overlapping `.rodata` rejected
#guard checkUpperCanonical
  { testRegion with rodataBase := (testRegion).driver.base } == false

-- Negative control: return address `ret` inside `.text` rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with ret := (testRegion).driver.base + 4 } } == false

-- Negative control: misaligned heap `region` rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with region := 0xFFFF888000000004 } } == false

-- Negative control: misaligned `sp` (`sp % 16 ≠ 8`) rejected
#guard checkUpperCanonical
  { testRegion with
    driver := { (testRegion).driver with sp := 0xFFFF888010000000 } } == false

/-! ## 2. Live `ByteEval` Upper-Half Infinite Loop & Deterministic `.fuel` Termination -/

/-- `jmp rel8 (-2)` (`EB FE`): tight 2-byte infinite loop at upper-half `0xFFFFFFFFC0000000`. -/
def jmpSelfBytes : ByteArray := ByteArray.mk #[0xEB, 0xFE]

/-- `add rax, 1` (`48 83 C0 01`); `jmp rel8 (-6)` (`EB FA`): 6-byte counting loop. -/
def countLoopBytes : ByteArray := ByteArray.mk #[0x48, 0x83, 0xC0, 0x01, 0xEB, 0xFA]

def peerSecretAddr : Word := 0xFFFF888020000000
def kernelTableAddr : Word := 0xFFFF888030000000

def seededBytes (peerSecret kernelByte rodataByte : UInt8) : Word → UInt8 := fun a =>
  if a == peerSecretAddr then peerSecret
  else if a == kernelTableAddr then kernelByte
  else if a == (testRegion).rodataBase then rodataByte
  else 0

-- Tight `jmp self` terminates deterministically with `.fuel` in exact fuel budget (0, 5, 7)
#guard
  let R := testRegion jmpSelfBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered jmpSelfBytes R R.driver.ret (fun _ => false) 0 s0
  res.outcome == .fuel && res.fuelRemaining == 0 && res.meteredEdges == 0 && res.stepsExecuted == 0

#guard
  let R := testRegion jmpSelfBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered jmpSelfBytes R R.driver.ret (fun _ => false) 7 s0
  res.outcome == .fuel && res.fuelRemaining == 0 && res.meteredEdges == 7 &&
  res.stepsExecuted == 7 &&
  res.final.core.memory.bytes peerSecretAddr == 0xAA &&
  res.final.core.memory.bytes kernelTableAddr == 0x55

-- Counting loop `add rax, 1; jmp -6` spends exact fuel budget `7` back-edges (`rax == 8`, 15 steps)
#guard
  let R := testRegion countLoopBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered countLoopBytes R R.driver.ret (fun _ => false) 7 s0
  res.outcome == .fuel && res.fuelRemaining == 0 && res.meteredEdges == 7 &&
  res.stepsExecuted == 15 && res.final.core.readReg .rax == 8 &&
  res.final.core.memory.bytes peerSecretAddr == 0xAA &&
  res.final.core.memory.bytes kernelTableAddr == 0x55

-- Cooperative cancellation (`.cancelled`) stops loop deterministically at step 4
#guard
  let R := testRegion countLoopBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered countLoopBytes R R.driver.ret (fun idx => idx == 4) 100 s0
  res.outcome == .cancelled && res.stepsExecuted == 4 && res.final.core.readReg .rax == 2

/-! ## 3. Live `.ok`, Read Non-Interference, Out-of-Region Read/Write Traps & `.stack` Guard -/

/-- `mov rax, [rsi]` (`48 8B 06`); `mov [rdi], rax` (`48 89 07`); `ret` (`C3`). -/
def loadStoreRetBytes : ByteArray := ByteArray.mk #[0x48, 0x8B, 0x06, 0x48, 0x89, 0x07, 0xC3]

/-- `mov [rsi], rax` (`48 89 06`); `ret` (`C3`). -/
def storeOnlyRetBytes : ByteArray := ByteArray.mk #[0x48, 0x89, 0x06, 0xC3]

/-- `push rax` (`50`); `ret` (`C3`). -/
def pushRetBytes : ByteArray := ByteArray.mk #[0x50, 0xC3]

-- Positive `.ok` run: reads `.rodata` (0x2A), writes heap `region`, returns to upper-half `ret`,
-- AND satisfies live read non-interference when peer SIP secret + kernel table bytes change!
#guard
  let R := testRegion loadStoreRetBytes.size 0x1000
  let b1 := seededBytes 0xAA 0x55 0x2A
  let b2 := seededBytes 0xDE 0xAD 0x2A
  let s1 := R.initState R.driver.base [R.rodataBase] b1
  let s2 := R.initState R.driver.base [R.rodataBase] b2
  let r1 := runFuelMetered loadStoreRetBytes R R.driver.ret (fun _ => false) 10 s1
  let r2 := runFuelMetered loadStoreRetBytes R R.driver.ret (fun _ => false) 10 s2
  r1.outcome == .ok && r2.outcome == .ok &&
  r1.final.rip == R.driver.ret &&
  r1.final.core.readReg .rax == 0x2A &&
  r2.final.core.readReg .rax == 0x2A &&
  r1.final.core.memory.bytes R.driver.region == 0x2A &&
  r2.final.core.memory.bytes R.driver.region == 0x2A &&
  r1.trace.map StepRecord.obs == r2.trace.map StepRecord.obs &&
  r1.final.core.memory.bytes peerSecretAddr == 0xAA &&
  r2.final.core.memory.bytes peerSecretAddr == 0xDE &&
  r1.final.core.memory.bytes kernelTableAddr == 0x55 &&
  r2.final.core.memory.bytes kernelTableAddr == 0xAD

-- Negative control: out-of-region READ of peer SIP secret traps with `.heap` (zero leakage)
#guard
  let R := testRegion loadStoreRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [peerSecretAddr] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered loadStoreRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .read, address := peerSecretAddr, bytes := 8 }) &&
  res.trace.isEmpty &&
  res.final.core.readReg .rax == 0

-- Negative control: W^X out-of-region WRITE to `.rodata` traps with `.heap`, `.rodata` preserved
#guard
  let R := testRegion storeOnlyRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [R.rodataBase] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered storeOnlyRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .write, address := R.rodataBase, bytes := 8 }) &&
  res.trace.isEmpty &&
  res.final.core.memory.bytes R.rodataBase == 0x2A

-- Negative control: W^X out-of-region WRITE to `.text` traps with `.heap`
#guard
  let R := testRegion storeOnlyRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [R.driver.base] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered storeOnlyRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .write, address := R.driver.base, bytes := 8 }) &&
  res.trace.isEmpty

-- Negative control: out-of-region WRITE to kernel table traps with `.heap`, kernel byte preserved
#guard
  let R := testRegion storeOnlyRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [kernelTableAddr] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered storeOnlyRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .write, address := kernelTableAddr, bytes := 8 }) &&
  res.trace.isEmpty &&
  res.final.core.memory.bytes kernelTableAddr == 0x55

-- Negative control: stack guard overflow (`push rax` at `stackLow`) traps with `.stack`
#guard
  let R := testRegion pushRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let guardSp : Word := UInt64.ofNat R.stackLowNat
  let sAtBottom : IxCC.X86.ByteEval.State :=
    { s0 with core := s0.core.setReg .rsp guardSp }
  let res := runFuelMetered pushRetBytes R R.driver.ret (fun _ => false) 10 sAtBottom
  res.outcome == .stack &&
  res.fault == some (.memory { access := .write, address := guardSp - 8, bytes := 8 }) &&
  res.trace.isEmpty

/-! ## 4. Exact Axiom Fences -/

/-- info: 'IxCC.Ring0.checkUpperCanonical_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Ring0.checkUpperCanonical_iff

/-- info: 'IxCC.Ring0.exists_upperCanonicalOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Ring0.exists_upperCanonicalOk

/-- info: 'IxCC.Ring0.fuelMetered_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Ring0.fuelMetered_terminates

/-- info: 'IxCC.Ring0.admittedRing0Sip_rw_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Ring0.admittedRing0Sip_rw_frame

/-- info: 'IxCC.Ring0.op_rows_no_privileged_opcode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Ring0.op_rows_no_privileged_opcode

/-- info: 'IxCC.Ring0.op_rows_direct_control_and_unprivileged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Ring0.op_rows_direct_control_and_unprivileged

end IxCCTests.Ring0.UpperHalf
