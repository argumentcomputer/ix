import IxCC.Ring0.Proof.UpperHalf
import IxCCTests.GuardRunner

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

set_option compiler.extract_closed false

namespace IxCCTests.Ring0.UpperHalf

open IxCC.Ring0
open IxCC.X86 (Word Memory Core)

/-! ## 1. Canonical Upper-Half Layout & Negative Controls -/

def testRegion (textSize rodataSize : Nat := 0x1000) : SipRegion :=
  upperHalfRegion_default (fun _ => 0) textSize rodataSize

private def _guard_1 (_ : Unit) : Bool :=
  checkUpperCanonical (testRegion 0x1000 0x1000) == true
private def _guard_2 (_ : Unit) : Bool :=
  isUpperCanonical (testRegion).driver.base == true
private def _guard_3 (_ : Unit) : Bool :=
  isUpperCanonical (testRegion).rodataBase == true
private def _guard_4 (_ : Unit) : Bool :=
  isUpperCanonical (testRegion).driver.region == true
private def _guard_5 (_ : Unit) : Bool :=
  isUpperCanonical (testRegion).driver.sp == true
private def _guard_6 (_ : Unit) : Bool :=
  isUpperCanonical (testRegion).driver.ret == true
private def _guard_7 (_ : Unit) : Bool :=
  ((testRegion).driver.base >>> 48) == 0xFFFF
private def _guard_8 (_ : Unit) : Bool :=
  ((testRegion).driver.base >>> 47) == 0x1FFFF
private def _guard_9 (_ : Unit) : Bool :=
  ((testRegion).driver.region >>> 48) == 0xFFFF
private def _guard_10 (_ : Unit) : Bool :=
  ((testRegion).driver.region >>> 47) == 0x1FFFF

-- Negative control: lower-half `.text` base rejected
private def _guard_11 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with driver := { (testRegion).driver with base := 0x00100000 } } == false

-- Negative control: non-canonical address hole rejected
private def _guard_12 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with driver := { (testRegion).driver with region := 0x0001000000000000 } } == false

-- Negative control: `2^64` wraparound on `.text` rejected
private def _guard_13 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with base := 0xFFFFFFFFFFFFFFF0 }
      textSize := 32 } == false

-- Negative control: `2^64` wraparound on `.rodata` rejected
private def _guard_14 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with rodataBase := 0xFFFFFFFFFFFFFFF0, rodataSize := 32 } == false

-- Negative control: `2^64` wraparound on heap `region` rejected
private def _guard_15 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with region := 0xFFFFFFFFFFFFF000, size := 0x2000 } } == false

-- Negative control: `2^64` wraparound on stack return slot rejected
private def _guard_16 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with sp := 0xFFFFFFFFFFFFFFF9 } } == false

-- Negative control: W^X overlap (`.text` overlapping heap `region`) rejected
private def _guard_17 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with base := (testRegion).driver.region } } == false

-- Negative control: W^X overlap (`.rodata` overlapping heap `region`) rejected
private def _guard_18 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with rodataBase := (testRegion).driver.region } == false

-- Negative control: W^X overlap (`.text` overlapping stack) rejected
private def _guard_19 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with base := (testRegion).driver.sp - 0x100 } } == false

-- Negative control: `.text` overlapping `.rodata` rejected
private def _guard_20 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with rodataBase := (testRegion).driver.base } == false

-- Negative control: return address `ret` inside `.text` rejected
private def _guard_21 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with ret := (testRegion).driver.base + 4 } } == false

-- Negative control: misaligned heap `region` rejected
private def _guard_22 (_ : Unit) : Bool :=
  checkUpperCanonical
    { testRegion with
      driver := { (testRegion).driver with region := 0xFFFF888000000004 } } == false

-- Negative control: misaligned `sp` (`sp % 16 ≠ 8`) rejected
private def _guard_23 (_ : Unit) : Bool :=
  checkUpperCanonical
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
private def _guard_24 (_ : Unit) : Bool :=
  let R := testRegion jmpSelfBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered jmpSelfBytes R R.driver.ret (fun _ => false) 0 s0
  res.outcome == .fuel && res.fuelRemaining == 0 && res.meteredEdges == 0 && res.stepsExecuted == 0

private def _guard_25 (_ : Unit) : Bool :=
  let R := testRegion jmpSelfBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered jmpSelfBytes R R.driver.ret (fun _ => false) 7 s0
  res.outcome == .fuel && res.fuelRemaining == 0 && res.meteredEdges == 7 &&
  res.stepsExecuted == 7 &&
  res.final.core.memory.bytes peerSecretAddr == 0xAA &&
  res.final.core.memory.bytes kernelTableAddr == 0x55

-- Counting loop `add rax, 1; jmp -6` spends exact fuel budget `7` back-edges (`rax == 8`, 15 steps)
private def _guard_26 (_ : Unit) : Bool :=
  let R := testRegion countLoopBytes.size 0x1000
  let s0 := R.initState R.driver.base [] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered countLoopBytes R R.driver.ret (fun _ => false) 7 s0
  res.outcome == .fuel && res.fuelRemaining == 0 && res.meteredEdges == 7 &&
  res.stepsExecuted == 15 && res.final.core.readReg .rax == 8 &&
  res.final.core.memory.bytes peerSecretAddr == 0xAA &&
  res.final.core.memory.bytes kernelTableAddr == 0x55

-- Cooperative cancellation (`.cancelled`) stops loop deterministically at step 4
private def _guard_27 (_ : Unit) : Bool :=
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
private def _guard_28 (_ : Unit) : Bool :=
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
private def _guard_29 (_ : Unit) : Bool :=
  let R := testRegion loadStoreRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [peerSecretAddr] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered loadStoreRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .read, address := peerSecretAddr, bytes := 8 }) &&
  res.trace.isEmpty &&
  res.final.core.readReg .rax == 0

-- Negative control: W^X out-of-region WRITE to `.rodata` traps with `.heap`, `.rodata` preserved
private def _guard_30 (_ : Unit) : Bool :=
  let R := testRegion storeOnlyRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [R.rodataBase] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered storeOnlyRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .write, address := R.rodataBase, bytes := 8 }) &&
  res.trace.isEmpty &&
  res.final.core.memory.bytes R.rodataBase == 0x2A

-- Negative control: W^X out-of-region WRITE to `.text` traps with `.heap`
private def _guard_31 (_ : Unit) : Bool :=
  let R := testRegion storeOnlyRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [R.driver.base] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered storeOnlyRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .write, address := R.driver.base, bytes := 8 }) &&
  res.trace.isEmpty

-- Negative control: out-of-region WRITE to kernel table traps with `.heap`, kernel byte preserved
private def _guard_32 (_ : Unit) : Bool :=
  let R := testRegion storeOnlyRetBytes.size 0x1000
  let s0 := R.initState R.driver.base [kernelTableAddr] (seededBytes 0xAA 0x55 0x2A)
  let res := runFuelMetered storeOnlyRetBytes R R.driver.ret (fun _ => false) 10 s0
  res.outcome == .heap &&
  res.fault == some (.memory { access := .write, address := kernelTableAddr, bytes := 8 }) &&
  res.trace.isEmpty &&
  res.final.core.memory.bytes kernelTableAddr == 0x55

-- Negative control: stack guard overflow (`push rax` at `stackLow`) traps with `.stack`
private def _guard_33 (_ : Unit) : Bool :=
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


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Ring0.UpperHalfTests"
  r.check "L34" (_guard_1 ())
  r.check "L35" (_guard_2 ())
  r.check "L36" (_guard_3 ())
  r.check "L37" (_guard_4 ())
  r.check "L38" (_guard_5 ())
  r.check "L39" (_guard_6 ())
  r.check "L40" (_guard_7 ())
  r.check "L41" (_guard_8 ())
  r.check "L42" (_guard_9 ())
  r.check "L43" (_guard_10 ())
  r.check "L46" (_guard_11 ())
  r.check "L50" (_guard_12 ())
  r.check "L54" (_guard_13 ())
  r.check "L60" (_guard_14 ())
  r.check "L64" (_guard_15 ())
  r.check "L69" (_guard_16 ())
  r.check "L74" (_guard_17 ())
  r.check "L79" (_guard_18 ())
  r.check "L83" (_guard_19 ())
  r.check "L88" (_guard_20 ())
  r.check "L92" (_guard_21 ())
  r.check "L97" (_guard_22 ())
  r.check "L102" (_guard_23 ())
  r.check "L124" (_guard_24 ())
  r.check "L130" (_guard_25 ())
  r.check "L140" (_guard_26 ())
  r.check "L150" (_guard_27 ())
  r.check "L169" (_guard_28 ())
  r.check "L190" (_guard_29 ())
  r.check "L200" (_guard_30 ())
  r.check "L210" (_guard_31 ())
  r.check "L219" (_guard_32 ())
  r.check "L229" (_guard_33 ())
  r.finish

end IxCCTests.Ring0.UpperHalf
