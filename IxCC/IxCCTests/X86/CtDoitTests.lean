import IxCC.Secret
import IxCC.X86.Ct.Zeroize
import IxCC.X86.Ct.HwControl

/-!
# Tests & Axiom Fences for `Secret α`, Exit-Path Zeroization, & Hardware `DOIT` (`U1.10`–`U1.12`)

Covers:
1. **`IxCC/Secret.lean` (`U1.10`)**:
   - `Secret.mk`, `Secret.declassify`, `Secret.declassifyWith`, `Secret.map`, `Secret.zipWith`,
   - `ctSelect`, `ctSelect64`/`32`/`8`, `ctSwap`, `ctSwap64`,
   - `SecretBuf n` (`ofFn`, `get`, `set`, `ctSelectBuf`, `ctEq`), non-elidable `ctZeroize`.
2. **`IxCC/X86/Ct/Zeroize.lean` (`U1.11`)**:
   - Positive zeroized crypto exit paths PASS `checkExitZeroize` (+ concrete `ByteEval`
     verification that every secret-tainted GPR, XMM, and stack spill byte is `0` at `returnRip`),
   - Negative skipped-spill-zeroization, partial-spill-zeroization, skipped-GPR-zeroization,
     partial-GPR-zeroization, skipped-XMM-zeroization, pushed-secret-remanence, and
     one-branch-unzeroed exit paths REFUSED with exact `ZeroViolationKind` witnesses!
3. **`IxCC/X86/Ct/HwControl.lean` (`U1.12`)**:
   - `isDataIndependentTiming` positive/negative whitelist checks + `isDataIndependentTimingOp`
     + `programAllDit`,
   - `HwTimingControl.runStartupProbe` positive/fail-closed checks for x86-64 (`CPUID(7,0).EDX[29]`
     + `IA32_ARCH_CAPABILITIES[24]` + `IA32_UARCH_MISC_CTL[0]`), AArch64 (`PSTATE.DIT`), and
     RISC-V 64 (`Zkt`).
4. **Axiom Fences**:
   - `#guard_msgs in #print axioms` verifying standard axioms only across all key theorems.
-/

namespace IxCCTests.X86.CtDoitTests

open IxCC IxCC.X86 IxCC.X86.Ct

/-! ## Section 1: `Secret α`, `ctSelect`, `ctSwap`, `SecretBuf n`, `ctZeroize` (`U1.10`) -/

#guard (Secret.mk (42 : UInt64)).declassify == 42
#guard (Secret.mk (0xdeadbeef : UInt64)).declassifyWith "test-audit" == 0xdeadbeef
#guard ((Secret.mk (10 : UInt64)).map (· + 5)).declassify == 15
#guard (Secret.zipWith (· ^^^ ·) (Secret.mk (0xf0 : UInt8)) (Secret.mk (0x0f : UInt8))).declassify == 0xff

#guard (ctSelect (Secret.mk true) (Secret.mk (0xaaaa : UInt64)) (Secret.mk (0xbbbb : UInt64))).declassify == 0xaaaa
#guard (ctSelect (Secret.mk false) (Secret.mk (0xaaaa : UInt64)) (Secret.mk (0xbbbb : UInt64))).declassify == 0xbbbb

#guard (ctSelect64 (Secret.mk true) (Secret.mk 0x1122334455667788) (Secret.mk 0x99aabbccddeeff00)).declassify == 0x1122334455667788
#guard (ctSelect64 (Secret.mk false) (Secret.mk 0x1122334455667788) (Secret.mk 0x99aabbccddeeff00)).declassify == 0x99aabbccddeeff00
#guard (ctSelect32 (Secret.mk true) (Secret.mk 0x12345678) (Secret.mk 0x87654321)).declassify == 0x12345678
#guard (ctSelect32 (Secret.mk false) (Secret.mk 0x12345678) (Secret.mk 0x87654321)).declassify == 0x87654321
#guard (ctSelect8 (Secret.mk true) (Secret.mk 0xaa) (Secret.mk 0x55)).declassify == 0xaa
#guard (ctSelect8 (Secret.mk false) (Secret.mk 0xaa) (Secret.mk 0x55)).declassify == 0x55

#guard
  let (x, y) := ctSwap (Secret.mk true) (Secret.mk (1 : UInt64)) (Secret.mk (2 : UInt64))
  x.declassify == 2 && y.declassify == 1

#guard
  let (x, y) := ctSwap (Secret.mk false) (Secret.mk (1 : UInt64)) (Secret.mk (2 : UInt64))
  x.declassify == 1 && y.declassify == 2

#guard
  let (x, y) := ctSwap64 (Secret.mk true) (Secret.mk 0x1111) (Secret.mk 0x2222)
  let (x', y') := ctSwap64 (Secret.mk true) x y
  x.declassify == 0x2222 && y.declassify == 0x1111 && x'.declassify == 0x1111 && y'.declassify == 0x2222

private def keyA : SecretBuf 32 :=
  SecretBuf.ofFn fun i => Secret.mk (UInt8.ofNat (i.val * 7 + 3))

private def keyB : SecretBuf 32 :=
  SecretBuf.ofFn fun i => Secret.mk (UInt8.ofNat (i.val * 13 + 9))

#guard keyA.size == 32
#guard (SecretBuf.ctEq keyA keyA).declassify == true
#guard (SecretBuf.ctEq keyA keyB).declassify == false
#guard (SecretBuf.ctEq keyA (keyA.set ⟨31, by decide⟩ (Secret.mk 0xff))).declassify == false
#guard (SecretBuf.ctEq (SecretBuf.ctSelectBuf (Secret.mk true) keyA keyB) keyA).declassify == true
#guard (SecretBuf.ctEq (SecretBuf.ctSelectBuf (Secret.mk false) keyA keyB) keyB).declassify == true

#guard
  let clearedA := ctZeroize keyA
  let clearedB := ctZeroize keyB
  (SecretBuf.ctEq clearedA (SecretBuf.zero 32)).declassify &&
  (SecretBuf.ctEq clearedA clearedB).declassify &&
  clearedA.declassifyBytes.all (· == 0)

#guard (Secret.ctZeroizeWord (Secret.mk 0xdeadbeefcafebabe)).declassify == 0

-- Redacting `Repr` prevents secret values from leaking through formatting
#guard reprStr (Secret.mk (0xdeadbeef : UInt64)) == "Secret.<redacted>"
#guard reprStr keyA == "SecretBuf(32).<redacted>"

/-! ## Section 2: Exit-Path Zeroization Verifier (`U1.11` `Zeroize.lean`) -/

private def textBase : Word := 0x400000
private def returnRip : Word := 0xdeadbeef0000
private def stackTop : Word := 0x7fff0000

private def mkState (entryOff : Nat) (regInit : GPR → Word)
    (xmmInit : XMM → Vec128 := fun _ => 0)
    (memInit : Memory := Memory.flat)
    (roReturnSlot : Bool := true) : ByteEval.State :=
  let m0 := memInit.write64 stackTop returnRip
  let m :=
    if roReturnSlot then
      { m0 with writable := fun a =>
          if inByteRange stackTop 8 a then false else m0.writable a }
    else m0
  { core := { registers := fun r => if r == .rsp then stackTop else regInit r
              memory := m
              xmms := xmmInit }
    rip := textBase + UInt64.ofNat entryOff
    flags := {} }

private def compileProg (prog : Program) : Option (Encode.Output × Nat) := do
  match prog.check with
  | .error _ => none
  | .ok checked =>
      match Encode.encode checked with
      | .error _ => none
      | .ok out =>
          let entryOff := out.blockOffsets[prog.entry.toNat]?.getD 0
          some (out, entryOff)

private def runToReturn (text : ByteArray) : Nat → ByteEval.State → Option ByteEval.State
  | 0, _ => none
  | fuel + 1, st =>
      if st.rip == returnRip then some st
      else
        match ByteEval.step text textBase st with
        | .error _ => none
        | .ok next => runToReturn text fuel next

private def mkZeroPolicy (secretGprs : List GPR) (secretXmms : List XMM := [])
    (allowedOutGprs : List GPR := []) : ZeroPolicy :=
  { base :=
      { gpr := fun r => if secretGprs.contains r then .secret else .pub
        xmm := fun x => if secretXmms.contains x then .secret else .pub
        flag := fun _ => .pub
        memDefault := .secret
        roMem := .pub }
    allowedSecretOutGprs := allowedOutGprs
    allowedSecretOutXmms := [] }

private def xorZero32 (r : GPR) : Instr :=
  .op { mn := .xor, w := .w32, form := .MR } [.reg r, .reg r]

private def subZero64 (r : GPR) : Instr :=
  .op { mn := .sub, w := .w64, form := .MR } [.reg r, .reg r]

private def pxorZero (x : XMM) : Instr :=
  .op Op.pxorRR [.xmm x, .xmm x]

private def storeZero64 (addr : MemAddr) : Instr :=
  .op { mn := .mov, w := .w64, form := .MI } [.mem addr, .imm 0]

private def storeZero32 (addr : MemAddr) : Instr :=
  .op { mn := .mov, w := .w32, form := .MI } [.mem addr, .imm 0]

/-! ### Positive 1: Zeroized ARX Crypto Kernel (All Scratch & Input GPRs Cleared) -/

private def posZeroizedArx : Program :=
  let rol32 (r : GPR) (k : UInt8) : Instr :=
    .op { mn := .rol, w := .w32, form := .MI } [.reg r, .imm (signExtend8 k)]
  let outSlot : MemAddr := { base := some .r9, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        -- Mix secret (rdi, rsi) using scratch r8, store result to caller buffer [r9], zeroize all
        .mov .w32 .r8 (.reg .rdi),
        .alu .add .w32 .r8 (.reg .rsi),
        .alu .xor .w32 .rsi (.reg .r8),
        rol32 .rsi 16,
        .store .w32 outSlot .r8,
        -- Explicit exit-path zeroization of all secret-tainted GPRs
        xorZero32 .rdi,
        subZero64 .rsi,
        .mov .w32 .r8 (.imm 0),
        -- Public status return code 0 in rax
        xorZero32 .rax
      ]
      terminator := .ret
    }] }

private def testPosZeroizedArx : Bool :=
  match compileProg posZeroizedArx with
  | none => false
  | some (out, entryOff) =>
      let pol0 := mkZeroPolicy [.rdi, .rsi]
      let pol : ZeroPolicy := { pol0 with base := { pol0.base with disjointBuffers := [⟨.r9, 4⟩] } }
      let okCt := ctCheck out.text textBase entryOff pol.base
      let okZero := checkExitZeroize out.text textBase entryOff pol
      let st0 := mkState entryOff (fun | .rdi => 0x11223344 | .rsi => 0x55667788 | .r9 => 0x500000 | _ => 0)
      let okConcrete := match runToReturn out.text 64 st0 with
        | none => false
        | some fin =>
            fin.core.readReg .rdi == 0 &&
            fin.core.readReg .rsi == 0 &&
            fin.core.readReg .r8 == 0 &&
            fin.core.readReg .rax == 0
      okCt && okZero && okConcrete

#guard testPosZeroizedArx == true

/-! ### Positive 2: Zeroized Frame + Stack Spill (GPR & XMM) + AES-NI -/

private def posZeroizedSpillXmm : Program :=
  let spillGpr : MemAddr := { base := some .rbp, displacement := (0 - (8 : Word)).toUInt32 }
  let spillXmm : MemAddr := { base := some .rbp, displacement := (0 - (24 : Word)).toUInt32 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .push .rbp,
        .mov .w64 .rbp (.reg .rsp),
        .allocFrame ⟨2⟩,
        -- Spill secret GPR rdi to [rbp - 8] and copy into r8
        .store .w64 spillGpr .rdi,
        .load .w64 .r8 spillGpr,
        -- Mix secret xmm0 with xmm1 via AESENC and spill xmm0 to [rbp - 24]
        .op Op.aesencRR [.xmm .xmm0, .xmm .xmm1],
        .op Op.movdquStore [.mem spillXmm, .xmm .xmm0],
        -- Explicit zeroization of GPRs, XMMs, and BOTH stack spill slots
        xorZero32 .rdi,
        xorZero32 .r8,
        pxorZero .xmm0,
        .op Op.movdqaRR [.xmm .xmm1, .xmm .xmm0],
        storeZero64 spillGpr,
        .op Op.movdquStore [.mem spillXmm, .xmm .xmm0],
        -- Epilogue
        .freeFrame ⟨2⟩,
        .pop .rbp
      ]
      terminator := .ret
    }] }

private def testPosZeroizedSpillXmm : Bool :=
  match compileProg posZeroizedSpillXmm with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi] (secretXmms := [.xmm0, .xmm1])
      let okCt := ctCheck out.text textBase entryOff pol.base
      let okZero := checkExitZeroize out.text textBase entryOff pol
      let st0 := mkState entryOff
        (fun | .rdi => 0xcafebabedeadbeef | _ => 0)
        (xmmInit := fun | .xmm0 => 0x0123456789abcdef0123456789abcdef
                        | .xmm1 => 0xfedcba9876543210fedcba9876543210
                        | _ => 0)
      let okConcrete := match runToReturn out.text 64 st0 with
        | none => false
        | some fin =>
            fin.core.readReg .rdi == 0 &&
            fin.core.readReg .r8 == 0 &&
            fin.core.readXmm .xmm0 == 0 &&
            fin.core.readXmm .xmm1 == 0 &&
            -- rbp was rsp₀ - 8, so [rbp - 8] is [rsp₀ - 16 .. rsp₀ - 9]
            -- and [rbp - 24] is [rsp₀ - 32 .. rsp₀ - 17]
            fin.core.memory.read64 (stackTop - 16) == 0 &&
            fin.core.memory.read128 (stackTop - 32) == 0
      okCt && okZero && okConcrete

#guard testPosZeroizedSpillXmm == true

/-! ### Positive 3: Two-Branch CFG Where Both Exit Paths Zeroize -/

private def posTwoBranchZeroized : Program :=
  let spillSlot : MemAddr := { base := some .rbp, displacement := (0 - (8 : Word)).toUInt32 }
  { entry := 0
    blocks := #[
      -- Block 0: prologue + spill secret rdi, branch on public rbx == 0
      { instructions := #[
          .push .rbp,
          .mov .w64 .rbp (.reg .rsp),
          .allocFrame ⟨1⟩,
          .store .w64 spillSlot .rdi,
          .mov .w64 .r8 (.reg .rdi)
        ]
        terminator := .compare ⟨.w64, .rbx, .imm 0⟩ .eq 1 2 },
      -- Block 1: zeroize via xor + immediate store 0
      { instructions := #[
          xorZero32 .rdi,
          xorZero32 .r8,
          storeZero64 spillSlot,
          .freeFrame ⟨1⟩,
          .pop .rbp
        ]
        terminator := .ret },
      -- Block 2: zeroize via sub + zero-reg store
      { instructions := #[
          subZero64 .rdi,
          .mov .w64 .r8 (.reg .rdi),
          .store .w64 spillSlot .r8,
          .freeFrame ⟨1⟩,
          .pop .rbp
        ]
        terminator := .ret }
    ] }

private def testPosTwoBranchZeroized : Bool :=
  match posTwoBranchZeroized.check with
  | .error _ => false
  | .ok checked =>
      let pol := mkZeroPolicy [.rdi]
      checkExitZeroizeProgram checked textBase pol

#guard testPosTwoBranchZeroized == true

/-! ### Positive 4: Exempted Secret Return Register (`allowedSecretOutGprs := [.rax]`) -/

private def posAllowedSecretReturn : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .rax (.reg .rdi),
        .alu .xor .w64 .rax (.reg .rsi),
        xorZero32 .rdi,
        xorZero32 .rsi
      ]
      terminator := .ret
    }] }

private def testPosAllowedSecretReturn : Bool :=
  match posAllowedSecretReturn.check with
  | .error _ => false
  | .ok checked =>
      let pol := mkZeroPolicy [.rdi, .rsi] (allowedOutGprs := [.rax])
      checkExitZeroizeProgram checked textBase pol

#guard testPosAllowedSecretReturn == true

/-! ### Negative 1: Skipped Scratch GPR Zeroization (`r8` left dirty) -/

private def negSkippedGprZero : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .r8 (.reg .rdi),
        .alu .add .w64 .r8 (.imm 7),
        xorZero32 .rdi
        -- BUG: forgot to zeroize r8!
      ]
      terminator := .ret
    }] }

private def testNegSkippedGprZero : Bool :=
  match compileProg negSkippedGprZero with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .unzeroedGpr .r8
      | .ok _ => false

#guard testNegSkippedGprZero == true

/-! ### Negative 2: Skipped XMM Zeroization (`xmm0` left dirty) -/

private def negSkippedXmmZero : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .op Op.pxorRR [.xmm .xmm0, .xmm .xmm1],
        pxorZero .xmm1
        -- BUG: forgot pxor xmm0, xmm0!
      ]
      terminator := .ret
    }] }

private def testNegSkippedXmmZero : Bool :=
  match compileProg negSkippedXmmZero with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [] (secretXmms := [.xmm0, .xmm1])
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .unzeroedXmm .xmm0
      | .ok _ => false

#guard testNegSkippedXmmZero == true

/-! ### Negative 3: Skipped Stack Spill-Slot Zeroization (`[rbp - 8]` left dirty) -/

private def negSkippedSpillZero : Program :=
  let spillSlot : MemAddr := { base := some .rbp, displacement := (0 - (8 : Word)).toUInt32 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .push .rbp,
        .mov .w64 .rbp (.reg .rsp),
        .allocFrame ⟨1⟩,
        .store .w64 spillSlot .rdi,
        xorZero32 .rdi,
        -- BUG: forgot to zeroize [rbp - 8]!
        .freeFrame ⟨1⟩,
        .pop .rbp
      ]
      terminator := .ret
    }] }

private def testNegSkippedSpillZero : Bool :=
  match compileProg negSkippedSpillZero with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v =>
          match v.kind with
          | .unzeroedStackSlot _ => true
          | _ => false
      | .ok _ => false

#guard testNegSkippedSpillZero == true

/-! ### Negative 4: Partial Stack Spill-Slot Zeroization (4 of 8 bytes cleared) -/

private def negPartialSpillZero : Program :=
  let spillSlot : MemAddr := { base := some .rbp, displacement := (0 - (8 : Word)).toUInt32 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .push .rbp,
        .mov .w64 .rbp (.reg .rsp),
        .allocFrame ⟨1⟩,
        .store .w64 spillSlot .rdi,
        xorZero32 .rdi,
        -- BUG: only clears low 4 bytes of 8-byte spill slot!
        storeZero32 spillSlot,
        .freeFrame ⟨1⟩,
        .pop .rbp
      ]
      terminator := .ret
    }] }

private def testNegPartialSpillZero : Bool :=
  match compileProg negPartialSpillZero with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v =>
          match v.kind with
          | .unzeroedStackSlot _ => true
          | _ => false
      | .ok _ => false

#guard testNegPartialSpillZero == true

/-! ### Negative 5: Partial-Register Zeroization (`mov r8b, 0` leaves upper 56 bits secret) -/

private def negPartialRegZero : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .r8 (.reg .rdi),
        xorZero32 .rdi,
        -- BUG: 8-bit mov preserves upper 56 bits of r8!
        .mov .w8 .r8 (.imm 0)
      ]
      terminator := .ret
    }] }

private def testNegPartialRegZero : Bool :=
  match compileProg negPartialRegZero with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .unzeroedGpr .r8
      | .ok _ => false

#guard testNegPartialRegZero == true

/-! ### Negative 6: Pushed Secret Left in Stack Red Zone After `pop` -/

private def negPushedSecretRemanence : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .push .rdi,
        .pop .r8,
        xorZero32 .rdi,
        xorZero32 .r8
        -- BUG: [rsp - 8] still contains secret pushed by `push rdi`!
      ]
      terminator := .ret
    }] }

private def testNegPushedSecretRemanence : Bool :=
  match compileProg negPushedSecretRemanence with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v =>
          match v.kind with
          | .unzeroedStackSlot _ => true
          | _ => false
      | .ok _ => false

#guard testNegPushedSecretRemanence == true

/-! ### Negative 7: One Exit Branch Zeroes `r8`, Second Exit Branch Forgets `r8` -/

private def negOneBranchUnzeroed : Program :=
  { entry := 0
    blocks := #[
      { instructions := #[
          .mov .w64 .r8 (.reg .rdi),
          xorZero32 .rdi
        ]
        terminator := .compare ⟨.w64, .rbx, .imm 0⟩ .eq 1 2 },
      { instructions := #[xorZero32 .r8]
        terminator := .ret },
      { instructions := #[]
        terminator := .ret }
    ] }

private def testNegOneBranchUnzeroed : Bool :=
  match compileProg negOneBranchUnzeroed with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .unzeroedGpr .r8
      | .ok _ => false

#guard testNegOneBranchUnzeroed == true

/-! ### Negative 8: Secret Stack Slot Under `memDefault := .pub` Read Into Unzeroed GPR -/

private def negSecretStackSlotUnderPubDefault : Program :=
  let secretSlot : MemAddr := { base := some .rsp, displacement := (0 - (8 : Word)).toUInt32 }
  { entry := 0
    blocks := #[{
      instructions := #[
        -- Reads secret from [rsp - 8] into r8, clears [rsp - 8], but leaves secret in r8!
        .load .w64 .r8 secretSlot,
        storeZero64 secretSlot
      ]
      terminator := .ret
    }] }

private def testNegSecretStackSlotUnderPubDefault : Bool :=
  match compileProg negSecretStackSlotUnderPubDefault with
  | none => false
  | some (out, entryOff) =>
      let pol : ZeroPolicy :=
        { base :=
            { gpr := fun _ => .pub
              xmm := fun _ => .pub
              flag := fun _ => .pub
              memDefault := .pub
              roMem := .pub
              stackSlots := [(0 - (8 : Word), 8, .secret)] }
          allowedSecretOutGprs := []
          allowedSecretOutXmms := [] }
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .unzeroedGpr .r8
      | .ok _ => false

#guard testNegSecretStackSlotUnderPubDefault == true

/-! ### Negative 9: Secret-Indexed Memory Address Bypass (`mov r8, [rdi]`) -/

private def negSecretMemAddrBypass : Program :=
  let secretAddr : MemAddr := { base := some .rdi, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .load .w64 .r8 secretAddr,
        xorZero32 .rdi
      ]
      terminator := .ret
    }] }

private def testNegSecretMemAddrBypass : Bool :=
  match compileProg negSecretMemAddrBypass with
  | none => false
  | some (out, entryOff) =>
      let pol : ZeroPolicy :=
        { base :=
            { gpr := fun r => if r == .rdi then .secret else .pub
              xmm := fun _ => .pub
              flag := fun _ => .pub
              memDefault := .pub
              roMem := .pub } }
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v =>
          match v.kind with
          | .ctViolation (.secretMemAddress _) => true
          | _ => false
      | .ok _ => false

#guard testNegSecretMemAddrBypass == true

/-! ### Negative 10: Secret-Branch Implicit-Flow Bypass (`test rdi, 1; jz ...`) -/

private def negSecretBranchBypass : Program :=
  { entry := 0
    blocks := #[
      { instructions := #[]
        terminator := .compare ⟨.w64, .rdi, .imm 0⟩ .eq 1 2 },
      { instructions := #[.mov .w64 .r8 (.imm 1), xorZero32 .rdi]
        terminator := .ret },
      { instructions := #[.mov .w64 .r8 (.imm 0), xorZero32 .rdi]
        terminator := .ret }
    ] }

private def testNegSecretBranchBypass : Bool :=
  match compileProg negSecretBranchBypass with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v =>
          match v.kind with
          | .ctViolation (.secretBranch _) => true
          | _ => false
      | .ok _ => false

#guard testNegSecretBranchBypass == true

/-! ### Negative 11: Non-Zero Overwrite (`mov r8, 1`) Does Not Satisfy Zeroization -/

private def negNonZeroOverwrite : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[
        .mov .w64 .r8 (.reg .rdi),
        .mov .w64 .r8 (.imm 1),
        xorZero32 .rdi
      ]
      terminator := .ret
    }] }

private def testNegNonZeroOverwrite : Bool :=
  match compileProg negNonZeroOverwrite with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .unzeroedGpr .r8
      | .ok _ => false

#guard testNegNonZeroOverwrite == true

/-! ### Negative 12: Indexed Stack Spill (`mov [rsp + rcx*8 - 16], rdi`) Refused -/

private def negIndexedStackSpill : Program :=
  let indexedSlot : MemAddr :=
    { base := some .rsp
      index := some .rcx
      scale := .eight
      displacement := (0 - (16 : Word)).toUInt32 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .store .w64 indexedSlot .rdi,
        xorZero32 .rdi
      ]
      terminator := .ret
    }] }

private def testNegIndexedStackSpill : Bool :=
  match compileProg negIndexedStackSpill with
  | none => false
  | some (out, entryOff) =>
      let pol := mkZeroPolicy [.rdi]
      match verifyExitZeroizeBytes out.text textBase entryOff pol with
      | .error v => v.kind == .untrackableStackSpill
      | .ok _ => false

#guard testNegIndexedStackSpill == true

/-! ### Negative 13: Derived-Pointer Stack Spill (`lea rax, [rsp - 16]; mov [rax], rdi`
and `lea rax, [rsp + rcx*8 - 16]; mov [rax], rdi`) Refused -/

private def negDerivedPtrTrackedSpill : Program :=
  let srcAddr : MemAddr := { base := some .rsp, displacement := (0 - (16 : Word)).toUInt32 }
  let dstAddr : MemAddr := { base := some .rax, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .lea .rax srcAddr,
        .store .w64 dstAddr .rdi,
        xorZero32 .rdi,
        xorZero32 .rax
      ]
      terminator := .ret
    }] }

private def negDerivedPtrUntrackedSpill : Program :=
  let idxAddr : MemAddr :=
    { base := some .rsp
      index := some .rcx
      scale := .eight
      displacement := (0 - (16 : Word)).toUInt32 }
  let dstAddr : MemAddr := { base := some .rax, displacement := 0 }
  { entry := 0
    blocks := #[{
      instructions := #[
        .lea .rax idxAddr,
        .store .w64 dstAddr .rdi,
        xorZero32 .rdi,
        xorZero32 .rax
      ]
      terminator := .ret
    }] }

private def testNegDerivedPtrStackSpill : Bool :=
  let ok1 := match compileProg negDerivedPtrTrackedSpill with
    | none => false
    | some (out, entryOff) =>
        let pol := mkZeroPolicy [.rdi]
        match verifyExitZeroizeBytes out.text textBase entryOff pol with
        | .error v =>
            match v.kind with
            | .unzeroedStackSlot _ => true
            | _ => false
        | .ok _ => false
  let ok2 := match compileProg negDerivedPtrUntrackedSpill with
    | none => false
    | some (out, entryOff) =>
        let pol := mkZeroPolicy [.rdi]
        match verifyExitZeroizeBytes out.text textBase entryOff pol with
        | .error v => v.kind == .untrackableStackSpill
        | .ok _ => false
  ok1 && ok2

#guard testNegDerivedPtrStackSpill == true

/-! ## Section 3: Hardware `DOIT` Whitelist & Startup Probe (`U1.12` `HwControl.lean`) -/

-- Positive DOIT whitelist checks
#guard isDataIndependentTiming .add == true
#guard isDataIndependentTiming .sub == true
#guard isDataIndependentTiming .xor == true
#guard isDataIndependentTiming .and == true
#guard isDataIndependentTiming .or == true
#guard isDataIndependentTiming .imul == true
#guard isDataIndependentTiming .mul == true
#guard isDataIndependentTiming .mulx == true
#guard isDataIndependentTiming (.cmovcc .eq) == true
#guard isDataIndependentTiming (.setcc .ne) == true
#guard isDataIndependentTiming .mov == true
#guard isDataIndependentTiming .lea == true
#guard isDataIndependentTiming .bswap == true
#guard isDataIndependentTiming .popcnt == true
#guard isDataIndependentTiming .adcx == true
#guard isDataIndependentTiming .adox == true
#guard isDataIndependentTiming .rorx == true
#guard isDataIndependentTiming .pxor == true
#guard isDataIndependentTiming .paddd == true
#guard isDataIndependentTiming .pshufb == true
#guard isDataIndependentTiming .aesenc == true
#guard isDataIndependentTiming .aesenclast == true

-- Negative DOIT whitelist checks (variable-time ops excluded!)
#guard isDataIndependentTiming .div == false
#guard isDataIndependentTiming .bsr == false

-- Operation-level shift-count secrecy checks
#guard isDataIndependentTimingOp { mn := .rol, w := .w32, form := .MI } true == true
#guard isDataIndependentTimingOp { mn := .shl, w := .w64, form := .MC } false == true
#guard isDataIndependentTimingOp { mn := .shl, w := .w64, form := .MC } true == false
#guard isDataIndependentTimingOp { mn := .shlx, w := .w64, form := .RMV } false == true
#guard isDataIndependentTimingOp { mn := .shlx, w := .w64, form := .RMV } true == false
#guard isDataIndependentTimingOp { mn := .div, w := .w64, form := .M } false == false
#guard isDataIndependentTimingOp { mn := .bsr, w := .w64, form := .RM } false == false

-- Program-level DOIT check (positive vs negative containing div/bsr)
#guard programAllDit posZeroizedArx == true
#guard programAllDit posZeroizedSpillXmm == true

private def progWithDiv : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[.op { mn := .div, w := .w64, form := .M } [.reg .rcx]]
      terminator := .ret
    }] }

private def progWithBsr : Program :=
  { entry := 0
    blocks := #[{
      instructions := #[.op { mn := .bsr, w := .w64, form := .RM } [.reg .rax, .reg .rdi]]
      terminator := .ret
    }] }

#guard programAllDit progWithDiv == false
#guard programAllDit progWithBsr == false

-- Startup probe checks: x86-64 DOIT, AArch64 PSTATE.DIT, RISC-V Zkt
private def defaultHwCtl : HwTimingControl := {}

private def x86DoitReady : X86DoitState :=
  { cpuidLeaf7Edx := X86DoitConstants.cpuidEdxArchCapsMask
    archCapabilitiesMsr := some X86DoitConstants.archCapsDoitmMask
    uarchMiscCtlMsr := some X86DoitConstants.uarchMiscCtlDoitmEnableMask }

#guard defaultHwCtl.runStartupProbe (.x86_64 x86DoitReady) == .proceed .x86_64
#guard defaultHwCtl.runStartupProbe (.x86_64 { x86DoitReady with cpuidLeaf7Edx := 0 }) ==
    .failClosed 126 .x86MissingArchCapabilities
#guard defaultHwCtl.runStartupProbe (.x86_64 { x86DoitReady with archCapabilitiesMsr := some 0 }) ==
    .failClosed 126 .x86MissingDoitmCapability
#guard defaultHwCtl.runStartupProbe (.x86_64 { x86DoitReady with archCapabilitiesMsr := none }) ==
    .failClosed 126 .x86MissingDoitmCapability
#guard defaultHwCtl.runStartupProbe (.x86_64 { x86DoitReady with uarchMiscCtlMsr := some 0 }) ==
    .failClosed 126 .x86DoitmNotEnabled

-- Gate 2 target-neutral hooks: AArch64 & RISC-V 64
#guard defaultHwCtl.runStartupProbe (.aarch64 { idAa64Pfr0El1 := (1 : UInt64) <<< 48, pstateDit := true }) ==
    .proceed .aarch64
#guard defaultHwCtl.runStartupProbe (.aarch64 { idAa64Pfr0El1 := 0, pstateDit := true }) ==
    .failClosed 126 .aarch64MissingDitFeature
#guard defaultHwCtl.runStartupProbe (.aarch64 { idAa64Pfr0El1 := (1 : UInt64) <<< 48, pstateDit := false }) ==
    .failClosed 126 .aarch64PstateDitNotSet

#guard defaultHwCtl.runStartupProbe (.riscv64 { hasZkt := true }) == .proceed .riscv64
#guard defaultHwCtl.runStartupProbe (.riscv64 { hasZkt := false }) ==
    .failClosed 126 .riscv64MissingZkt

#guard (defaultHwCtl.startupProbeSpec .x86_64).length == 4
#guard (defaultHwCtl.startupProbeSpec .aarch64).length == 3
#guard (defaultHwCtl.startupProbeSpec .riscv64).length == 2

/-! ## Section 4: Axiom Fences (`#print axioms`) -/

/-- info: 'IxCC.ctSelect_true' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.ctSelect_true

/-- info: 'IxCC.ctSelect_false' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.ctSelect_false

/-- info: 'IxCC.ctSwap_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.ctSwap_spec

/-- info: 'IxCC.ctZeroize_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.ctZeroize_zero

/-- info: 'IxCC.ctSelect64_eq_ctSelect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.ctSelect64_eq_ctSelect

/-- info: 'IxCC.ctSwap64_eq_ctSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.ctSwap64_eq_ctSwap

/-- info: 'IxCC.X86.Ct.checkExitZeroize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkExitZeroize_sound

/-- info: 'IxCC.X86.Ct.checkExitZeroizeProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkExitZeroizeProgram_sound

/-- info: 'IxCC.X86.Ct.opVarTimeOperands_empty_of_dit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.opVarTimeOperands_empty_of_dit

/-- info: 'IxCC.X86.Ct.checkScalarMnem_dit_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkScalarMnem_dit_consistent

/-- info: 'IxCC.X86.Ct.HwTimingControl.runStartupProbe_failClosed_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.HwTimingControl.runStartupProbe_failClosed_sound


/-! ## Section 5: AVX2 (`Ymm`) & AVX-512 (`Zmm`) `DOIT` & Soundness Axiom Fences -/

#guard isAvx2DoitOk (.vpxor .ymm0 .ymm0 .ymm0) == true
#guard isAvx2DoitOk (.vpsrlqImm .ymm1 .ymm2 32) == true
#guard isAvx2DoitOk (.vzeroupper) == true
#guard isAvx512DoitOk (.vprorqImm .zmm29 .zmm18 32) == true
#guard isAvx512DoitOk (.vprorqImm .zmm30 .zmm19 24) == true
#guard isAvx512DoitOk (.vprorqImm .zmm31 .zmm20 16) == true
#guard isAvx512DoitOk (.vprorqImm .zmm0  .zmm31 63) == true
#guard isAvx512DoitOk (.vpshufb .zmm16 .zmm17 .zmm18) == true
#guard isAvx512DoitOk (.vpbroadcastqRR .zmm19 .zmm20) == true
#guard isAvx512DoitOk .vzeroupper == true
-- Verify secret variable shift count fails DOIT check on scalar x86-64.
#guard isDataIndependentTimingOp { mn := .shlx, w := .w64, form := .RMV } true == false
#guard isDataIndependentTimingOp { mn := .shl, w := .w64, form := .MC } true == false
#guard isDataIndependentTimingOp { mn := .shl, w := .w64, form := .MI } true == true

/-- info: 'IxCC.X86.Ct.checkAvx2Ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkAvx2Ct_sound

/-- info: 'IxCC.X86.Ct.checkAvx512Ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkAvx512Ct_sound

/-- info: 'IxCC.X86.Ct.checkAvx2Instr_vpxor_self_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkAvx2Instr_vpxor_self_zero

/-- info: 'IxCC.X86.Ct.checkAvx512Instr_vpxorq_self_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkAvx512Instr_vpxorq_self_zero

end IxCCTests.X86.CtDoitTests
