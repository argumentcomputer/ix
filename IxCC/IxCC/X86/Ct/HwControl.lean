import IxCC.X86.Ct.Proof

/-!
# Hardware Data-Independent Timing Control (`U1.12`)

Implements `HwTimingControl` and the Intel DOIT / AMD DIT mnemonic whitelist:
1. **`isDataIndependentTiming : X86.Mnemonic → Bool`**:
   Whitelist of x86-64 mnemonics guaranteed data-operand-independent timing
   under hardware DOIT/DIT mode. Explicitly excludes variable-time instructions
   (`.div`, `.idiv`, `.bsr`; `bsf` is absent from `X86.Mnemonic` by
   construction) and is formally proved consistent with `IxCC.X86.Ct`'s
   variable-time leakage model (`opVarTimeOperands`, `checkScalarMnem`).
2. **`HwTimingControl` Startup Probe Specification**:
   - **x86-64 (Intel DOIT / AMD DIT)**: `CPUID` leaf `7` subleaf `0`,
     `EDX[29]` (`IA32_ARCH_CAPABILITIES`), MSR `0x10A` bit `24` (`DOITM`
     supported), and MSR `0x1B01` bit `0` (`IA32_UARCH_MISC_CTL.DOITM` enabled),
     with fail-closed exit if any check fails when `requireDit = true`.
   - **aarch64 (Gate 2 hook)**: `ID_AA64PFR0_EL1.DIT` (bits `[51:48]`) +
     `PSTATE.DIT` (`MSR DIT, #1`).
   - **riscv64 (Gate 2 hook)**: scalar crypto `Zkt` extension (+ optional `Zvkt`).
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## Data-Independent Timing Mnemonic Whitelist -/

/-- Intel DOIT / AMD DIT data-operand-independent timing whitelist over the
closed IxCC x86-64 mnemonic vocabulary.

Excludes variable-time `.div`, `.idiv`, and `.bsr` (`bsf` is absent from
`X86.Mnemonic` by construction). Shift/rotate mnemonics are data-operand
independent on their value operand; secrecy of variable shift counts is
checked separately by `isDataIndependentTimingOp` and `checkScalarMnem`. -/
def isDataIndependentTiming : Mnemonic → Bool
  | .div | .idiv => false
  | .bsr => false
  | .add | .adc | .or | .and | .sub | .sbb | .xor | .cmp | .test => true
  | .not | .neg | .dec => true
  | .shl | .shr | .sar | .rol | .ror => true
  | .bswap | .popcnt | .lzcnt | .tzcnt => true
  | .mov | .movzx | .movsx | .movsxd | .lea | .cdq | .cqo => true
  | .imul | .mul | .mulx => true
  | .setcc _ | .cmovcc _ => true
  | .push | .pop => true
  | .call | .jmp | .jcc _ | .ret => true
  | .movdqu | .movdqa | .pxor | .por | .pand => true
  | .paddb | .paddd | .paddq | .psubb | .psubd => true
  | .pslld | .psrld | .punpckldq | .punpckhdq | .pshufd => true
  | .pcmpeqb | .pcmpeqd | .pmovmskb => true
  | .movd | .movq | .pshufb => true
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc | .aeskeygenassist | .pclmulqdq => true
  | .rorx | .shlx | .shrx | .sarx => true
  | .adcx | .adox => true

/-- Whether an `Op` uses a register-supplied (variable) shift/rotate count. -/
def hasVariableShiftCount (o : Op) : Bool :=
  match o.mn with
  | .shl | .shr | .sar | .rol | .ror => o.form == .MC
  | .shlx | .shrx | .sarx => true
  | _ => false

/-- Operation-level DOIT check accounting for both the mnemonic whitelist and
variable shift/rotate count secrecy. -/
def isDataIndependentTimingOp (o : Op) (secretShiftCount : Bool) : Bool :=
  isDataIndependentTiming o.mn && !(hasVariableShiftCount o && secretShiftCount)

/-- Check that every linear row in a typed `X86.Instr` lies inside the DOIT whitelist. -/
def instrAllDit : Instr → Bool
  | .op o _ => isDataIndependentTiming o.mn
  | .fused p _ c _ => isDataIndependentTiming p.mn && isDataIndependentTiming c.mn
  | .chain first rest =>
      isDataIndependentTiming first.1.mn &&
      rest.all fun row => isDataIndependentTiming row.1.mn
  | .call _ | .callRuntime _ | .unwind _ => true

/-- Check that every instruction and branch producer in a `Block` lies inside
the DOIT whitelist. -/
def blockAllDit (block : Block) : Bool :=
  block.instructions.all instrAllDit &&
  match block.terminator with
  | .branch producer _ _ _ _ _ => isDataIndependentTiming producer.mn
  | .jump _ | .tailCall _ | .ret | .externBlob _ => true

/-- Check that an entire `X86.Program` contains only DOIT-whitelisted mnemonics. -/
def programAllDit (prog : Program) : Bool :=
  prog.blocks.all blockAllDit

/-! ## Consistency Proofs with `IxCC.X86.Ct` -/

@[simp] theorem isDataIndependentTiming_div : isDataIndependentTiming .div = false :=
  rfl

@[simp] theorem isDataIndependentTiming_idiv : isDataIndependentTiming .idiv = false :=
  rfl

@[simp] theorem isDataIndependentTiming_bsr : isDataIndependentTiming .bsr = false :=
  rfl

/-- Exact characterization of non-DOIT mnemonics in the closed `X86.Mnemonic` vocabulary. -/
theorem isDataIndependentTiming_eq_false_iff (mn : Mnemonic) :
    isDataIndependentTiming mn = false ↔ mn = .div ∨ mn = .idiv ∨ mn = .bsr := by
  cases mn <;> simp [isDataIndependentTiming]

/-- Every DOIT-whitelisted mnemonic emits zero variable-time operand observations
in the `IxCC.X86.Ct` microarchitectural leakage model. -/
theorem opVarTimeOperands_empty_of_dit (o : Op) (args : List Arg) (core : Core)
    (hdit : isDataIndependentTiming o.mn = true) :
    opVarTimeOperands o args core = [] := by
  unfold opVarTimeOperands
  cases hmn : o.mn <;> simp_all [isDataIndependentTiming]

/-- Conversely, if `opVarTimeOperands` is non-empty, the mnemonic is rejected by
`isDataIndependentTiming`. -/
theorem not_dit_of_opVarTimeOperands_nonempty {o : Op} {args : List Arg} {core : Core}
    (hne : opVarTimeOperands o args core ≠ []) :
    isDataIndependentTiming o.mn = false := by
  cases hdit : isDataIndependentTiming o.mn with
  | false => rfl
  | true => exact absurd (opVarTimeOperands_empty_of_dit o args core hdit) hne

/-- `checkScalarMnem` rejects non-DOIT `.div` whenever its operands are secret. -/
theorem checkScalarMnem_rejects_nonDit_div (off : Nat) (rip : Word) (abs : AbsState)
    (o : Op) (args : List Arg) (hmn : o.mn = .div) :
    checkScalarMnem off rip abs o args .secret =
      .error { offset := off, rip, operation := some (.op o args), kind := .secretDivOperand } := by
  unfold checkScalarMnem
  rw [hmn]
  rfl

/-- Source-operand security level inspected by `checkScalarMnem` for `.bsr`. -/
def bsrSourceSec (abs : AbsState) (o : Op) (args : List Arg) (inSec : Sec) : Sec :=
  match (desc o).slots, args with
  | [_, srcSlot], [_, srcArg] => readSlotsSec abs [srcSlot] [srcArg]
  | _, _ => inSec

/-- `checkScalarMnem` rejects non-DOIT `.bsr` whenever its source operand is secret. -/
theorem checkScalarMnem_rejects_nonDit_bsr (off : Nat) (rip : Word) (abs : AbsState)
    (o : Op) (args : List Arg) (inSec : Sec) (hmn : o.mn = .bsr)
    (hsrc : bsrSourceSec abs o args inSec = .secret) :
    checkScalarMnem off rip abs o args inSec =
      .error { offset := off, rip, operation := some (.op o args), kind := .secretBsrOperand } := by
  unfold checkScalarMnem
  rw [hmn]
  dsimp only
  unfold bsrSourceSec at hsrc
  cases hs : (desc o).slots with
  | nil =>
      rw [hs] at hsrc; simp [hsrc]; rfl
  | cons s1 ss1 =>
      cases ss1 with
      | nil =>
          rw [hs] at hsrc; simp [hsrc]; rfl
      | cons s2 ss2 =>
          cases ss2 with
          | nil =>
              cases args with
              | nil => rw [hs] at hsrc; simp [hsrc]; rfl
              | cons a1 as1 =>
                  cases as1 with
                  | nil => rw [hs] at hsrc; simp [hsrc]; rfl
                  | cons a2 as2 =>
                      cases as2 with
                      | nil => rw [hs] at hsrc; simp [hsrc]; rfl
                      | cons _ _ => rw [hs] at hsrc; simp [hsrc]; rfl
          | cons _ _ =>
              rw [hs] at hsrc; simp [hsrc]; rfl

/-- `checkScalarMnem` rejects non-DOIT `.idiv` whenever its operands are secret. -/
theorem checkScalarMnem_rejects_nonDit_idiv (off : Nat) (rip : Word) (abs : AbsState)
    (o : Op) (args : List Arg) (hmn : o.mn = .idiv) :
    checkScalarMnem off rip abs o args .secret =
      .error { offset := off, rip, operation := some (.op o args), kind := .secretDivOperand } := by
  unfold checkScalarMnem
  rw [hmn]
  rfl

/-- Consistency with `Ct` variable-time rejection: any scalar row accepted by
`checkScalarMnem` is either in the `isDataIndependentTiming` whitelist, or is
a `.div`/`.idiv`/`.bsr` whose variable-time inputs are proved `.pub`. -/
theorem checkScalarMnem_dit_consistent {off : Nat} {rip : Word} {abs : AbsState}
    {o : Op} {args : List Arg} {inSec : Sec}
    (hok : checkScalarMnem off rip abs o args inSec = .ok ()) :
    isDataIndependentTiming o.mn = true ∨
      ((o.mn = .div ∨ o.mn = .idiv) ∧ inSec = .pub) ∨
      (o.mn = .bsr ∧ bsrSourceSec abs o args inSec = .pub) := by
  cases hdit : isDataIndependentTiming o.mn with
  | true => exact Or.inl rfl
  | false =>
      have hmn := (isDataIndependentTiming_eq_false_iff o.mn).mp hdit
      rcases hmn with hdiv | hidiv | hbsr
      · refine Or.inr (Or.inl ⟨Or.inl hdiv, ?_⟩)
        cases inSec with
        | pub => rfl
        | secret =>
            rw [checkScalarMnem_rejects_nonDit_div off rip abs o args hdiv] at hok
            cases hok
      · refine Or.inr (Or.inl ⟨Or.inr hidiv, ?_⟩)
        cases inSec with
        | pub => rfl
        | secret =>
            rw [checkScalarMnem_rejects_nonDit_idiv off rip abs o args hidiv] at hok
            cases hok
      · refine Or.inr (Or.inr ⟨hbsr, ?_⟩)
        cases hsrc : bsrSourceSec abs o args inSec with
        | pub => rfl
        | secret =>
            rw [checkScalarMnem_rejects_nonDit_bsr off rip abs o args inSec hbsr hsrc] at hok
            cases hok

/-- `checkScalarMnem` rejects variable-count `.MC` shifts/rotates when `rcx` is secret,
matching `isDataIndependentTimingOp o true = false`. -/
theorem checkScalarMnem_rejects_secret_shift_mc (off : Nat) (rip : Word) (abs : AbsState)
    (o : Op) (args : List Arg) (inSec : Sec)
    (hmn : o.mn = .shl ∨ o.mn = .shr ∨ o.mn = .sar ∨ o.mn = .rol ∨ o.mn = .ror)
    (hform : o.form = .MC) (hrcx : abs.gpr.getGpr .rcx = .secret) :
    checkScalarMnem off rip abs o args inSec =
      .error { offset := off, rip, operation := some (.op o args), kind := .secretShiftCount } ∧
    isDataIndependentTimingOp o true = false := by
  rcases hmn with h | h | h | h | h <;>
  · constructor
    · unfold checkScalarMnem
      rw [h]
      simp [hform, hrcx]
      rfl
    · simp [isDataIndependentTimingOp, hasVariableShiftCount, isDataIndependentTiming, h, hform]

/-- `checkScalarMnem` rejects BMI2 `shlx`/`shrx`/`sarx` when the count register is secret,
matching `isDataIndependentTimingOp o true = false`. -/
theorem checkScalarMnem_rejects_secret_shift_bmi2 (off : Nat) (rip : Word) (abs : AbsState)
    (o : Op) (dst src : Arg) (cnt : GPR) (inSec : Sec)
    (hmn : o.mn = .shlx ∨ o.mn = .shrx ∨ o.mn = .sarx)
    (hcnt : abs.gpr.getGpr cnt = .secret) :
    checkScalarMnem off rip abs o [dst, src, .reg cnt] inSec =
      .error { offset := off, rip, operation := some (.op o [dst, src, .reg cnt]),
               kind := .secretShiftCount } ∧
    isDataIndependentTimingOp o true = false := by
  rcases hmn with h | h | h <;>
  · constructor
    · unfold checkScalarMnem
      rw [h]
      simp [hcnt]
      rfl
    · simp [isDataIndependentTimingOp, hasVariableShiftCount, isDataIndependentTiming, h]

/-! ## Hardware Timing Control (`HwTimingControl`) & Startup Probe Specification -/

/-- Supported target architectures for hardware data-independent timing control
(x86-64 for Gate 1; aarch64 and riscv64 hooks for Gate 2). -/
inductive TargetArch where
  | x86_64
  | aarch64
  | riscv64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/- Architectural CPUID & MSR constants for Intel DOIT (`IA32_ARCH_CAPABILITIES`
and `IA32_UARCH_MISC_CTL`). -/
namespace X86DoitConstants

/-- `CPUID` leaf for Structured Extended Feature Flags (`EAX = 7`). -/
def cpuidLeaf : UInt32 := 7

/-- `CPUID` subleaf (`ECX = 0`). -/
def cpuidSubleaf : UInt32 := 0

/-- `CPUID.(EAX=7, ECX=0):EDX[29]` indicates `IA32_ARCH_CAPABILITIES` MSR support. -/
def cpuidEdxArchCapsBit : UInt32 := 29

/-- Bitmask `1 <<< 29` for `CPUID.(7,0).EDX[29]`. -/
def cpuidEdxArchCapsMask : UInt32 := (1 : UInt32) <<< 29

/-- MSR index for `IA32_ARCH_CAPABILITIES`. -/
def msrArchCapabilities : UInt32 := 0x10A

/-- `IA32_ARCH_CAPABILITIES[24]` (`DOITM`): processor supports DOIT mode. -/
def archCapsDoitmBit : UInt64 := 24

/-- Bitmask `1 <<< 24` for `IA32_ARCH_CAPABILITIES.DOITM`. -/
def archCapsDoitmMask : UInt64 := (1 : UInt64) <<< 24

/-- MSR index for `IA32_UARCH_MISC_CTL`. -/
def msrUarchMiscCtl : UInt32 := 0x1B01

/-- Bitmask `1 <<< 0` for `IA32_UARCH_MISC_CTL.DOITM` enable bit. -/
def uarchMiscCtlDoitmEnableMask : UInt64 := 1

end X86DoitConstants

/-- Snapshot of x86-64 DOIT hardware probe registers read during startup. -/
structure X86DoitState where
  /-- `EDX` returned by `CPUID(EAX=7, ECX=0)`. -/
  cpuidLeaf7Edx : UInt32
  /-- Value of `IA32_ARCH_CAPABILITIES` (MSR `0x10A`), if readable. -/
  archCapabilitiesMsr : Option UInt64 := none
  /-- Value of `IA32_UARCH_MISC_CTL` (MSR `0x1B01`) or OS-exposed DOIT status, if readable. -/
  uarchMiscCtlMsr : Option UInt64 := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace X86DoitState

/-- Whether `CPUID(7, 0).EDX[29]` advertises `IA32_ARCH_CAPABILITIES`. -/
def hasArchCapabilities (hw : X86DoitState) : Bool :=
  (hw.cpuidLeaf7Edx &&& X86DoitConstants.cpuidEdxArchCapsMask) != 0

/-- Whether `IA32_ARCH_CAPABILITIES[24]` (`DOITM`) is set. -/
def hasDoitmCapability (hw : X86DoitState) : Bool :=
  match hw.archCapabilitiesMsr with
  | some raw => (raw &&& X86DoitConstants.archCapsDoitmMask) != 0
  | none => false

/-- Whether `IA32_UARCH_MISC_CTL[0]` (`DOITM` enable bit) is active. -/
def isDoitmEnabled (hw : X86DoitState) : Bool :=
  match hw.uarchMiscCtlMsr with
  | some raw => (raw &&& X86DoitConstants.uarchMiscCtlDoitmEnableMask) != 0
  | none => false

/-- Full x86-64 DOIT readiness: CPUID bit, arch-cap bit, and DOIT enable bit all active. -/
def ditActive (hw : X86DoitState) : Bool :=
  hw.hasArchCapabilities && hw.hasDoitmCapability && hw.isDoitmEnabled

end X86DoitState

/-- Snapshot of AArch64 `FEAT_DIT` (`PSTATE.DIT`) hardware state (Gate 2 hook). -/
structure Aarch64DitState where
  /-- `ID_AA64PFR0_EL1` register value; bits `[51:48]` encode `FEAT_DIT` (`≠ 0` means present). -/
  idAa64Pfr0El1 : UInt64
  /-- Current `PSTATE.DIT` bit (set via `MSR DIT, #1`). -/
  pstateDit : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace Aarch64DitState

/-- Whether `ID_AA64PFR0_EL1.DIT` (bits `[51:48]`) indicates `FEAT_DIT` support. -/
def hasDitFeature (hw : Aarch64DitState) : Bool :=
  ((hw.idAa64Pfr0El1 >>> 48) &&& 0xf) != 0

/-- Full AArch64 DIT readiness: `FEAT_DIT` supported and `PSTATE.DIT = 1`. -/
def ditActive (hw : Aarch64DitState) : Bool :=
  hw.hasDitFeature && hw.pstateDit

end Aarch64DitState

/-- Snapshot of RISC-V 64-bit `Zkt` hardware state (Gate 2 hook). -/
structure Riscv64ZktState where
  /-- Scalar cryptographic data-independent execution latency extension (`Zkt`). -/
  hasZkt : Bool
  /-- Optional vector cryptographic data-independent latency extension (`Zvkt`). -/
  hasZvkt : Bool := false
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace Riscv64ZktState

/-- Full RISC-V DIT readiness: scalar `Zkt` extension present. -/
def ditActive (hw : Riscv64ZktState) : Bool :=
  hw.hasZkt

end Riscv64ZktState

/-- Target-neutral hardware timing-control state across supported ISAs. -/
inductive HwTimingState where
  | x86_64 (state : X86DoitState)
  | aarch64 (state : Aarch64DitState)
  | riscv64 (state : Riscv64ZktState)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

namespace HwTimingState

def arch : HwTimingState → TargetArch
  | .x86_64 _ => .x86_64
  | .aarch64 _ => .aarch64
  | .riscv64 _ => .riscv64

def ditActive : HwTimingState → Bool
  | .x86_64 s => s.ditActive
  | .aarch64 s => s.ditActive
  | .riscv64 s => s.ditActive

end HwTimingState

/-- Reason why hardware data-independent timing startup verification failed closed. -/
inductive ProbeFailure where
  /-- `CPUID(EAX=7, ECX=0).EDX[29]` (`IA32_ARCH_CAPABILITIES`) is zero. -/
  | x86MissingArchCapabilities
  /-- `IA32_ARCH_CAPABILITIES` (MSR `0x10A`) bit `24` (`DOITM`) is absent/unreadable. -/
  | x86MissingDoitmCapability
  /-- `IA32_UARCH_MISC_CTL` (MSR `0x1B01`) bit `0` (`DOITM` enable) is zero/unreadable. -/
  | x86DoitmNotEnabled
  /-- `ID_AA64PFR0_EL1.DIT` (bits `[51:48]`) is zero. -/
  | aarch64MissingDitFeature
  /-- `PSTATE.DIT` is not enabled. -/
  | aarch64PstateDitNotSet
  /-- RISC-V `Zkt` extension is not supported. -/
  | riscv64MissingZkt
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Outcome of the startup hardware DIT probe. -/
inductive StartupProbeAction where
  | proceed (arch : TargetArch)
  | failClosed (exitCode : UInt32) (reason : ProbeFailure)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Startup policy for hardware data-independent timing enforcement.
Defaults to fail-closed (`requireDit := true`, non-zero exit code `126`). -/
structure HwTimingControl where
  /-- When `true`, abort fail-closed if hardware DIT is missing or disabled. -/
  requireDit : Bool := true
  /-- Process exit code emitted on fail-closed startup abort. -/
  failClosedExitCode : UInt32 := 126
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Declarative startup probe instruction steps for each target architecture. -/
inductive ProbeStep where
  | cpuidCheckBit (leaf subleaf : UInt32) (reg : String) (bit : Nat)
  | msrCheckBit (msr : UInt32) (bit : Nat)
  | aarch64CheckSysRegField (sysReg : String) (loBit hiBit : Nat)
  | aarch64EnablePstateDit
  | riscvCheckIsaExtension (extName : String)
  | failClosedOnMissing (exitCode : UInt32)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

namespace HwTimingControl

/-- Declarative startup probe specification for a given target architecture. -/
def startupProbeSpec (ctl : HwTimingControl) : TargetArch → List ProbeStep
  | .x86_64 =>
      [ .cpuidCheckBit X86DoitConstants.cpuidLeaf X86DoitConstants.cpuidSubleaf "edx" 29,
        .msrCheckBit X86DoitConstants.msrArchCapabilities 24,
        .msrCheckBit X86DoitConstants.msrUarchMiscCtl 0,
        .failClosedOnMissing ctl.failClosedExitCode ]
  | .aarch64 =>
      [ .aarch64CheckSysRegField "ID_AA64PFR0_EL1" 48 51,
        .aarch64EnablePstateDit,
        .failClosedOnMissing ctl.failClosedExitCode ]
  | .riscv64 =>
      [ .riscvCheckIsaExtension "Zkt",
        .failClosedOnMissing ctl.failClosedExitCode ]

/-- Evaluate the hardware DOIT/DIT/Zkt startup probe under policy `ctl`. -/
def runStartupProbe (ctl : HwTimingControl) (hw : HwTimingState) : StartupProbeAction :=
  if !ctl.requireDit then
    .proceed hw.arch
  else
    match hw with
    | .x86_64 s =>
        if !s.hasArchCapabilities then
          .failClosed ctl.failClosedExitCode .x86MissingArchCapabilities
        else if !s.hasDoitmCapability then
          .failClosed ctl.failClosedExitCode .x86MissingDoitmCapability
        else if !s.isDoitmEnabled then
          .failClosed ctl.failClosedExitCode .x86DoitmNotEnabled
        else
          .proceed .x86_64
    | .aarch64 s =>
        if !s.hasDitFeature then
          .failClosed ctl.failClosedExitCode .aarch64MissingDitFeature
        else if !s.pstateDit then
          .failClosed ctl.failClosedExitCode .aarch64PstateDitNotSet
        else
          .proceed .aarch64
    | .riscv64 s =>
        if !s.hasZkt then
          .failClosed ctl.failClosedExitCode .riscv64MissingZkt
        else
          .proceed .riscv64

/-- On x86-64 with `requireDit = true`, startup proceeds iff `CPUID(7,0).EDX[29]`,
`IA32_ARCH_CAPABILITIES[24]`, and `IA32_UARCH_MISC_CTL[0]` are all active. -/
theorem runStartupProbe_x86_proceed_iff (ctl : HwTimingControl) (s : X86DoitState)
    (hreq : ctl.requireDit = true) :
    ctl.runStartupProbe (.x86_64 s) = .proceed .x86_64 ↔ s.ditActive = true := by
  unfold runStartupProbe X86DoitState.ditActive
  rw [hreq]
  cases h1 : s.hasArchCapabilities <;>
    cases h2 : s.hasDoitmCapability <;>
    cases h3 : s.isDoitmEnabled <;>
    simp [h1, h2, h3]

/-- On x86-64 with `requireDit = true`, missing `CPUID(7,0).EDX[29]` fails closed. -/
theorem runStartupProbe_x86_failClosed_no_archCaps (ctl : HwTimingControl) (s : X86DoitState)
    (hreq : ctl.requireDit = true) (hno : s.hasArchCapabilities = false) :
    ctl.runStartupProbe (.x86_64 s) =
      .failClosed ctl.failClosedExitCode .x86MissingArchCapabilities := by
  simp [runStartupProbe, hreq, hno]

/-- On x86-64 with `requireDit = true`, missing `IA32_ARCH_CAPABILITIES[24]` fails closed. -/
theorem runStartupProbe_x86_failClosed_no_doitmCap (ctl : HwTimingControl) (s : X86DoitState)
    (hreq : ctl.requireDit = true) (h1 : s.hasArchCapabilities = true)
    (h2 : s.hasDoitmCapability = false) :
    ctl.runStartupProbe (.x86_64 s) =
      .failClosed ctl.failClosedExitCode .x86MissingDoitmCapability := by
  simp [runStartupProbe, hreq, h1, h2]

/-- On x86-64 with `requireDit = true`, disabled `DOITM` bit fails closed. -/
theorem runStartupProbe_x86_failClosed_doitmDisabled (ctl : HwTimingControl) (s : X86DoitState)
    (hreq : ctl.requireDit = true) (h1 : s.hasArchCapabilities = true)
    (h2 : s.hasDoitmCapability = true) (h3 : s.isDoitmEnabled = false) :
    ctl.runStartupProbe (.x86_64 s) =
      .failClosed ctl.failClosedExitCode .x86DoitmNotEnabled := by
  simp [runStartupProbe, hreq, h1, h2, h3]

/-- On AArch64 with `requireDit = true`, startup proceeds iff `FEAT_DIT` and `PSTATE.DIT`
are both active. -/
theorem runStartupProbe_aarch64_proceed_iff (ctl : HwTimingControl) (s : Aarch64DitState)
    (hreq : ctl.requireDit = true) :
    ctl.runStartupProbe (.aarch64 s) = .proceed .aarch64 ↔ s.ditActive = true := by
  unfold runStartupProbe Aarch64DitState.ditActive
  rw [hreq]
  cases h1 : s.hasDitFeature <;> cases h2 : s.pstateDit <;> simp [h1, h2]

/-- On RISC-V 64 with `requireDit = true`, startup proceeds iff `Zkt` is supported. -/
theorem runStartupProbe_riscv64_proceed_iff (ctl : HwTimingControl) (s : Riscv64ZktState)
    (hreq : ctl.requireDit = true) :
    ctl.runStartupProbe (.riscv64 s) = .proceed .riscv64 ↔ s.ditActive = true := by
  unfold runStartupProbe Riscv64ZktState.ditActive
  rw [hreq]
  cases h1 : s.hasZkt <;> simp [h1]

/-- Universal fail-closed soundness across x86-64, AArch64, and RISC-V 64:
when `requireDit = true`, `runStartupProbe` can never return `.proceed` unless
hardware data-independent timing is genuinely active on the target ISA. -/
theorem runStartupProbe_failClosed_sound (ctl : HwTimingControl) (hw : HwTimingState)
    (arch : TargetArch) (hreq : ctl.requireDit = true)
    (hproc : ctl.runStartupProbe hw = .proceed arch) :
    hw.ditActive = true ∧ hw.arch = arch := by
  cases hw with
  | x86_64 s =>
      unfold runStartupProbe at hproc
      rw [hreq] at hproc
      cases h1 : s.hasArchCapabilities <;>
        cases h2 : s.hasDoitmCapability <;>
        cases h3 : s.isDoitmEnabled <;>
        simp_all [HwTimingState.ditActive, HwTimingState.arch, X86DoitState.ditActive]
  | aarch64 s =>
      unfold runStartupProbe at hproc
      rw [hreq] at hproc
      cases h1 : s.hasDitFeature <;>
        cases h2 : s.pstateDit <;>
        simp_all [HwTimingState.ditActive, HwTimingState.arch, Aarch64DitState.ditActive]
  | riscv64 s =>
      unfold runStartupProbe at hproc
      rw [hreq] at hproc
      cases h1 : s.hasZkt <;>
        simp_all [HwTimingState.ditActive, HwTimingState.arch, Riscv64ZktState.ditActive]

end HwTimingControl

end IxCC.X86.Ct
