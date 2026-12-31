import IxCC.X86.Ct.Proof

/-!
# Exit-Path Zeroization Verifier & 2-Execution Zero-Remanence Soundness Proof

Implements a sound, decidable exit-path zeroization verifier over compiled x86-64
machine code bytes (`ByteArray`, decoded via `Decode.decodeAt`) as well as
`X86.Checked` / `X86.Program` functions compiled via `Encode.encode`.

## Architecture

1. **Abstract Zeroization Domain (`ZeroAbs`)**:
   - Embeds the constant-time abstract state `ct : AbsState` (`gpr`, `xmm`, `flag`,
     `spOff`, `bufOff`, `pubStack`, `pubRegions`, `roMem`, `rwMem`, `retSlots`,
     `stackReserve`), enforcing public memory addresses, public conditional branch flags,
     public stack pointers, and constant-time variable-time / shift-count restrictions.
   - Monotonic taint history (`gprEverSecret`, `xmmEverSecret`, `secretStack`) recording
     every GPR, XMM register, and stack spill byte (`rsp₀ + off`) that was ever
     secret-tainted along any execution path.
   - Current-zero tracking (`gprZero`, `xmmZero`, `zeroStack`) recording every GPR, XMM
     register, and stack byte concretely guaranteed to hold `0`, recognizing explicit
     x86-64 zeroing idioms (`xor r, r`, `sub r, r`, `mov r, 0`, `mov r, rZero`,
     `pxor xmm, xmm`, `movdqa xmm, xmmZero`, `mov [sp+off], 0`, `mov [sp+off], rZero`,
     `movdqu [sp+off], xmmZero`).
2. **Exit-Path Enforcement (`checkExitObligation` / `checkZeroInstr`)**:
   - Fails closed on any secret memory store lacking both tracked stack-offset provenance
     (`memAddrStackOff`) and stack-disjoint buffer provenance (`memAddrInDisjointBuf`).
   - At every top-level `.ret` returning to the caller (`retSlots` entry `(curSp, none)`),
     every non-exempt secret-tainted scratch GPR (`r ≠ .rsp`), XMM register, and stack
     spill byte must be explicitly zeroed.
3. **2-Execution Zero-Remanence Soundness (`checkExitZeroize_sound`)**:
   - Proved directly over `ByteEval.step` with standard axioms only: for any two runs
     starting from `ZeroInitialLowEquiv` states and reaching `returnRip`:
     - microarchitectural observation traces `runTrace` are bit-identical,
     - every non-exempt GPR (`r ≠ .rsp`) and XMM agrees in `(final₁, final₂)`, and is
       concretely `0` in both runs if it was initially secret or ever differed along
       the trace,
     - every initially-secret stack slot byte and every stack-window byte in
       `[rsp₀ - stackReserve, rsp₀)` written with differing values along any step of the
       trace is concretely `0` in both runs.
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## Policy & Abstract Zeroization Domain (`ZeroAbs`) -/

/-- Policy governing exit-path zeroization verification.

`base` specifies the initial secret inputs and memory classification.
`allowedSecretOutGprs` and `allowedSecretOutXmms` optionally exempt designated
secret return registers from exit-path zeroization (empty by default). -/
structure ZeroPolicy where
  base : CtPolicy
  allowedSecretOutGprs : List GPR := []
  allowedSecretOutXmms : List XMM := []

instance : Inhabited ZeroPolicy := ⟨{ base := {} }⟩

/-- Implication ordering on booleans (`false ≤ false`, `false ≤ true`, `true ≤ true`). -/
def boolLe (a b : Bool) : Bool := !a || b

/-- Heterogeneous pointwise predicate over two `RegMap`s. -/
def regMapAll2Het (p : α → β → Bool) (a : RegMap α) (b : RegMap β) : Bool :=
  p a.r0 b.r0   && p a.r1 b.r1   && p a.r2 b.r2   && p a.r3 b.r3   &&
  p a.r4 b.r4   && p a.r5 b.r5   && p a.r6 b.r6   && p a.r7 b.r7   &&
  p a.r8 b.r8   && p a.r9 b.r9   && p a.r10 b.r10 && p a.r11 b.r11 &&
  p a.r12 b.r12 && p a.r13 b.r13 && p a.r14 b.r14 && p a.r15 b.r15

/-- Heterogeneous pointwise zip over two `RegMap`s. -/
def regMapZipWithHet (f : α → β → γ) (a : RegMap α) (b : RegMap β) : RegMap γ :=
  ⟨f a.r0 b.r0,   f a.r1 b.r1,   f a.r2 b.r2,   f a.r3 b.r3,
   f a.r4 b.r4,   f a.r5 b.r5,   f a.r6 b.r6,   f a.r7 b.r7,
   f a.r8 b.r8,   f a.r9 b.r9,   f a.r10 b.r10, f a.r11 b.r11,
   f a.r12 b.r12, f a.r13 b.r13, f a.r14 b.r14, f a.r15 b.r15⟩

/-- Whether `policy` declares any explicit `.secret` stack slot. -/
def policyHasSecretSlot (policy : CtPolicy) : Bool :=
  policy.stackSlots.any fun slot => slot.2.2 == .secret

/-- Whether `policy` declares any explicit `.secret` memory region. -/
def policyHasSecretRegion (policy : CtPolicy) : Bool :=
  policy.regions.any fun reg => reg.sec == .secret

/-- Effective constant-time policy ensuring that explicit `.secret` stack slots or
regions are never masked by `memDefault = .pub` or `roMem = .pub`. -/
def effectiveCtPolicy (policy : CtPolicy) : CtPolicy :=
  let memDef :=
    if policyHasSecretSlot policy || policyHasSecretRegion policy then .secret
    else policy.memDefault
  let ro :=
    if policyHasSecretRegion policy then .secret
    else policy.roMem
  { policy with memDefault := memDef, roMem := ro }

/-- Initial list of stack byte offsets (relative to `rsp₀`) marked `.secret` by `policy`. -/
def initSecretStack (policy : CtPolicy) : List Word :=
  policy.stackSlots.foldl (init := []) fun acc slot =>
    if slot.2.2 == .secret then
      (byteOffsets slot.1 slot.2.1).foldl (fun s off => insertDedup off s) acc
    else acc

/-- All 16 architectural x86-64 GPRs. -/
def allGprs : List GPR :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- All 16 architectural x86-64 XMM registers. -/
def allXmms : List XMM :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Abstract state for exit-path zeroization verification at a compiled x86-64 PC. -/
structure ZeroAbs where
  /-- Underlying constant-time abstract state (`AbsState`). -/
  ct : AbsState
  /-- Monotonic taint history: `true` if GPR `r` was ever `.secret` along any path. -/
  gprEverSecret : RegMap Bool
  /-- Monotonic taint history: `true` if XMM `x` was ever `.secret` along any path. -/
  xmmEverSecret : RegMap Bool
  /-- Known-zero GPRs: `true` guarantees `c.readReg r = 0` in every concrete run. -/
  gprZero : RegMap Bool
  /-- Known-zero XMMs: `true` guarantees `c.readXmm x = 0` in every concrete run. -/
  xmmZero : RegMap Bool
  /-- Stack offsets `off` (relative to `rsp₀`) whose byte at `rsp₀ + off` was ever
  secret (either initially in `policy.base.stackSlots` or written with a secret value). -/
  secretStack : List Word
  /-- Stack offsets `off` (relative to `rsp₀`) whose byte at `rsp₀ + off` is currently
  guaranteed to equal `0` in every concrete run. -/
  zeroStack : List Word
  deriving BEq, Repr, Inhabited

namespace ZeroAbs

/-- Construct the entry abstract zeroization state from `policy`. -/
def ofPolicy (policy : ZeroPolicy) : ZeroAbs :=
  { ct := AbsState.ofPolicy (effectiveCtPolicy policy.base)
    gprEverSecret := (RegMap.ofGpr fun r => policy.base.gpr r == .secret).setGpr .rsp false
    xmmEverSecret := RegMap.ofXmm fun x => policy.base.xmm x == .secret
    gprZero := RegMap.const false
    xmmZero := RegMap.const false
    secretStack := initSecretStack policy.base
    zeroStack := [] }

/-- Every currently-secret GPR and XMM register is recorded in `gprEverSecret`/`xmmEverSecret`. -/
def secretCovered (abs : ZeroAbs) : Bool :=
  regMapAll2Het (fun sec ever => sec != .secret || ever) abs.ct.gpr abs.gprEverSecret &&
  regMapAll2Het (fun sec ever => sec != .secret || ever) abs.ct.xmm abs.xmmEverSecret

/-- Lattice ordering `a ≤ b` (`a` is at least as precise as `b`). -/
def le (a b : ZeroAbs) : Bool :=
  AbsState.le a.ct b.ct &&
  RegMap.all2 boolLe a.gprEverSecret b.gprEverSecret &&
  RegMap.all2 boolLe a.xmmEverSecret b.xmmEverSecret &&
  RegMap.all2 boolLe b.gprZero a.gprZero &&
  RegMap.all2 boolLe b.xmmZero a.xmmZero &&
  a.secretStack.all b.secretStack.contains &&
  b.zeroStack.all a.zeroStack.contains

/-- Lattice join (least upper bound) of two `ZeroAbs` states at a CFG merge point. -/
def join (a b : ZeroAbs) : ZeroAbs :=
  { ct := AbsState.join a.ct b.ct
    gprEverSecret := RegMap.zipWith (· || ·) a.gprEverSecret b.gprEverSecret
    xmmEverSecret := RegMap.zipWith (· || ·) a.xmmEverSecret b.xmmEverSecret
    gprZero := RegMap.zipWith (· && ·) a.gprZero b.gprZero
    xmmZero := RegMap.zipWith (· && ·) a.xmmZero b.xmmZero
    secretStack := b.secretStack.foldl (fun s off => insertDedup off s) a.secretStack
    zeroStack := a.zeroStack.filter b.zeroStack.contains }

/-- Conservative overlay update for storing `len` bytes of `valSec` at stack offset `off`. -/
def recordStackWrite (abs : ZeroAbs) (off : Word) (len : Nat) (valSec : Sec) : ZeroAbs :=
  let secretStack' :=
    match valSec with
    | .pub => abs.secretStack
    | .secret => (byteOffsets off len).foldl (fun s o => insertDedup o s) abs.secretStack
  let zeroStack' := abs.zeroStack.filter fun o => !inByteRange off len o
  { abs with secretStack := secretStack', zeroStack := zeroStack' }

/-- Conservative overlay update for storing to a general (non-stack-offset) address:
clears `zeroStack` conservatively in case of aliasing. -/
def recordGeneralWrite (abs : ZeroAbs) : ZeroAbs :=
  { abs with zeroStack := [] }

/-- Conservative overlay update for storing `len` bytes of `valSec` at `addr`. -/
def recordMemWrite (beforeCt : AbsState) (abs : ZeroAbs) (addr : MemAddr)
    (len : Nat) (valSec : Sec) : ZeroAbs :=
  match beforeCt.memAddrStackOff addr with
  | some off => abs.recordStackWrite off len valSec
  | none => abs.recordGeneralWrite

end ZeroAbs

/-! ## Violation Witnesses -/

/-- Exact category of an exit-path zeroization violation. -/
inductive ZeroViolationKind where
  /-- A secret-tainted GPR was not zeroed before top-level `ret`. -/
  | unzeroedGpr (reg : GPR)
  /-- A secret-tainted XMM register was not zeroed before top-level `ret`. -/
  | unzeroedXmm (reg : XMM)
  /-- A secret-tainted stack spill byte at `rsp₀ + off` was not zeroed before top-level `ret`. -/
  | unzeroedStackSlot (offsetFromRsp0 : Word)
  /-- Underlying constant-time violation (secret address, secret branch, var-time op, etc.). -/
  | ctViolation (kind : ViolationKind)
  /-- Secret spill via `push` or `[rsp/rbp + disp]` while stack pointer offset is untracked. -/
  | untrackableStackSpill
  /-- Stack pointer (`rsp`) or return slot was untracked at `ret`. -/
  | untrackableReturn
  /-- Byte offset failed to decode as a valid x86-64 instruction. -/
  | decodeFailure
  /-- Branch/call/fallthrough target fell outside `text`. -/
  | targetOutOfBounds (targetOff : Nat)
  /-- Fixpoint solver did not converge within the step budget. -/
  | nonConvergent
  deriving BEq, Repr, Inhabited

/-- Structured diagnostic witness pinpointing an exit-path zeroization failure. -/
structure ZeroViolation where
  offset : Nat
  rip : Word
  operation : Option Decode.Operation := none
  kind : ZeroViolationKind
  deriving BEq, Repr, Inhabited

/-! ## Linear Transfer Helpers & Zeroing-Idiom Recognition -/

/-- Output security level of a non-control row `o` applied to `args`, matching
`Ct.checkLinearOp`. -/
def linearOutSec (ct : AbsState) (o : Op) (args : List Arg) : Sec :=
  let d := desc o
  match d.vecSem with
  | some _ =>
      if isVecSelfZero o args then .pub
      else readSlotsSec ct d.slots args
  | none =>
      let slotSec := readSlotsSec ct d.slots args
      let impSec := readImplicitsSec ct d.implicit
      let flagInSec := readFlagsSec ct d.flagsIn
      let popSec :=
        match d.stack with
        | .pop =>
            match ct.spOff.getGpr .rsp with
            | some curSp => ct.readStackSec curSp 8
            | none => ct.anyMemSec
        | .push | .none => .pub
      let inSec := slotSec.join (impSec.join (flagInSec.join popSec))
      if isScalarSelfZero o args then .pub
      else inSec

/-- Check whether any written memory operand lacks both a statically tracked stack offset
(`memAddrStackOff`) and stack-disjoint buffer provenance (`memAddrInDisjointBuf`), so
storing a secret value through it could alias `[rsp₀ - stackReserve, rsp₀)`. -/
def hasUntrackableStackMemWrite (ct : AbsState) (isVec : Bool) : List Slot → List Arg → Bool
  | slot :: slots, arg :: args =>
      let len := if isVec then slot.bytes else slot.width.bytes
      let bad :=
        match slot.role, arg with
        | .write, .mem addr | .readWrite, .mem addr =>
            (ct.memAddrStackOff addr).isNone && !(ct.memAddrInDisjointBuf addr len)
        | _, _ => false
      bad || hasUntrackableStackMemWrite ct isVec slots args
  | _, _ => false

/-- Overlay update for one scalar argument write (`write`/`readWrite`). -/
def writeScalarArgOverlay (beforeCt : AbsState) (outSec : Sec) (abs : ZeroAbs)
    (slot : Slot) (arg : Arg) : ZeroAbs :=
  match arg with
  | .reg r => { abs with gprZero := abs.gprZero.setGpr r false }
  | .mem addr => abs.recordMemWrite beforeCt addr slot.width.bytes outSec
  | .xmm _ | .imm _ => abs

/-- Overlay update for all scalar output slots. -/
def writeScalarSlotsOverlay (beforeCt : AbsState) (outSec : Sec) :
    ZeroAbs → List Slot → List Arg → ZeroAbs
  | abs, slot :: slots, arg :: args =>
      let abs' := match slot.role with
        | .write | .readWrite => writeScalarArgOverlay beforeCt outSec abs slot arg
        | .read | .address => abs
      writeScalarSlotsOverlay beforeCt outSec abs' slots args
  | abs, _, _ => abs

/-- Overlay update for one vector argument write (`write`/`readWrite`). -/
def writeVecArgOverlay (beforeCt : AbsState) (outSec : Sec) (abs : ZeroAbs)
    (slot : Slot) (arg : Arg) : ZeroAbs :=
  match arg with
  | .xmm x => { abs with xmmZero := abs.xmmZero.setXmm x false }
  | .reg r => { abs with gprZero := abs.gprZero.setGpr r false }
  | .mem addr => abs.recordMemWrite beforeCt addr slot.bytes outSec
  | .imm _ => abs

/-- Overlay update for all vector output slots. -/
def writeVecSlotsOverlay (beforeCt : AbsState) (outSec : Sec) :
    ZeroAbs → List Slot → List Arg → ZeroAbs
  | abs, slot :: slots, arg :: args =>
      let abs' := match slot.role with
        | .write | .readWrite => writeVecArgOverlay beforeCt outSec abs slot arg
        | .read | .address => abs
      writeVecSlotsOverlay beforeCt outSec abs' slots args
  | abs, _, _ => abs

/-- Overlay update clearing `gprZero` for all written implicit GPRs. -/
def writeImplicitsOverlay : ZeroAbs → List Implicit → ZeroAbs
  | abs, [] => abs
  | abs, imp :: imps =>
      let abs' := if imp.role.writes then { abs with gprZero := abs.gprZero.setGpr imp.reg false } else abs
      writeImplicitsOverlay abs' imps

/-- Recognize GPR zeroing idioms (`xor/sub r32/64, r32/64`, `mov r32/64, 0`, `mov r32/64, rZero`). -/
def applyZeroGprIdiom (before after : ZeroAbs) (o : Op) (args : List Arg) : ZeroAbs :=
  if isScalarSelfZero o args then
    match args with
    | [.reg r, .reg _] => { after with gprZero := after.gprZero.setGpr r true }
    | _ => after
  else if o.mn == .mov && (o.w == .w32 || o.w == .w64) then
    match args with
    | [.reg dst, .imm imm] =>
        if (o.form == .OI || o.form == .MI) && imm == 0 then
          { after with gprZero := after.gprZero.setGpr dst true }
        else after
    | [.reg dst, .reg src] =>
        if (o.form == .MR || o.form == .RM) && before.gprZero.getGpr src then
          { after with gprZero := after.gprZero.setGpr dst true }
        else after
    | _ => after
  else after

/-- Recognize XMM zeroing idioms (`pxor xmm, xmm`, `movdqa xmm, xmmZero`). -/
def applyZeroXmmIdiom (before after : ZeroAbs) (o : Op) (args : List Arg) : ZeroAbs :=
  if isVecSelfZero o args then
    match args with
    | [.xmm x, .xmm _] => { after with xmmZero := after.xmmZero.setXmm x true }
    | _ => after
  else if o.mn == .movdqa then
    match args with
    | [.xmm dst, .xmm src] =>
        if before.xmmZero.getXmm src then
          { after with xmmZero := after.xmmZero.setXmm dst true }
        else after
    | _ => after
  else after

/-- Recognize stack-slot zeroing idioms (`mov [sp+off], 0`, `mov [sp+off], rZero`,
`movdqu [sp+off], xmmZero`). -/
def applyZeroStackIdiom (before after : ZeroAbs) (o : Op) (args : List Arg) : ZeroAbs :=
  match args with
  | [.mem addr, .imm imm] =>
      if o.mn == .mov && o.form == .MI && imm == 0 then
        match before.ct.memAddrStackOff addr with
        | some off =>
            { after with
              zeroStack := (byteOffsets off o.w.bytes).foldl (fun s p => insertDedup p s) after.zeroStack }
        | none => after
      else after
  | [.mem addr, .reg src] =>
      if o.mn == .mov && o.form == .MR && before.gprZero.getGpr src then
        match before.ct.memAddrStackOff addr with
        | some off =>
            { after with
              zeroStack := (byteOffsets off o.w.bytes).foldl (fun s p => insertDedup p s) after.zeroStack }
        | none => after
      else after
  | [.mem addr, .xmm src] =>
      if o.mn == .movdqu && o.form == .MR && before.xmmZero.getXmm src then
        match before.ct.memAddrStackOff addr with
        | some off =>
            { after with
              zeroStack := (byteOffsets off 16).foldl (fun s p => insertDedup p s) after.zeroStack }
        | none => after
      else after
  | _ => after

/-- Apply all verified zeroing-idiom refinements. -/
def applyZeroIdiom (before after : ZeroAbs) (o : Op) (args : List Arg) : ZeroAbs :=
  let a1 := applyZeroGprIdiom before after o args
  let a2 := applyZeroXmmIdiom before a1 o args
  applyZeroStackIdiom before a2 o args

/-- Complete overlay transfer for a non-control linear row `o` applied to `args`,
paired with the validated post-CT state `ctPost`. -/
def stepLinearOverlay (abs : ZeroAbs) (ctPost : AbsState) (o : Op) (args : List Arg) : ZeroAbs :=
  let d := desc o
  let outSec := linearOutSec abs.ct o args
  let base : ZeroAbs :=
    { abs with
      ct := ctPost
      gprEverSecret := regMapZipWithHet (fun ever sec => ever || (sec == .secret)) abs.gprEverSecret ctPost.gpr
      xmmEverSecret := regMapZipWithHet (fun ever sec => ever || (sec == .secret)) abs.xmmEverSecret ctPost.xmm }
  let afterGen :=
    match d.vecSem with
    | some _ => writeVecSlotsOverlay abs.ct outSec base d.slots args
    | none =>
        let staged :=
          match d.stack with
          | .push =>
              let afterWrite :=
                match abs.ct.spOff.getGpr .rsp with
                | some curSp => base.recordStackWrite (curSp - 8) 8 outSec
                | none => base.recordGeneralWrite
              { afterWrite with gprZero := afterWrite.gprZero.setGpr .rsp false }
          | .pop =>
              { base with gprZero := base.gprZero.setGpr .rsp false }
          | .none => base
        let afterSlots := writeScalarSlotsOverlay abs.ct outSec staged d.slots args
        writeImplicitsOverlay afterSlots d.implicit
  applyZeroIdiom abs afterGen o args

/-! ## Exit-Path Obligation Check & Single-Instruction Transfer -/

/-- Verify that every non-exempt secret-tainted GPR, XMM register, and stack spill byte
has been explicitly zeroed before returning to the caller. -/
def checkExitObligation (policy : ZeroPolicy) (abs : ZeroAbs) : Option ZeroViolationKind :=
  let badGpr := allGprs.find? fun r =>
    r != .rsp &&
    abs.gprEverSecret.getGpr r &&
    !(policy.allowedSecretOutGprs.contains r) &&
    !(abs.gprZero.getGpr r)
  match badGpr with
  | some r => some (.unzeroedGpr r)
  | none =>
      let badXmm := allXmms.find? fun x =>
        abs.xmmEverSecret.getXmm x &&
        !(policy.allowedSecretOutXmms.contains x) &&
        !(abs.xmmZero.getXmm x)
      match badXmm with
      | some x => some (.unzeroedXmm x)
      | none =>
          let badStack := abs.secretStack.find? fun off => !(abs.zeroStack.contains off)
          match badStack with
          | some off => some (.unzeroedStackSlot off)
          | none => none

/-- Post-state successors emitted by checking one decoded instruction under `ZeroAbs`. -/
abbrev ZeroStepSuccs := List (Nat × ZeroAbs)

/-- Overlay post-state for a direct relative `call` with validated CT post-state `ctPost`. -/
def callPostOverlay (abs : ZeroAbs) (ctPost : AbsState) : ZeroAbs :=
  let afterWrite :=
    match abs.ct.spOff.getGpr .rsp with
    | some curSp => abs.recordStackWrite (curSp - 8) 8 .pub
    | none => abs.recordGeneralWrite
  { afterWrite with
    ct := ctPost
    gprZero := afterWrite.gprZero.setGpr .rsp false }

/-- Check a non-control linear instruction for both CT safety and exit-path zeroization. -/
def checkZeroLinear (textSize : Nat) (off : Nat) (rip : Word)
    (abs : ZeroAbs) (o : Op) (args : List Arg) (decodedLen : Nat) :
    Except ZeroViolation ZeroStepSuccs :=
  let nextOff := off + decodedLen
  let mkErr (k : ZeroViolationKind) : ZeroViolation :=
    { offset := off, rip, operation := some (.op o args), kind := k }
  match checkLinearOp off rip abs.ct o args with
  | .error e => .error (mkErr (.ctViolation e.kind))
  | .ok ctPost =>
      if !(nextOff < textSize) then
        .error (mkErr (.targetOutOfBounds nextOff))
      else
        let d := desc o
        let outSec := linearOutSec abs.ct o args
        if outSec == .secret && d.vecSem.isNone && d.stack == .push && (abs.ct.spOff.getGpr .rsp).isNone then
          .error (mkErr .untrackableStackSpill)
        else if outSec == .secret && hasUntrackableStackMemWrite abs.ct d.vecSem.isSome d.slots args then
          .error (mkErr .untrackableStackSpill)
        else
          .ok [(nextOff, stepLinearOverlay abs ctPost o args)]

/-- Check one decoded instruction for both constant-time safety and exit-path zeroization. -/
def checkZeroInstr (policy : ZeroPolicy) (textSize : Nat) (off : Nat) (rip : Word)
    (abs : ZeroAbs) (decoded : Decode.Decoded) : Except ZeroViolation ZeroStepSuccs :=
  let mkErr (k : ZeroViolationKind) : ZeroViolation :=
    { offset := off, rip, operation := some decoded.operation, kind := k }
  match decoded.operation with
  | .op o args =>
      match o.mn, args with
      | .call, [.imm displacement] =>
          match checkInstr textSize off rip abs.ct decoded with
          | .error e => .error (mkErr (.ctViolation e.kind))
          | .ok [(targetOff, ctPost)] =>
              .ok [(targetOff, callPostOverlay abs ctPost)]
          | .ok _ => .error (mkErr (.targetOutOfBounds (relTargetOff off decoded.length displacement)))
      | .jmp, [.imm _] =>
          match checkInstr textSize off rip abs.ct decoded with
          | .error e => .error (mkErr (.ctViolation e.kind))
          | .ok [(targetOff, ctPost)] =>
              .ok [(targetOff, { abs with ct := ctPost })]
          | .ok _ => .error (mkErr .decodeFailure)
      | .jcc _, [.imm _] =>
          match checkInstr textSize off rip abs.ct decoded with
          | .error e => .error (mkErr (.ctViolation e.kind))
          | .ok [(takenOff, ctTaken), (fallOff, ctFall)] =>
              .ok [(takenOff, { abs with ct := ctTaken }), (fallOff, { abs with ct := ctFall })]
          | .ok _ => .error (mkErr .decodeFailure)
      | .ret, [] =>
          match checkInstr textSize off rip abs.ct decoded with
          | .error e => .error (mkErr (.ctViolation e.kind))
          | .ok [] =>
              match checkExitObligation policy abs with
              | some viol => .error (mkErr viol)
              | none => .ok []
          | .ok [(retOff, ctPost)] =>
              .ok [(retOff, { abs with ct := ctPost, gprZero := abs.gprZero.setGpr .rsp false })]
          | .ok _ => .error (mkErr .untrackableReturn)
      | _, _ => checkZeroLinear textSize off rip abs o args decoded.length

/-! ## Invariant Map, Local Certificate Verifier & Fixpoint Solver -/

/-- Map from reachable instruction offsets to their abstract zeroization invariants. -/
abbrev ZeroInvMap := List (Nat × ZeroAbs)

def ZeroInvMap.lookup (inv : ZeroInvMap) (off : Nat) : Option ZeroAbs :=
  (inv.find? (fun entry => entry.1 == off)).map (·.2)

def ZeroInvMap.insert (inv : ZeroInvMap) (off : Nat) (abs : ZeroAbs) : ZeroInvMap :=
  match inv with
  | [] => [(off, abs)]
  | (k, v) :: rest =>
      if k == off then (k, abs) :: rest
      else (k, v) :: ZeroInvMap.insert rest off abs

/-- Decidable local certificate checker verifying that `inv` is a sound inductive
exit-path zeroization invariant map for `(text, textBase, entryOff, policy)`. -/
def checkZeroInvariants (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : ZeroPolicy) (inv : ZeroInvMap) : Bool :=
  decide (text.size < UInt64.size) &&
  decide (entryOff < text.size) &&
  match inv.lookup entryOff with
  | none => false
  | some entryAbs =>
      ZeroAbs.le (ZeroAbs.ofPolicy policy) entryAbs &&
      inv.all fun (off, abs) =>
        decide (off < text.size) &&
        abs.secretCovered &&
        match Decode.decodeAt text off with
        | none => false
        | some decoded =>
            match checkZeroInstr policy text.size off (textBase + UInt64.ofNat off) abs decoded with
            | .error _ => false
            | .ok succs =>
                succs.all fun (succOff, succAbs) =>
                  match inv.lookup succOff with
                  | none => false
                  | some targetAbs => ZeroAbs.le succAbs targetAbs

/-- Bounded monotone worklist abstract interpreter computing a post-fixpoint
`ZeroInvMap` or returning the first concrete `ZeroViolation` witness. -/
def solveZeroLoop (policy : ZeroPolicy) (text : ByteArray) (textBase : Word) :
    Nat → List Nat → ZeroInvMap → Except ZeroViolation ZeroInvMap
  | _, [], inv => pure inv
  | 0, off :: _, _ =>
      throw { offset := off, rip := textBase + UInt64.ofNat off, kind := .nonConvergent }
  | fuel + 1, off :: rest, inv => do
      let rip := textBase + UInt64.ofNat off
      if !(off < text.size) then
        throw { offset := off, rip, kind := .targetOutOfBounds off }
      let some abs := inv.lookup off
        | throw { offset := off, rip, kind := .targetOutOfBounds off }
      let some decoded := Decode.decodeAt text off
        | throw { offset := off, rip, kind := .decodeFailure }
      let succs ← checkZeroInstr policy text.size off rip abs decoded
      let (inv', work') := succs.foldl (init := (inv, rest)) fun (accInv, accWork) (sOff, sAbs) =>
        match accInv.lookup sOff with
        | none => (accInv.insert sOff sAbs, sOff :: accWork)
        | some existing =>
            if ZeroAbs.le sAbs existing then (accInv, accWork)
            else (accInv.insert sOff (ZeroAbs.join existing sAbs), sOff :: accWork)
      solveZeroLoop policy text textBase fuel work' inv'

/-- Default step budget for the exit-path zeroization fixpoint solver. -/
def defaultZeroBudget (textSize : Nat) : Nat :=
  max 256 (textSize * 32)

/-- Verified exit-path zeroization certificate carrying the checked `ZeroInvMap`. -/
structure ZeroCert where
  inv : ZeroInvMap
  deriving Repr

/-- Verify compiled x86-64 machine code bytes `(text, textBase, entryOff)` for
exit-path zeroization under `policy`, returning either a `ZeroCert` or the first
`ZeroViolation` witness. -/
def verifyExitZeroizeBytes (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : ZeroPolicy) (maxSteps : Nat := defaultZeroBudget text.size) :
    Except ZeroViolation ZeroCert := do
  if !(text.size < UInt64.size && entryOff < text.size) then
    throw { offset := entryOff, rip := textBase + UInt64.ofNat entryOff,
            kind := .targetOutOfBounds entryOff }
  let initInv : ZeroInvMap := [(entryOff, ZeroAbs.ofPolicy policy)]
  let inv ← solveZeroLoop policy text textBase maxSteps [entryOff] initInv
  if checkZeroInvariants text textBase entryOff policy inv then
    pure { inv }
  else
    throw { offset := entryOff, rip := textBase + UInt64.ofNat entryOff, kind := .nonConvergent }

/-- Boolean exit-path zeroization verifier on compiled x86-64 machine code bytes. -/
def checkExitZeroize (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : ZeroPolicy) : Bool :=
  (verifyExitZeroizeBytes text textBase entryOff policy).isOk

/-- Verify an `X86.Checked` program by encoding it to x86-64 machine code and
running `verifyExitZeroizeBytes`. -/
def verifyExitZeroizeProgram (checked : Checked) (textBase : Word) (policy : ZeroPolicy)
    (maxSteps? : Option Nat := none) : Except (Encode.Error ⊕ ZeroViolation) ZeroCert := do
  let output ← (Encode.encode checked).mapError Sum.inl
  let entryOff := output.blockOffsets[checked.program.entry.toNat]?.getD 0
  let budget := maxSteps?.getD (defaultZeroBudget output.text.size)
  (verifyExitZeroizeBytes output.text textBase entryOff policy budget).mapError Sum.inr

/-- Boolean exit-path zeroization verifier on an `X86.Checked` program. -/
def checkExitZeroizeProgram (checked : Checked) (textBase : Word) (policy : ZeroPolicy) : Bool :=
  (verifyExitZeroizeProgram checked textBase policy).isOk

/-- Boolean exit-path zeroization verifier on a single `X86.Block` wrapped as a
1-block `X86.Program`. -/
def checkExitZeroizeBlock (block : Block) (textBase : Word) (policy : ZeroPolicy) : Bool :=
  let prog : Program := { entry := 0, blocks := #[block] }
  match prog.check with
  | .error _ => false
  | .ok checked => checkExitZeroizeProgram checked textBase policy

/-! ## Concrete 2-Execution Semantics & Zero-Remanence Specification -/

/-- Initial low-equivalence precondition for 2-execution exit-path zeroization.
Uses `effectiveCtPolicy policy.base` so explicit `.secret` stack slots or regions
are permitted to differ arbitrarily between `s₁` and `s₂`. -/
abbrev ZeroInitialLowEquiv (policy : ZeroPolicy) (textBase : Word) (entryOff : Nat)
    (returnRip rsp₀ : Word) (s₁ s₂ : ByteEval.State) : Prop :=
  InitialLowEquiv (effectiveCtPolicy policy.base) textBase entryOff returnRip rsp₀ s₁ s₂

/-- Concrete 2-execution trace of `(text, textBase)` executing in lockstep via
`ByteEval.step` until both runs reach `returnRip`, recording every visited state pair. -/
inductive ReachesReturn2 (text : ByteArray) (textBase returnRip : Word) :
    Nat → ByteEval.State → ByteEval.State → ByteEval.State → ByteEval.State →
    List (ByteEval.State × ByteEval.State) → Prop where
  | done {fuel : Nat} {s₁ s₂ : ByteEval.State}
      (hr₁ : s₁.rip = returnRip) (hr₂ : s₂.rip = returnRip) :
      ReachesReturn2 text textBase returnRip (fuel + 1) s₁ s₂ s₁ s₂ [(s₁, s₂)]
  | step {fuel : Nat} {s₁ s₂ n₁ n₂ f₁ f₂ : ByteEval.State} {rest}
      (hne₁ : s₁.rip ≠ returnRip) (hne₂ : s₂.rip ≠ returnRip)
      (hstep₁ : ByteEval.step text textBase s₁ = .ok n₁)
      (hstep₂ : ByteEval.step text textBase s₂ = .ok n₂)
      (hrest : ReachesReturn2 text textBase returnRip fuel n₁ n₂ f₁ f₂ rest) :
      ReachesReturn2 text textBase returnRip (fuel + 1) s₁ s₂ f₁ f₂ ((s₁, s₂) :: rest)

/-- Consecutive transition `(s₁, s₂) → (n₁, n₂)` appearing in a 2-execution state trace. -/
inductive StepInTrace (s₁ s₂ n₁ n₂ : ByteEval.State) :
    List (ByteEval.State × ByteEval.State) → Prop where
  | head {rest} :
      StepInTrace s₁ s₂ n₁ n₂ ((s₁, s₂) :: (n₁, n₂) :: rest)
  | tail {hd rest} :
      StepInTrace s₁ s₂ n₁ n₂ rest →
      StepInTrace s₁ s₂ n₁ n₂ (hd :: rest)

/-- Concrete 2-execution exit-path zero-remanence guarantee (no abstract-state
existentials):
1. Bit-identical constant-time microarchitectural traces `runTrace`;
2. Every non-exempt GPR `r ≠ .rsp` agrees in `(final₁, final₂)`, and equals `0` in both
   runs whenever `r` was initially `.secret` or ever held differing values along `states`;
3. Every non-exempt XMM `x` agrees in `(final₁, final₂)`, and equals `0` in both runs
   whenever `x` was initially `.secret` or ever held differing values along `states`;
4. Every byte in an initially `.secret` `policy.base.stackSlots` entry equals `0` in both
   `final₁` and `final₂`;
5. Every stack-window byte `rsp₀ + off` in `[rsp₀ - stackReserve, rsp₀)` written with
   differing bytes by any step along `states` equals `0` in both `final₁` and `final₂`. -/
structure ExitZeroRemanence (policy : ZeroPolicy) (text : ByteArray)
    (textBase returnRip rsp₀ : Word) (fuel : Nat)
    (s₁ s₂ final₁ final₂ : ByteEval.State)
    (states : List (ByteEval.State × ByteEval.State)) : Prop where
  ctTraceEq :
    runTrace text textBase returnRip fuel s₁ = runTrace text textBase returnRip fuel s₂
  gprZeroRemanence :
    ∀ r : GPR, r ≠ .rsp → policy.allowedSecretOutGprs.contains r = false →
      final₁.core.readReg r = final₂.core.readReg r ∧
      ((policy.base.gpr r = .secret ∨ ∃ p ∈ states, p.1.core.readReg r ≠ p.2.core.readReg r) →
        final₁.core.readReg r = 0 ∧ final₂.core.readReg r = 0)
  xmmZeroRemanence :
    ∀ x : XMM, policy.allowedSecretOutXmms.contains x = false →
      final₁.core.readXmm x = final₂.core.readXmm x ∧
      ((policy.base.xmm x = .secret ∨ ∃ p ∈ states, p.1.core.readXmm x ≠ p.2.core.readXmm x) →
        final₁.core.readXmm x = 0 ∧ final₂.core.readXmm x = 0)
  initSecretStackZero :
    ∀ slot ∈ policy.base.stackSlots, slot.2.2 = .secret →
      ∀ i < slot.2.1,
        final₁.core.memory.bytes (rsp₀ + (slot.1 + UInt64.ofNat i)) = 0 ∧
        final₂.core.memory.bytes (rsp₀ + (slot.1 + UInt64.ofNat i)) = 0
  dynamicStackSpillZero :
    ∀ off : Word,
      inByteRange (0 - UInt64.ofNat policy.base.stackReserve) policy.base.stackReserve off = true →
      (∃ s₁' s₂' n₁' n₂',
        StepInTrace s₁' s₂' n₁' n₂' states ∧
        s₁'.core.memory.bytes (rsp₀ + off) = s₂'.core.memory.bytes (rsp₀ + off) ∧
        n₁'.core.memory.bytes (rsp₀ + off) ≠ n₂'.core.memory.bytes (rsp₀ + off)) →
      final₁.core.memory.bytes (rsp₀ + off) = 0 ∧
      final₂.core.memory.bytes (rsp₀ + off) = 0

/-! ## Proof Infrastructure -/

/-- Single-run concrete zeroization invariant for `ZeroAbs` overlay fields. -/
structure ZeroConcreteSingle (abs : ZeroAbs) (rsp₀ : Word) (c : Core) : Prop where
  gprZero : ∀ r : GPR, abs.gprZero.getGpr r = true → c.readReg r = 0
  xmmZero : ∀ x : XMM, abs.xmmZero.getXmm x = true → c.readXmm x = 0
  zeroStack : ∀ off ∈ abs.zeroStack, c.memory.bytes (rsp₀ + off) = 0

/-- Monotonicity of ever-secret tracking across transitions and lattice steps. -/
structure EverSecretLe (a b : ZeroAbs) : Prop where
  gpr : ∀ r : GPR, a.gprEverSecret.getGpr r = true → b.gprEverSecret.getGpr r = true
  xmm : ∀ x : XMM, a.xmmEverSecret.getXmm x = true → b.xmmEverSecret.getXmm x = true
  stack : ∀ off ∈ a.secretStack, off ∈ b.secretStack

private theorem EverSecretLe.refl (a : ZeroAbs) : EverSecretLe a a :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem EverSecretLe.trans {a b c : ZeroAbs}
    (h1 : EverSecretLe a b) (h2 : EverSecretLe b c) : EverSecretLe a c :=
  ⟨fun r h => h2.gpr r (h1.gpr r h),
   fun x h => h2.xmm x (h1.xmm x h),
   fun o h => h2.stack o (h1.stack o h)⟩

private theorem mem_allGprs (r : GPR) : r ∈ allGprs := by
  cases r <;> simp [allGprs]

private theorem mem_allXmms (x : XMM) : x ∈ allXmms := by
  cases x <;> simp [allXmms]

private theorem bool_le_true {a b : Bool} (hle : boolLe a b = true) (ha : a = true) : b = true := by
  cases a <;> cases b <;> simp_all [boolLe]

private theorem regMapAll2Het_getGpr {p : α → β → Bool} {a : RegMap α} {b : RegMap β}
    (h : regMapAll2Het p a b = true) (r : GPR) : p (a.getGpr r) (b.getGpr r) = true := by
  simp only [regMapAll2Het, Bool.and_eq_true] at h
  cases r <;> simp [RegMap.getGpr, h]

private theorem regMapAll2Het_getXmm {p : α → β → Bool} {a : RegMap α} {b : RegMap β}
    (h : regMapAll2Het p a b = true) (x : XMM) : p (a.getXmm x) (b.getXmm x) = true := by
  simp only [regMapAll2Het, Bool.and_eq_true] at h
  cases x <;> simp [RegMap.getXmm, h]

private theorem mem_insertDedup_self {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    x ∈ insertDedup x xs := by
  unfold insertDedup
  split
  · rename_i hc; exact List.contains_iff_mem.mp hc
  · exact List.mem_cons_self

private theorem mem_insertDedup_of_mem {α : Type} [BEq α] [LawfulBEq α] {x y : α} {xs : List α}
    (h : y ∈ xs) : y ∈ insertDedup x xs := by
  unfold insertDedup
  split
  · exact h
  · exact List.mem_cons_of_mem x h

private theorem mem_foldl_insertDedup_iff {α : Type} [BEq α] [LawfulBEq α]
    (ys xs : List α) (z : α) :
    z ∈ ys.foldl (fun s o => insertDedup o s) xs ↔ z ∈ xs ∨ z ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y yt ih =>
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih (insertDedup y xs)]
      constructor
      · rintro (h | h)
        · unfold insertDedup at h
          split at h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h'
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (mem_insertDedup_of_mem h)
        · exact Or.inl (mem_insertDedup_self z xs)
        · exact Or.inr h

private theorem inByteRange_shift (base a off : Word) (len : Nat) :
    inByteRange (base + off) len (base + a) = inByteRange off len a := by
  unfold inByteRange
  have hsub : (base + a) - (base + off) = a - off := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have hb := base.toBitVec.isLt
    have ha := a.toBitVec.isLt
    have ho := off.toBitVec.isLt
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
    omega
  rw [hsub]

private theorem mem_byteOffsets_of_inByteRange {base off : Word} {len : Nat}
    (h : inByteRange base len off = true) : off ∈ byteOffsets base len := by
  unfold inByteRange at h
  simp only [decide_eq_true_eq] at h
  unfold byteOffsets
  refine List.mem_map.mpr ⟨(off - base).toNat, List.mem_range.mpr h, ?_⟩
  rw [word_ofNat_toNat, word_add_sub_cancel_right]

private theorem mem_initSecretStack_of_slot {policy : CtPolicy} {slot : Word × Nat × Sec}
    (hslot : slot ∈ policy.stackSlots) (hsec : slot.2.2 = .secret)
    {i : Nat} (hi : i < slot.2.1) :
    slot.1 + UInt64.ofNat i ∈ initSecretStack policy := by
  unfold initSecretStack
  have hfold : ∀ (slots : List (Word × Nat × Sec)) (acc : List Word),
      (∀ z ∈ acc, z ∈ slots.foldl (fun a s =>
        if s.2.2 == .secret then (byteOffsets s.1 s.2.1).foldl (fun st o => insertDedup o st) a
        else a) acc) ∧
      (slot ∈ slots → slot.1 + UInt64.ofNat i ∈ slots.foldl (fun a s =>
        if s.2.2 == .secret then (byteOffsets s.1 s.2.1).foldl (fun st o => insertDedup o st) a
        else a) acc) := by
    intro slots
    induction slots with
    | nil =>
        intro acc
        exact ⟨fun _ hz => hz, fun h => by cases h⟩
    | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons]
        let acc' := if hd.2.2 == .secret then
          (byteOffsets hd.1 hd.2.1).foldl (fun st o => insertDedup o st) acc
          else acc
        have hstep : ∀ z ∈ acc, z ∈ acc' := by
          intro z hz
          dsimp only [acc']
          split
          · exact (mem_foldl_insertDedup_iff _ _ _).mpr (Or.inl hz)
          · exact hz
        obtain ⟨hpres, hmem⟩ := ih acc'
        refine ⟨fun z hz => hpres z (hstep z hz), fun h => ?_⟩
        rcases List.mem_cons.mp h with rfl | htl
        · apply hpres
          dsimp only [acc']
          simp only [hsec, beq_self_eq_true, ↓reduceIte]
          apply (mem_foldl_insertDedup_iff _ _ _).mpr
          exact Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
        · exact hmem htl
  exact (hfold policy.stackSlots []).2 hslot

private theorem zeroInvMap_lookup_mem {inv : ZeroInvMap} {off : Nat} {abs : ZeroAbs}
    (h : inv.lookup off = some abs) : (off, abs) ∈ inv := by
  unfold ZeroInvMap.lookup at h
  cases hf : inv.find? (fun entry => entry.1 == off) with
  | none => simp [hf] at h
  | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have hfst : p.1 = off := beq_iff_eq.mp hpred
      rcases p with ⟨k, v⟩
      dsimp only at h hfst
      subst h; subst hfst
      exact hmem

private theorem zeroAbs_le_ct {a b : ZeroAbs} (hle : ZeroAbs.le a b = true) :
    AbsState.le a.ct b.ct = true := by
  unfold ZeroAbs.le at hle
  simp only [Bool.and_eq_true] at hle
  exact hle.1.1.1.1.1.1

private theorem zeroConcreteSingle_mono {a b : ZeroAbs} {rsp₀ : Word} {c : Core}
    (hle : ZeroAbs.le a b = true) (hc : ZeroConcreteSingle a rsp₀ c) :
    ZeroConcreteSingle b rsp₀ c := by
  unfold ZeroAbs.le at hle
  simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hgz⟩, hxz⟩, _⟩, hzs⟩ := hle
  exact
    { gprZero := fun r hr => hc.gprZero r (bool_le_true (RegMap.all2_getGpr hgz r) hr)
      xmmZero := fun x hx => hc.xmmZero x (bool_le_true (RegMap.all2_getXmm hxz x) hx)
      zeroStack := fun o ho => hc.zeroStack o (List.contains_iff_mem.mp (hzs o ho)) }

private theorem everSecretLe_of_le {a b : ZeroAbs} (hle : ZeroAbs.le a b = true) :
    EverSecretLe a b := by
  unfold ZeroAbs.le at hle
  simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨⟨_, hge⟩, hxe⟩, _⟩, _⟩, hss⟩, _⟩ := hle
  exact
    { gpr := fun r hr => bool_le_true (RegMap.all2_getGpr hge r) hr
      xmm := fun x hx => bool_le_true (RegMap.all2_getXmm hxe x) hx
      stack := fun o ho => List.contains_iff_mem.mp (hss o ho) }

private theorem secretCovered_gpr {abs : ZeroAbs} (hcov : abs.secretCovered = true)
    {r : GPR} (hsec : abs.ct.gpr.getGpr r = .secret) :
    abs.gprEverSecret.getGpr r = true := by
  unfold ZeroAbs.secretCovered at hcov
  simp only [Bool.and_eq_true] at hcov
  have h := regMapAll2Het_getGpr hcov.1 r
  simp [hsec] at h
  exact h

private theorem secretCovered_xmm {abs : ZeroAbs} (hcov : abs.secretCovered = true)
    {x : XMM} (hsec : abs.ct.xmm.getXmm x = .secret) :
    abs.xmmEverSecret.getXmm x = true := by
  unfold ZeroAbs.secretCovered at hcov
  simp only [Bool.and_eq_true] at hcov
  have h := regMapAll2Het_getXmm hcov.2 x
  simp [hsec] at h
  exact h

private theorem zeroConcreteSingle_ofPolicy (policy : ZeroPolicy) (rsp₀ : Word) (c : Core) :
    ZeroConcreteSingle (ZeroAbs.ofPolicy policy) rsp₀ c :=
  { gprZero := fun r hr => by simp [ZeroAbs.ofPolicy] at hr
    xmmZero := fun x hx => by cases x <;> simp [ZeroAbs.ofPolicy, RegMap.const, RegMap.getXmm] at hx
    zeroStack := fun _ ho => by cases ho }

/-! ### Memory Write & Zero-Byte Lemmas -/

private theorem outside_of_inByteRange_false {addr a : Word} {len : Nat}
    (hlen : len < UInt64.size) (hout : inByteRange addr len a = false) :
    ∀ j < len, a ≠ addr + UInt64.ofNat j := by
  intro j hj heq
  subst heq
  unfold inByteRange at hout
  rw [word_add_sub_cancel_left, word_toNat_ofNat_lt (Nat.lt_trans hj hlen)] at hout
  simp [hj] at hout

private theorem write?_other_byte {m m' : Memory} {w : Width} {addr val a : Word}
    (hw : m.write? w addr val = .ok m')
    (hout : inByteRange addr w.bytes a = false) :
    m'.bytes a = m.bytes a :=
  ((write?_memWriteRel rfl hw hw (valSec := .pub) (fun _ => rfl)).outside a
    (outside_of_inByteRange_false (width_bytes_lt_u64 w) hout)).1

private theorem write128?_other_byte {m m' : Memory} {addr : Word} {val : Vec128} {a : Word}
    (hw : m.write128? addr val = .ok m')
    (hout : inByteRange addr 16 a = false) :
    m'.bytes a = m.bytes a :=
  ((write128?_memWriteRel rfl hw hw (valSec := .pub) (fun _ => rfl)).outside a
    (outside_of_inByteRange_false (by decide) hout)).1

private theorem write?_zero_byte {m m' : Memory} {w : Width} {addr : Word}
    (hw : m.write? w addr 0 = .ok m') :
    ∀ i < w.bytes, m'.bytes (addr + UInt64.ofNat i) = 0 := by
  unfold Memory.write? at hw
  split at hw
  · simp only [Except.ok.injEq] at hw
    subst hw
    intro i hi
    unfold Memory.write
    rw [Memory.writeLittle_bytes m addr 0 (width_bytes_le_8 w) hi]
    simp
  · cases hw

private theorem write128?_zero_byte {m m' : Memory} {addr : Word}
    (hw : m.write128? addr 0 = .ok m') :
    ∀ i < 16, m'.bytes (addr + UInt64.ofNat i) = 0 := by
  unfold Memory.write128? at hw
  split at hw
  · simp only [Except.ok.injEq] at hw
    subst hw
    intro i hi
    simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
    by_cases hlt : i < 8
    · have hne : ∀ k < 8, addr + UInt64.ofNat i ≠ (addr + 8) + UInt64.ofNat k := by
        intro k hk heq
        rw [word_add_8_ofNat] at heq
        have hnat := congrArg UInt64.toNat (word_add_left_cancel heq)
        have hsize : UInt64.size = 2 ^ 64 := rfl
        rw [word_toNat_ofNat_lt (by omega), word_toNat_ofNat_lt (by omega)] at hnat
        omega
      rw [Memory.writeLittle_bytes_outside _ _ _ _ 8 hne,
          Memory.writeLittle_bytes m addr (0 : Vec128).lo (by omega) hlt]
      simp [Vec128.lo]
    · have hi' : i - 8 < 8 := by omega
      have haddr : addr + UInt64.ofNat i = (addr + 8) + UInt64.ofNat (i - 8) := by
        rw [word_add_8_ofNat]
        have hjeq : 8 + (i - 8) = i := by omega
        rw [hjeq]
      rw [haddr, Memory.writeLittle_bytes _ (addr + 8) (0 : Vec128).hi (by omega) hi']
      simp [Vec128.hi]
  · cases hw

private theorem writeLittle_same_val_preserves_eq (m₁ m₂ : Memory) (addr val a : Word) (n : Nat)
    (heq : m₁.bytes a = m₂.bytes a) :
    (m₁.writeLittle addr val n).bytes a = (m₂.writeLittle addr val n).bytes a := by
  induction n with
  | zero => exact heq
  | succ k ih =>
      simp only [Memory.writeLittle, Memory.writeByte]
      split
      · rfl
      · exact ih

private theorem write?_same_val_preserves_eq {m₁ m₂ m₁' m₂' : Memory} {w : Width} {addr val a : Word}
    (hw₁ : m₁.write? w addr val = .ok m₁') (hw₂ : m₂.write? w addr val = .ok m₂')
    (heq : m₁.bytes a = m₂.bytes a) : m₁'.bytes a = m₂'.bytes a := by
  unfold Memory.write? at hw₁ hw₂
  split at hw₁
  · split at hw₂
    · simp only [Except.ok.injEq] at hw₁ hw₂
      subst hw₁; subst hw₂
      exact writeLittle_same_val_preserves_eq m₁ m₂ addr val a w.bytes heq
    · cases hw₂
  · cases hw₁

private theorem write128?_same_val_preserves_eq {m₁ m₂ m₁' m₂' : Memory} {addr : Word}
    {val : Vec128} {a : Word}
    (hw₁ : m₁.write128? addr val = .ok m₁') (hw₂ : m₂.write128? addr val = .ok m₂')
    (heq : m₁.bytes a = m₂.bytes a) : m₁'.bytes a = m₂'.bytes a := by
  unfold Memory.write128? at hw₁ hw₂
  split at hw₁
  · split at hw₂
    · simp only [Except.ok.injEq] at hw₁ hw₂
      subst hw₁; subst hw₂
      simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
      exact writeLittle_same_val_preserves_eq _ _ (addr + 8) val.hi a 8
        (writeLittle_same_val_preserves_eq m₁ m₂ addr val.lo a 8 heq)
    · cases hw₂
  · cases hw₁

private theorem memAddr_eval_of_stackOff_single {ct : AbsState} {rsp₀ off : Word}
    {c : Core} {addr : MemAddr}
    (hsp : ∀ r k, ct.spOff.getGpr r = some k → c.readReg r = rsp₀ + k)
    (hoff : ct.memAddrStackOff addr = some off) :
    addr.eval c = rsp₀ + off := by
  unfold AbsState.memAddrStackOff at hoff
  cases hb : addr.base with
  | none => simp [hb] at hoff
  | some b =>
      cases hi : addr.index with
      | some _ => simp [hb, hi] at hoff
      | none =>
          simp only [hb, hi] at hoff
          cases hgb : ct.spOff.getGpr b with
          | none => simp [hgb] at hoff
          | some baseOff =>
              simp only [hgb, Option.map_some, Option.some.injEq] at hoff
              subst hoff
              simp [MemAddr.eval, hb, hi, hsp b baseOff hgb, word_add_assoc]

private theorem memAddr_eval_of_stackOff {ct : AbsState} {textBase returnRip rsp₀ off : Word}
    {c₁ c₂ : Core} {addr : MemAddr}
    (hc : CoreLowEquiv ct textBase returnRip rsp₀ c₁ c₂)
    (hoff : ct.memAddrStackOff addr = some off) :
    addr.eval c₁ = rsp₀ + off ∧ addr.eval c₂ = rsp₀ + off :=
  ⟨memAddr_eval_of_stackOff_single (fun r k h => (hc.spOff r k h).1) hoff,
   memAddr_eval_of_stackOff_single (fun r k h => (hc.spOff r k h).2) hoff⟩

/-! ### `ZeroConcreteSingle` Preservation Lemmas -/

private theorem zeroConcreteSingle_recordStackWrite {abs : ZeroAbs} {rsp₀ off : Word}
    {w : Width} {val : Word} {valSec : Sec} {c : Core} {m' : Memory}
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hw : c.memory.write? w (rsp₀ + off) val = .ok m') :
    ZeroConcreteSingle (abs.recordStackWrite off w.bytes valSec) rsp₀ { c with memory := m' } :=
  { gprZero := hz.gprZero
    xmmZero := hz.xmmZero
    zeroStack := fun p hp => by
      simp only [ZeroAbs.recordStackWrite, List.mem_filter, Bool.not_eq_true'] at hp
      rw [write?_other_byte hw (by rw [inByteRange_shift]; exact hp.2)]
      exact hz.zeroStack p hp.1 }

private theorem zeroConcreteSingle_recordStackWrite128 {abs : ZeroAbs} {rsp₀ off : Word}
    {val : Vec128} {valSec : Sec} {c : Core} {m' : Memory}
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hw : c.memory.write128? (rsp₀ + off) val = .ok m') :
    ZeroConcreteSingle (abs.recordStackWrite off 16 valSec) rsp₀ { c with memory := m' } :=
  { gprZero := hz.gprZero
    xmmZero := hz.xmmZero
    zeroStack := fun p hp => by
      simp only [ZeroAbs.recordStackWrite, List.mem_filter, Bool.not_eq_true'] at hp
      rw [write128?_other_byte hw (by rw [inByteRange_shift]; exact hp.2)]
      exact hz.zeroStack p hp.1 }

private theorem zeroConcreteSingle_recordGeneralWrite {abs : ZeroAbs} {rsp₀ : Word}
    {c : Core} {m' : Memory}
    (hz : ZeroConcreteSingle abs rsp₀ c) :
    ZeroConcreteSingle abs.recordGeneralWrite rsp₀ { c with memory := m' } :=
  { gprZero := hz.gprZero
    xmmZero := hz.xmmZero
    zeroStack := fun _ hp => by cases hp }

private theorem zeroConcreteSingle_setGprFalse {abs : ZeroAbs} {rsp₀ v : Word}
    {r : GPR} {c : Core} (hz : ZeroConcreteSingle abs rsp₀ c) :
    ZeroConcreteSingle { abs with gprZero := abs.gprZero.setGpr r false } rsp₀ (c.setReg r v) :=
  { gprZero := fun r' hr' => by
      by_cases heq : r' = r
      · subst heq; rw [RegMap.getGpr_setGpr_same] at hr'; cases hr'
      · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hr'
        simp [Core.setReg, Core.readReg, Registers.set, heq]
        exact hz.gprZero r' hr'
    xmmZero := hz.xmmZero
    zeroStack := hz.zeroStack }

private theorem zeroConcreteSingle_writeRegFalse {abs : ZeroAbs} {rsp₀ v : Word}
    {w : Width} {r : GPR} {c : Core} (hz : ZeroConcreteSingle abs rsp₀ c) :
    ZeroConcreteSingle { abs with gprZero := abs.gprZero.setGpr r false } rsp₀ (c.writeReg w r v) := by
  unfold Core.writeReg
  split <;> exact zeroConcreteSingle_setGprFalse hz

private theorem zeroConcreteSingle_setXmmFalse {abs : ZeroAbs} {rsp₀ : Word}
    {v : Vec128} {x : XMM} {c : Core} (hz : ZeroConcreteSingle abs rsp₀ c) :
    ZeroConcreteSingle { abs with xmmZero := abs.xmmZero.setXmm x false } rsp₀ (c.setXmm x v) :=
  { gprZero := hz.gprZero
    xmmZero := fun x' hx' => by
      by_cases heq : x' = x
      · subst heq; rw [RegMap.getXmm_setXmm_same] at hx'; cases hx'
      · rw [RegMap.getXmm_setXmm_ne _ _ heq] at hx'
        simp [Core.setXmm, Core.readXmm, XMMRegisters.set, heq]
        exact hz.xmmZero x' hx'
    zeroStack := hz.zeroStack }

private theorem writeScalarSlotsOverlay_sound {beforeCt : AbsState} {rsp₀ : Word} {orig : Core}
    (hsp : ∀ r k, beforeCt.spOff.getGpr r = some k → orig.readReg r = rsp₀ + k)
    (outSec : Sec) :
    ∀ (slots : List Slot) (args : List Arg) (abs : ZeroAbs) (c c' : Core) (vals : List Word),
      ZeroConcreteSingle abs rsp₀ c →
      writeSlots orig c slots args vals = .ok c' →
      ZeroConcreteSingle (writeScalarSlotsOverlay beforeCt outSec abs slots args) rsp₀ c'
  | [], _, _, _, _, _, hz, hws => by cases hws; exact hz
  | _ :: _, [], _, _, _, _, hz, hws => by cases hws; exact hz
  | slot :: slots, arg :: args, abs, c, c', vals, hz, hws => by
      unfold writeScalarSlotsOverlay
      unfold writeSlots at hws
      cases hrole : slot.role with
      | read =>
          simp only [hrole] at hws ⊢
          exact writeScalarSlotsOverlay_sound hsp outSec slots args abs c c' vals hz hws
      | address =>
          simp only [hrole] at hws ⊢
          exact writeScalarSlotsOverlay_sound hsp outSec slots args abs c c' vals hz hws
      | write =>
          simp only [hrole, bind, Except.bind] at hws ⊢
          cases hst : Arg.store orig slot.width (vals.headD 0) c arg with
          | error _ => simp only [hst] at hws; cases hws
          | ok c1 =>
              simp only [hst] at hws
              have hz1 : ZeroConcreteSingle (writeScalarArgOverlay beforeCt outSec abs slot arg) rsp₀ c1 := by
                cases arg with
                | reg r =>
                    simp only [Arg.store, Except.ok.injEq] at hst
                    subst hst
                    exact zeroConcreteSingle_writeRegFalse hz
                | mem addr =>
                    simp only [Arg.store, bind, Except.bind, pure, Except.pure] at hst
                    cases hmw : c.memory.write? slot.width (addr.eval orig) (vals.headD 0) with
                    | error _ => simp only [hmw] at hst; cases hst
                    | ok m' =>
                        simp only [hmw, Except.ok.injEq] at hst
                        subst hst
                        unfold writeScalarArgOverlay ZeroAbs.recordMemWrite
                        dsimp only
                        cases hoff : beforeCt.memAddrStackOff addr with
                        | none => exact zeroConcreteSingle_recordGeneralWrite hz
                        | some off =>
                            have heval := memAddr_eval_of_stackOff_single hsp hoff
                            rw [heval] at hmw
                            exact zeroConcreteSingle_recordStackWrite hz hmw
                | xmm _ => simp only [Arg.store, Except.ok.injEq] at hst; subst hst; exact hz
                | imm _ => simp only [Arg.store, Except.ok.injEq] at hst; subst hst; exact hz
              exact writeScalarSlotsOverlay_sound hsp outSec slots args _ c1 c' vals.tail hz1 hws
      | readWrite =>
          simp only [hrole, bind, Except.bind] at hws ⊢
          cases hst : Arg.store orig slot.width (vals.headD 0) c arg with
          | error _ => simp only [hst] at hws; cases hws
          | ok c1 =>
              simp only [hst] at hws
              have hz1 : ZeroConcreteSingle (writeScalarArgOverlay beforeCt outSec abs slot arg) rsp₀ c1 := by
                cases arg with
                | reg r =>
                    simp only [Arg.store, Except.ok.injEq] at hst
                    subst hst
                    exact zeroConcreteSingle_writeRegFalse hz
                | mem addr =>
                    simp only [Arg.store, bind, Except.bind, pure, Except.pure] at hst
                    cases hmw : c.memory.write? slot.width (addr.eval orig) (vals.headD 0) with
                    | error _ => simp only [hmw] at hst; cases hst
                    | ok m' =>
                        simp only [hmw, Except.ok.injEq] at hst
                        subst hst
                        unfold writeScalarArgOverlay ZeroAbs.recordMemWrite
                        dsimp only
                        cases hoff : beforeCt.memAddrStackOff addr with
                        | none => exact zeroConcreteSingle_recordGeneralWrite hz
                        | some off =>
                            have heval := memAddr_eval_of_stackOff_single hsp hoff
                            rw [heval] at hmw
                            exact zeroConcreteSingle_recordStackWrite hz hmw
                | xmm _ => simp only [Arg.store, Except.ok.injEq] at hst; subst hst; exact hz
                | imm _ => simp only [Arg.store, Except.ok.injEq] at hst; subst hst; exact hz
              exact writeScalarSlotsOverlay_sound hsp outSec slots args _ c1 c' vals.tail hz1 hws

private theorem writeVecSlotsOverlay_sound {beforeCt : AbsState} {rsp₀ : Word} {orig : Core}
    (hsp : ∀ r k, beforeCt.spOff.getGpr r = some k → orig.readReg r = rsp₀ + k)
    (outSec : Sec) :
    ∀ (slots : List Slot) (args : List Arg) (abs : ZeroAbs) (c c' : Core) (vals : List RegVal),
      ZeroConcreteSingle abs rsp₀ c →
      writeVecSlots orig c slots args vals = .ok c' →
      ZeroConcreteSingle (writeVecSlotsOverlay beforeCt outSec abs slots args) rsp₀ c'
  | [], _, _, _, _, _, hz, hws => by cases hws; exact hz
  | _ :: _, [], _, _, _, _, hz, hws => by cases hws; exact hz
  | slot :: slots, arg :: args, abs, c, c', vals, hz, hws => by
      unfold writeVecSlotsOverlay
      unfold writeVecSlots at hws
      cases hrole : slot.role with
      | read =>
          simp only [hrole] at hws ⊢
          exact writeVecSlotsOverlay_sound hsp outSec slots args abs c c' vals hz hws
      | address =>
          simp only [hrole] at hws ⊢
          exact writeVecSlotsOverlay_sound hsp outSec slots args abs c c' vals hz hws
      | write =>
          simp only [hrole, bind, Except.bind] at hws ⊢
          cases hst : Arg.storeVec orig slot (vals.headD (.vec 0)) c arg with
          | error _ => simp only [hst] at hws; cases hws
          | ok c1 =>
              simp only [hst] at hws
              have hz1 : ZeroConcreteSingle (writeVecArgOverlay beforeCt outSec abs slot arg) rsp₀ c1 := by
                cases arg with
                | xmm x =>
                    simp only [Arg.storeVec, Except.ok.injEq] at hst
                    subst hst
                    exact zeroConcreteSingle_setXmmFalse hz
                | reg r =>
                    simp only [Arg.storeVec, Except.ok.injEq] at hst
                    subst hst
                    exact zeroConcreteSingle_writeRegFalse hz
                | mem addr =>
                    simp only [Arg.storeVec, bind, Except.bind, pure, Except.pure] at hst
                    unfold writeVecArgOverlay ZeroAbs.recordMemWrite Slot.bytes
                    dsimp only
                    cases hvec : slot.vec with
                    | true =>
                        simp only [hvec, ↓reduceIte] at hst ⊢
                        cases hmw : c.memory.write128? (addr.eval orig) (vals.headD (.vec 0)).asVec with
                        | error _ => simp only [hmw] at hst; cases hst
                        | ok m' =>
                            simp only [hmw, Except.ok.injEq] at hst
                            subst hst
                            cases hoff : beforeCt.memAddrStackOff addr with
                            | none => exact zeroConcreteSingle_recordGeneralWrite hz
                            | some off =>
                                have heval := memAddr_eval_of_stackOff_single hsp hoff
                                rw [heval] at hmw
                                exact zeroConcreteSingle_recordStackWrite128 hz hmw
                    | false =>
                        simp only [hvec, Bool.false_eq_true, ↓reduceIte] at hst ⊢
                        cases hmw : c.memory.write? slot.width (addr.eval orig) (vals.headD (.vec 0)).asWord with
                        | error _ => simp only [hmw] at hst; cases hst
                        | ok m' =>
                            simp only [hmw, Except.ok.injEq] at hst
                            subst hst
                            cases hoff : beforeCt.memAddrStackOff addr with
                            | none => exact zeroConcreteSingle_recordGeneralWrite hz
                            | some off =>
                                have heval := memAddr_eval_of_stackOff_single hsp hoff
                                rw [heval] at hmw
                                exact zeroConcreteSingle_recordStackWrite hz hmw
                | imm _ => simp only [Arg.storeVec, Except.ok.injEq] at hst; subst hst; exact hz
              exact writeVecSlotsOverlay_sound hsp outSec slots args _ c1 c' vals.tail hz1 hws
      | readWrite =>
          simp only [hrole, bind, Except.bind] at hws ⊢
          cases hst : Arg.storeVec orig slot (vals.headD (.vec 0)) c arg with
          | error _ => simp only [hst] at hws; cases hws
          | ok c1 =>
              simp only [hst] at hws
              have hz1 : ZeroConcreteSingle (writeVecArgOverlay beforeCt outSec abs slot arg) rsp₀ c1 := by
                cases arg with
                | xmm x =>
                    simp only [Arg.storeVec, Except.ok.injEq] at hst
                    subst hst
                    exact zeroConcreteSingle_setXmmFalse hz
                | reg r =>
                    simp only [Arg.storeVec, Except.ok.injEq] at hst
                    subst hst
                    exact zeroConcreteSingle_writeRegFalse hz
                | mem addr =>
                    simp only [Arg.storeVec, bind, Except.bind, pure, Except.pure] at hst
                    unfold writeVecArgOverlay ZeroAbs.recordMemWrite Slot.bytes
                    dsimp only
                    cases hvec : slot.vec with
                    | true =>
                        simp only [hvec, ↓reduceIte] at hst ⊢
                        cases hmw : c.memory.write128? (addr.eval orig) (vals.headD (.vec 0)).asVec with
                        | error _ => simp only [hmw] at hst; cases hst
                        | ok m' =>
                            simp only [hmw, Except.ok.injEq] at hst
                            subst hst
                            cases hoff : beforeCt.memAddrStackOff addr with
                            | none => exact zeroConcreteSingle_recordGeneralWrite hz
                            | some off =>
                                have heval := memAddr_eval_of_stackOff_single hsp hoff
                                rw [heval] at hmw
                                exact zeroConcreteSingle_recordStackWrite128 hz hmw
                    | false =>
                        simp only [hvec, Bool.false_eq_true, ↓reduceIte] at hst ⊢
                        cases hmw : c.memory.write? slot.width (addr.eval orig) (vals.headD (.vec 0)).asWord with
                        | error _ => simp only [hmw] at hst; cases hst
                        | ok m' =>
                            simp only [hmw, Except.ok.injEq] at hst
                            subst hst
                            cases hoff : beforeCt.memAddrStackOff addr with
                            | none => exact zeroConcreteSingle_recordGeneralWrite hz
                            | some off =>
                                have heval := memAddr_eval_of_stackOff_single hsp hoff
                                rw [heval] at hmw
                                exact zeroConcreteSingle_recordStackWrite hz hmw
                | imm _ => simp only [Arg.storeVec, Except.ok.injEq] at hst; subst hst; exact hz
              exact writeVecSlotsOverlay_sound hsp outSec slots args _ c1 c' vals.tail hz1 hws

/-! ### Instruction-Level Zeroing-Idiom Soundness -/

private theorem writeImplicitsOverlay_sound {rsp₀ : Word} :
    ∀ (imps : List Implicit) (abs : ZeroAbs) (c : Core) (vals : List Word),
      ZeroConcreteSingle abs rsp₀ c →
      ZeroConcreteSingle (writeImplicitsOverlay abs imps) rsp₀ (writeImplicits c imps vals)
  | [], _, _, _, hz => by rw [writeImplicits_nil]; exact hz
  | imp :: imps, abs, c, vals, hz => by
      unfold writeImplicitsOverlay writeImplicits
      cases hw : imp.role.writes with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact writeImplicitsOverlay_sound imps abs c vals hz
      | true =>
          simp only [↓reduceIte]
          exact writeImplicitsOverlay_sound imps _ (c.writeReg imp.width imp.reg (vals.headD 0)) vals.tail
            (zeroConcreteSingle_writeRegFalse hz)

private theorem run_scalarSelfZero {o : Op} {r : GPR} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hself : isScalarSelfZero o [.reg r, .reg r] = true)
    (hrun : o.run [.reg r, .reg r] c obs = .ok (final, out)) :
    final.readReg r = 0 := by
  obtain ⟨r', semOut, hargs, hin, _, hsem, _⟩ := isScalarSelfZero_sem_eq hself c c obs obs
  cases hargs
  have hself' := hself
  unfold isScalarSelfZero at hself'
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hself'
  obtain ⟨⟨⟨hmn, hw⟩, hform⟩, _⟩ := hself'
  have hvec : (desc o).vecSem = none := by
    rcases hmn with hmn | hmn <;> rcases hform with hform | hform <;>
      simp [desc, hmn, hform, Table.arithDesc, Table.xorArith, Table.subArith]
  have hstage : o.stage c semOut = .ok c := by
    rcases hmn with hmn | hmn <;> rcases hform with hform | hform <;>
      simp [Op.stage, desc, hmn, hform, Table.arithDesc, Table.xorArith, Table.subArith, pure, Except.pure]
  have himp : (desc o).implicit = [] := by
    rcases hmn with hmn | hmn <;> rcases hform with hform | hform <;>
      simp [desc, hmn, hform, Table.arithDesc, Table.xorArith, Table.subArith]
  have hres0 : semOut.results = [0] := by
    rcases hmn with hmn | hmn <;> rcases hform with hform | hform <;>
    · simp only [desc, hmn, hform, Table.arithDesc, Table.xorArith, Table.subArith,
        Table.Arith.sem, Table.aluSem, AluOp.eval, Except.ok.injEq] at hsem
      rw [← hsem]; simp
  unfold Op.run at hrun
  rw [hvec] at hrun
  simp only [hin, hsem, hstage, himp, writeImplicits_nil, hres0,
    bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  rcases hmn with hmn | hmn <;> rcases hw with hw | hw <;> rcases hform with hform | hform <;>
  · simp only [desc, hmn, hw, hform, Table.arithDesc, Table.xorArith, Table.subArith,
      Table.Arith.role, Table.rmSlot, Table.regSlot, writeSlots, Arg.store,
      List.headD_cons, Core.writeReg, Width.truncate, Width.mask,
      bind, Except.bind, pure, Except.pure] at hrun
    obtain ⟨rfl, _⟩ := hrun
    simp [Core.setReg, Core.readReg, Registers.set]

private theorem run_vecSelfZero {o : Op} {x : XMM} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hvecZ : isVecSelfZero o [.xmm x, .xmm x] = true)
    (hrun : o.run [.xmm x, .xmm x] c obs = .ok (final, out)) :
    final.readXmm x = 0 := by
  obtain ⟨x', f, hargs, hvs, hrd, _, hf, _⟩ := isVecSelfZero_eq hvecZ c c
  cases hargs
  have hmn : o.mn = .pxor := by
    unfold isVecSelfZero at hvecZ
    simp only [Bool.and_eq_true, beq_iff_eq] at hvecZ
    exact hvecZ.1
  unfold Op.run at hrun
  rw [hvs] at hrun
  simp only [hrd, hf, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  simp only [desc, hmn, Table.vecBinDesc, Table.xmmSlot, writeVecSlots, Arg.storeVec,
    List.headD_cons, RegVal.asVec,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, _⟩ := hrun
  simp [Core.setXmm, Core.readXmm, XMMRegisters.set]

private theorem run_mov_reg_zeroImm {o : Op} {dst : GPR} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .mov) (hw : o.w = .w32 ∨ o.w = .w64)
    (hform : o.form = .OI ∨ o.form = .MI)
    (hrun : o.run [.reg dst, .imm 0] c obs = .ok (final, out)) :
    final.readReg dst = 0 := by
  rcases hw with hw | hw <;> rcases hform with hform | hform <;>
  · simp [Op.run, Op.inputs, Op.stage, desc, hmn, hw, hform, Table.movDesc,
      Table.rmSlot, Table.regSlot, Table.immSlot, readSlots, readImplicits, Arg.load,
      Table.moveSem, writeSlots, Arg.store, Core.writeReg,
      Width.truncate, Width.mask, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
    obtain ⟨rfl, _⟩ := hrun
    simp [Core.setReg, Core.readReg, Registers.set]

private theorem run_mov_reg_zeroReg {o : Op} {dst src : GPR} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .mov) (hw : o.w = .w32 ∨ o.w = .w64)
    (hform : o.form = .MR ∨ o.form = .RM) (hsrc : c.readReg src = 0)
    (hrun : o.run [.reg dst, .reg src] c obs = .ok (final, out)) :
    final.readReg dst = 0 := by
  rcases hw with hw | hw <;> rcases hform with hform | hform <;>
  · simp [Op.run, Op.inputs, Op.stage, desc, hmn, hw, hform, Table.movDesc,
      Table.rmSlot, Table.regSlot, readSlots, readImplicits, Arg.load, hsrc,
      Table.moveSem, writeSlots, Arg.store, Core.writeReg,
      Width.truncate, Width.mask, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
    obtain ⟨rfl, _⟩ := hrun
    simp [Core.setReg, Core.readReg, Registers.set]

private theorem run_movdqa_zeroReg {o : Op} {dst src : XMM} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .movdqa) (hsrc : c.readXmm src = 0)
    (hrun : o.run [.xmm dst, .xmm src] c obs = .ok (final, out)) :
    final.readXmm dst = 0 := by
  simp [Op.run, desc, hmn, Table.movdqaDesc, Table.xmmSlot, readVecSlots, Arg.loadVec,
    hsrc, Table.vecMoveSem, writeVecSlots, Arg.storeVec, RegVal.asVec,
    bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  obtain ⟨rfl, _⟩ := hrun
  simp [Core.setXmm, Core.readXmm, XMMRegisters.set]

private theorem run_mov_mem_zeroImm {o : Op} {addr : MemAddr} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .mov) (hform : o.form = .MI)
    (hrun : o.run [.mem addr, .imm 0] c obs = .ok (final, out)) :
    ∀ i < o.w.bytes, final.memory.bytes (addr.eval c + UInt64.ofNat i) = 0 := by
  simp only [Op.run, Op.inputs, Op.stage, desc, hmn, hform, Table.movDesc,
    Table.rmSlot, Table.immSlot, readSlots, readImplicits, List.filterMap_nil,
    Arg.load, Table.moveSem, writeSlots, writeImplicits, Arg.store,
    List.headD_cons, List.append_nil, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  cases hw : c.memory.write? o.w (addr.eval c) 0 with
  | error _ => rw [hw] at hrun; cases hrun
  | ok m' =>
      rw [hw] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      exact write?_zero_byte hw

private theorem run_mov_mem_zeroReg {o : Op} {addr : MemAddr} {src : GPR} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .mov) (hform : o.form = .MR) (hsrc : c.readReg src = 0)
    (hrun : o.run [.mem addr, .reg src] c obs = .ok (final, out)) :
    ∀ i < o.w.bytes, final.memory.bytes (addr.eval c + UInt64.ofNat i) = 0 := by
  simp only [Op.run, Op.inputs, Op.stage, desc, hmn, hform, Table.movDesc,
    Table.rmSlot, Table.regSlot, readSlots, readImplicits, List.filterMap_nil,
    Arg.load, hsrc, Table.moveSem, writeSlots, writeImplicits, Arg.store,
    List.headD_cons, List.append_nil, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  cases hw : c.memory.write? o.w (addr.eval c) 0 with
  | error _ => rw [hw] at hrun; cases hrun
  | ok m' =>
      rw [hw] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      exact write?_zero_byte hw

private theorem run_movdqu_mem_zeroXmm {o : Op} {addr : MemAddr} {src : XMM} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .movdqu) (hform : o.form = .MR) (hsrc : c.readXmm src = 0)
    (hrun : o.run [.mem addr, .xmm src] c obs = .ok (final, out)) :
    ∀ i < 16, final.memory.bytes (addr.eval c + UInt64.ofNat i) = 0 := by
  simp only [Op.run, desc, hmn, hform, Table.movdquDesc, Table.mem128Slot, Table.xmmSlot,
    readVecSlots, Arg.loadVec, hsrc, Table.vecMoveSem, writeVecSlots, Arg.storeVec,
    List.headD_cons, RegVal.asVec, ↓reduceIte,
    bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  cases hw : c.memory.write128? (addr.eval c) 0 with
  | error _ => rw [hw] at hrun; cases hrun
  | ok m' =>
      rw [hw] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      exact write128?_zero_byte hw

private theorem zeroConcreteSingle_addZeroStack {abs : ZeroAbs} {rsp₀ off : Word}
    {len : Nat} {c : Core}
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hbytes : ∀ i < len, c.memory.bytes ((rsp₀ + off) + UInt64.ofNat i) = 0) :
    ZeroConcreteSingle
      { abs with
        zeroStack := (byteOffsets off len).foldl (fun s p => insertDedup p s) abs.zeroStack }
      rsp₀ c :=
  { gprZero := hz.gprZero
    xmmZero := hz.xmmZero
    zeroStack := fun p hp => by
      rw [mem_foldl_insertDedup_iff] at hp
      rcases hp with hold | hnew
      · exact hz.zeroStack p hold
      · unfold byteOffsets at hnew
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hnew
        rw [List.mem_range] at hi
        rw [← word_add_assoc]
        exact hbytes i hi }

private theorem zeroConcreteSingle_setGprZero {abs : ZeroAbs} {rsp₀ : Word}
    {c : Core} {r : GPR}
    (hz : ZeroConcreteSingle abs rsp₀ c) (hr0 : c.readReg r = 0) :
    ZeroConcreteSingle { abs with gprZero := abs.gprZero.setGpr r true } rsp₀ c :=
  { gprZero := fun r' hr' => by
      by_cases heq : r' = r
      · subst heq; exact hr0
      · rw [RegMap.getGpr_setGpr_ne _ _ heq] at hr'; exact hz.gprZero r' hr'
    xmmZero := hz.xmmZero
    zeroStack := hz.zeroStack }

private theorem zeroConcreteSingle_setXmmZero {abs : ZeroAbs} {rsp₀ : Word}
    {c : Core} {x : XMM}
    (hz : ZeroConcreteSingle abs rsp₀ c) (hx0 : c.readXmm x = 0) :
    ZeroConcreteSingle { abs with xmmZero := abs.xmmZero.setXmm x true } rsp₀ c :=
  { gprZero := hz.gprZero
    xmmZero := fun x' hx' => by
      by_cases heq : x' = x
      · subst heq; exact hx0
      · rw [RegMap.getXmm_setXmm_ne _ _ heq] at hx'; exact hz.xmmZero x' hx'
    zeroStack := hz.zeroStack }

private theorem applyZeroGprIdiom_sound {abs after : ZeroAbs} {rsp₀ : Word}
    {o : Op} {args : List Arg} {c final : Core} {obs : ByteEval.Flags} {out : SemOut}
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hafter : ZeroConcreteSingle after rsp₀ final)
    (hrun : o.run args c obs = .ok (final, out)) :
    ZeroConcreteSingle (applyZeroGprIdiom abs after o args) rsp₀ final := by
  unfold applyZeroGprIdiom
  split
  · rename_i hself
    cases args with
    | cons a1 rest =>
        cases a1 with
        | reg r1 =>
            cases rest with
            | cons a2 rest2 =>
                cases a2 with
                | reg r2 =>
                    cases rest2 with
                    | nil =>
                        have hrEq : r1 = r2 := by
                          have hs := hself
                          unfold isScalarSelfZero at hs
                          simp only [Bool.and_eq_true, beq_iff_eq] at hs
                          exact hs.2
                        subst hrEq
                        exact zeroConcreteSingle_setGprZero hafter (run_scalarSelfZero hself hrun)
                    | cons _ _ => exact hafter
                | _ => exact hafter
            | nil => exact hafter
        | _ => exact hafter
    | nil => exact hafter
  · split
    · rename_i hmov
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmov
      obtain ⟨hmn, hw⟩ := hmov
      cases args with
      | cons a1 rest =>
          cases rest with
          | cons a2 rest2 =>
              cases rest2 with
              | nil =>
                  cases a1 with
                  | reg dst =>
                      cases a2 with
                      | imm imm =>
                          dsimp only
                          split
                          · rename_i hcond
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                            obtain ⟨hform, rfl⟩ := hcond
                            exact zeroConcreteSingle_setGprZero hafter
                              (run_mov_reg_zeroImm hmn hw hform hrun)
                          · exact hafter
                      | reg src =>
                          dsimp only
                          split
                          · rename_i hcond
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                            exact zeroConcreteSingle_setGprZero hafter
                              (run_mov_reg_zeroReg hmn hw hcond.1 (hz.gprZero src hcond.2) hrun)
                          · exact hafter
                      | _ => exact hafter
                  | _ => exact hafter
              | cons _ _ => cases a1 <;> cases a2 <;> exact hafter
          | nil => cases a1 <;> exact hafter
      | nil => exact hafter
    · exact hafter

private theorem applyZeroXmmIdiom_sound {abs after : ZeroAbs} {rsp₀ : Word}
    {o : Op} {args : List Arg} {c final : Core} {obs : ByteEval.Flags} {out : SemOut}
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hafter : ZeroConcreteSingle after rsp₀ final)
    (hrun : o.run args c obs = .ok (final, out)) :
    ZeroConcreteSingle (applyZeroXmmIdiom abs after o args) rsp₀ final := by
  unfold applyZeroXmmIdiom
  split
  · rename_i hvec
    cases args with
    | cons a1 rest =>
        cases a1 with
        | xmm x1 =>
            cases rest with
            | cons a2 rest2 =>
                cases a2 with
                | xmm x2 =>
                    cases rest2 with
                    | nil =>
                        have hxEq : x1 = x2 := by
                          have hv := hvec
                          unfold isVecSelfZero at hv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hv
                          exact hv.2
                        subst hxEq
                        exact zeroConcreteSingle_setXmmZero hafter (run_vecSelfZero hvec hrun)
                    | cons _ _ => exact hafter
                | _ => exact hafter
            | nil => exact hafter
        | _ => exact hafter
    | nil => exact hafter
  · split
    · rename_i hmdqa
      have hmn : o.mn = .movdqa := beq_iff_eq.mp hmdqa
      cases args with
      | cons a1 rest =>
          cases rest with
          | cons a2 rest2 =>
              cases rest2 with
              | nil =>
                  cases a1 with
                  | xmm dst =>
                      cases a2 with
                      | xmm src =>
                          dsimp only
                          split
                          · rename_i hsrc
                            exact zeroConcreteSingle_setXmmZero hafter
                              (run_movdqa_zeroReg hmn (hz.xmmZero src hsrc) hrun)
                          · exact hafter
                      | _ => exact hafter
                  | _ => exact hafter
              | cons _ _ => cases a1 <;> cases a2 <;> exact hafter
          | nil => cases a1 <;> exact hafter
      | nil => exact hafter
    · exact hafter

private theorem applyZeroStackIdiom_sound {abs after : ZeroAbs}
    {rsp₀ : Word} {o : Op} {args : List Arg}
    {c final : Core} {obs : ByteEval.Flags} {out : SemOut}
    (hsp : ∀ r k, abs.ct.spOff.getGpr r = some k → c.readReg r = rsp₀ + k)
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hafter : ZeroConcreteSingle after rsp₀ final)
    (hrun : o.run args c obs = .ok (final, out)) :
    ZeroConcreteSingle (applyZeroStackIdiom abs after o args) rsp₀ final := by
  unfold applyZeroStackIdiom
  cases args with
  | cons a1 rest =>
      cases rest with
      | cons a2 rest2 =>
          cases rest2 with
          | nil =>
              cases a1 with
              | mem addr =>
                  cases a2 with
                  | imm imm =>
                      dsimp only
                      split
                      · rename_i hcond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        obtain ⟨⟨hmn, hfm⟩, rfl⟩ := hcond
                        cases hoff : abs.ct.memAddrStackOff addr with
                        | none => exact hafter
                        | some off =>
                            have heval := memAddr_eval_of_stackOff_single hsp hoff
                            have hbytes := run_mov_mem_zeroImm hmn hfm hrun
                            rw [heval] at hbytes
                            exact zeroConcreteSingle_addZeroStack hafter hbytes
                      · exact hafter
                  | reg src =>
                      dsimp only
                      split
                      · rename_i hcond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        obtain ⟨⟨hmn, hfm⟩, hsrc⟩ := hcond
                        cases hoff : abs.ct.memAddrStackOff addr with
                        | none => exact hafter
                        | some off =>
                            have heval := memAddr_eval_of_stackOff_single hsp hoff
                            have hbytes := run_mov_mem_zeroReg hmn hfm (hz.gprZero src hsrc) hrun
                            rw [heval] at hbytes
                            exact zeroConcreteSingle_addZeroStack hafter hbytes
                      · exact hafter
                  | xmm src =>
                      dsimp only
                      split
                      · rename_i hcond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        obtain ⟨⟨hmn, hfm⟩, hsrc⟩ := hcond
                        cases hoff : abs.ct.memAddrStackOff addr with
                        | none => exact hafter
                        | some off =>
                            have heval := memAddr_eval_of_stackOff_single hsp hoff
                            have hbytes := run_movdqu_mem_zeroXmm hmn hfm (hz.xmmZero src hsrc) hrun
                            rw [heval] at hbytes
                            exact zeroConcreteSingle_addZeroStack hafter hbytes
                      · exact hafter
                  | mem _ => exact hafter
              | _ => exact hafter
          | cons _ _ => cases a1 <;> cases a2 <;> exact hafter
      | nil => cases a1 <;> exact hafter
  | nil => exact hafter

private theorem applyZeroIdiom_sound {abs after : ZeroAbs}
    {rsp₀ : Word} {o : Op} {args : List Arg}
    {c final : Core} {obs : ByteEval.Flags} {out : SemOut}
    (hsp : ∀ r k, abs.ct.spOff.getGpr r = some k → c.readReg r = rsp₀ + k)
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hafter : ZeroConcreteSingle after rsp₀ final)
    (hrun : o.run args c obs = .ok (final, out)) :
    ZeroConcreteSingle (applyZeroIdiom abs after o args) rsp₀ final := by
  unfold applyZeroIdiom
  have h1 := applyZeroGprIdiom_sound hz hafter hrun
  have h2 := applyZeroXmmIdiom_sound hz h1 hrun
  exact applyZeroStackIdiom_sound hsp hz h2 hrun

private theorem stageOverlay_sound {beforeCt : AbsState} {base : ZeroAbs} {rsp₀ : Word}
    {o : Op} {outSec : Sec} {c staged : Core} {semOut : SemOut}
    (hsp : ∀ r k, beforeCt.spOff.getGpr r = some k → c.readReg r = rsp₀ + k)
    (hbase : ZeroConcreteSingle base rsp₀ c)
    (hst : o.stage c semOut = .ok staged) :
    ZeroConcreteSingle
      (match (desc o).stack with
        | .push =>
            let afterWrite :=
              match beforeCt.spOff.getGpr .rsp with
              | some curSp => base.recordStackWrite (curSp - 8) 8 outSec
              | none => base.recordGeneralWrite
            { afterWrite with gprZero := afterWrite.gprZero.setGpr .rsp false }
        | .pop => { base with gprZero := base.gprZero.setGpr .rsp false }
        | .none => base)
      rsp₀ staged := by
  unfold Op.stage at hst
  cases hstack : (desc o).stack with
  | none =>
      simp only [hstack, pure, Except.pure, Except.ok.injEq] at hst
      subst hst; exact hbase
  | pop =>
      simp only [hstack, pure, Except.pure, Except.ok.injEq] at hst
      subst hst; exact zeroConcreteSingle_setGprFalse hbase
  | push =>
      simp only [hstack, bind, Except.bind, pure, Except.pure] at hst
      cases hmw : c.memory.write64? (c.readReg .rsp - 8) (semOut.results.headD 0) with
      | error _ => simp only [hmw] at hst; cases hst
      | ok m' =>
          simp only [hmw, Except.ok.injEq] at hst
          subst hst
          have hcore : ({ c.setReg .rsp (c.readReg .rsp - 8) with memory := m' } : Core) =
              ({ c with memory := m' } : Core).setReg .rsp (c.readReg .rsp - 8) := rfl
          rw [hcore]
          cases hspR : beforeCt.spOff.getGpr .rsp with
          | none => exact zeroConcreteSingle_setGprFalse (zeroConcreteSingle_recordGeneralWrite hbase)
          | some curSp =>
              rw [hsp .rsp curSp hspR, word_add_sub_assoc] at hmw
              exact zeroConcreteSingle_setGprFalse (zeroConcreteSingle_recordStackWrite hbase hmw)

private theorem stepLinearOverlay_sound {abs : ZeroAbs} {ctPost : AbsState}
    {rsp₀ : Word} {o : Op} {args : List Arg}
    {c final : Core} {obs : ByteEval.Flags} {out : SemOut}
    (hsp : ∀ r k, abs.ct.spOff.getGpr r = some k → c.readReg r = rsp₀ + k)
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hrun : o.run args c obs = .ok (final, out)) :
    ZeroConcreteSingle (stepLinearOverlay abs ctPost o args) rsp₀ final := by
  unfold stepLinearOverlay
  apply applyZeroIdiom_sound hsp hz _ hrun
  let base : ZeroAbs :=
    { abs with
      ct := ctPost
      gprEverSecret := regMapZipWithHet (fun ever sec => ever || (sec == .secret)) abs.gprEverSecret ctPost.gpr
      xmmEverSecret := regMapZipWithHet (fun ever sec => ever || (sec == .secret)) abs.xmmEverSecret ctPost.xmm }
  have hbase : ZeroConcreteSingle base rsp₀ c := ⟨hz.gprZero, hz.xmmZero, hz.zeroStack⟩
  unfold Op.run at hrun
  cases hvec : (desc o).vecSem with
  | some vecFn =>
      simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun ⊢
      cases hrd : readVecSlots c (desc o).slots args with
      | error _ => simp [hrd] at hrun
      | ok inVals =>
          simp only [hrd] at hrun
          cases hws : writeVecSlots c c (desc o).slots args (vecFn inVals) with
          | error _ => simp [hws] at hrun
          | ok c' =>
              simp only [hws, Except.ok.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, _⟩ := hrun
              exact writeVecSlotsOverlay_sound hsp (linearOutSec abs.ct o args) (desc o).slots args
                base c c' (vecFn inVals) hbase hws
  | none =>
      simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun ⊢
      cases hin : o.inputs args c with
      | error _ => simp [hin] at hrun
      | ok inVals =>
          simp only [hin] at hrun
          cases hsem : (desc o).sem ⟨inVals, obs⟩ with
          | error _ => simp [hsem] at hrun
          | ok semOut =>
              simp only [hsem] at hrun
              cases hst : o.stage c semOut with
              | error _ => simp [hst] at hrun
              | ok staged =>
                  simp only [hst] at hrun
                  cases hws : writeSlots c staged (desc o).slots args semOut.results with
                  | error _ => simp [hws] at hrun
                  | ok cSlots =>
                      simp only [hws, Except.ok.injEq, Prod.mk.injEq] at hrun
                      obtain ⟨rfl, _⟩ := hrun
                      have hstaged := stageOverlay_sound (base := base)
                        (outSec := linearOutSec abs.ct o args) hsp hbase hst
                      have hslots := writeScalarSlotsOverlay_sound hsp (linearOutSec abs.ct o args)
                        (desc o).slots args _ staged cSlots semOut.results hstaged hws
                      exact writeImplicitsOverlay_sound (desc o).implicit _ cSlots semOut.implicit hslots

/-! ### Ever-Secret Monotonicity Lemmas -/

private theorem everSecretLe_recordStackWrite (abs : ZeroAbs) (off : Word) (len : Nat) (valSec : Sec) :
    EverSecretLe abs (abs.recordStackWrite off len valSec) :=
  { gpr := fun _ h => h
    xmm := fun _ h => h
    stack := fun p hp => by
      unfold ZeroAbs.recordStackWrite
      cases valSec with
      | pub => exact hp
      | secret => exact (mem_foldl_insertDedup_iff _ _ _).mpr (Or.inl hp) }

private theorem everSecretLe_writeScalarSlotsOverlay (beforeCt : AbsState) (outSec : Sec) :
    ∀ (slots : List Slot) (args : List Arg) (abs : ZeroAbs),
      EverSecretLe abs (writeScalarSlotsOverlay beforeCt outSec abs slots args)
  | [], _, abs => EverSecretLe.refl abs
  | _ :: _, [], abs => EverSecretLe.refl abs
  | slot :: slots, arg :: args, abs => by
      unfold writeScalarSlotsOverlay
      have h1 : EverSecretLe abs
          (match slot.role with
            | .write | .readWrite => writeScalarArgOverlay beforeCt outSec abs slot arg
            | .read | .address => abs) := by
        cases slot.role with
        | read => exact EverSecretLe.refl abs
        | address => exact EverSecretLe.refl abs
        | write | readWrite =>
            cases arg with
            | reg _ | xmm _ | imm _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
            | mem addr =>
                unfold writeScalarArgOverlay ZeroAbs.recordMemWrite
                dsimp only
                cases beforeCt.memAddrStackOff addr with
                | none => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
                | some off => exact everSecretLe_recordStackWrite abs off slot.width.bytes outSec
      exact EverSecretLe.trans h1 (everSecretLe_writeScalarSlotsOverlay beforeCt outSec slots args _)

private theorem everSecretLe_writeVecSlotsOverlay (beforeCt : AbsState) (outSec : Sec) :
    ∀ (slots : List Slot) (args : List Arg) (abs : ZeroAbs),
      EverSecretLe abs (writeVecSlotsOverlay beforeCt outSec abs slots args)
  | [], _, abs => EverSecretLe.refl abs
  | _ :: _, [], abs => EverSecretLe.refl abs
  | slot :: slots, arg :: args, abs => by
      unfold writeVecSlotsOverlay
      have h1 : EverSecretLe abs
          (match slot.role with
            | .write | .readWrite => writeVecArgOverlay beforeCt outSec abs slot arg
            | .read | .address => abs) := by
        cases slot.role with
        | read => exact EverSecretLe.refl abs
        | address => exact EverSecretLe.refl abs
        | write | readWrite =>
            cases arg with
            | reg _ | xmm _ | imm _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
            | mem addr =>
                unfold writeVecArgOverlay ZeroAbs.recordMemWrite
                dsimp only
                cases beforeCt.memAddrStackOff addr with
                | none => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
                | some off => exact everSecretLe_recordStackWrite abs off slot.bytes outSec
      exact EverSecretLe.trans h1 (everSecretLe_writeVecSlotsOverlay beforeCt outSec slots args _)

private theorem everSecretLe_writeImplicitsOverlay :
    ∀ (imps : List Implicit) (abs : ZeroAbs),
      EverSecretLe abs (writeImplicitsOverlay abs imps)
  | [], abs => EverSecretLe.refl abs
  | imp :: imps, abs => by
      unfold writeImplicitsOverlay
      have h1 : EverSecretLe abs
          (if imp.role.writes then { abs with gprZero := abs.gprZero.setGpr imp.reg false } else abs) := by
        split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      exact EverSecretLe.trans h1 (everSecretLe_writeImplicitsOverlay imps _)

private theorem applyZeroGprIdiom_everSecret (before after : ZeroAbs) (o : Op) (args : List Arg) :
    EverSecretLe after (applyZeroGprIdiom before after o args) := by
  unfold applyZeroGprIdiom
  split
  · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  · split
    · split
      · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      · exact EverSecretLe.refl after
    · exact EverSecretLe.refl after

private theorem applyZeroXmmIdiom_everSecret (before after : ZeroAbs) (o : Op) (args : List Arg) :
    EverSecretLe after (applyZeroXmmIdiom before after o args) := by
  unfold applyZeroXmmIdiom
  split
  · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  · split
    · split
      · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      · exact EverSecretLe.refl after
    · exact EverSecretLe.refl after

private theorem applyZeroStackIdiom_everSecret (before after : ZeroAbs) (o : Op) (args : List Arg) :
    EverSecretLe after (applyZeroStackIdiom before after o args) := by
  unfold applyZeroStackIdiom
  split
  · split
    · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    · exact EverSecretLe.refl after
  · split
    · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    · exact EverSecretLe.refl after
  · split
    · split <;> exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    · exact EverSecretLe.refl after
  · exact EverSecretLe.refl after

private theorem applyZeroIdiom_everSecret (before after : ZeroAbs) (o : Op) (args : List Arg) :
    EverSecretLe after (applyZeroIdiom before after o args) := by
  unfold applyZeroIdiom
  exact EverSecretLe.trans (applyZeroGprIdiom_everSecret before after o args)
    (EverSecretLe.trans (applyZeroXmmIdiom_everSecret before _ o args)
      (applyZeroStackIdiom_everSecret before _ o args))

private theorem regMap_zipWith_or_left (a : RegMap Bool) (b : RegMap Sec) (r : GPR)
    (h : a.getGpr r = true) :
    (regMapZipWithHet (fun ever sec => ever || (sec == .secret)) a b).getGpr r = true := by
  cases r <;> simp [RegMap.getGpr, regMapZipWithHet] at h ⊢ <;> simp [h]

private theorem regMap_zipWith_or_left_xmm (a : RegMap Bool) (b : RegMap Sec) (x : XMM)
    (h : a.getXmm x = true) :
    (regMapZipWithHet (fun ever sec => ever || (sec == .secret)) a b).getXmm x = true := by
  cases x <;> simp [RegMap.getXmm, regMapZipWithHet] at h ⊢ <;> simp [h]

private theorem stepLinearOverlay_everSecret (abs : ZeroAbs) (ctPost : AbsState)
    (o : Op) (args : List Arg) :
    EverSecretLe abs (stepLinearOverlay abs ctPost o args) := by
  unfold stepLinearOverlay
  let base : ZeroAbs :=
    { abs with
      ct := ctPost
      gprEverSecret := regMapZipWithHet (fun ever sec => ever || (sec == .secret)) abs.gprEverSecret ctPost.gpr
      xmmEverSecret := regMapZipWithHet (fun ever sec => ever || (sec == .secret)) abs.xmmEverSecret ctPost.xmm }
  have hbase : EverSecretLe abs base :=
    ⟨fun r hr => regMap_zipWith_or_left abs.gprEverSecret ctPost.gpr r hr,
     fun x hx => regMap_zipWith_or_left_xmm abs.xmmEverSecret ctPost.xmm x hx,
     fun _ ho => ho⟩
  have hgen : EverSecretLe base
      (match (desc o).vecSem with
        | some _ => writeVecSlotsOverlay abs.ct (linearOutSec abs.ct o args) base (desc o).slots args
        | none =>
            let staged :=
              match (desc o).stack with
              | .push =>
                  let afterWrite :=
                    match abs.ct.spOff.getGpr .rsp with
                    | some curSp => base.recordStackWrite (curSp - 8) 8 (linearOutSec abs.ct o args)
                    | none => base.recordGeneralWrite
                  { afterWrite with gprZero := afterWrite.gprZero.setGpr .rsp false }
              | .pop =>
                  { base with gprZero := base.gprZero.setGpr .rsp false }
              | .none => base
            let afterSlots := writeScalarSlotsOverlay abs.ct (linearOutSec abs.ct o args) staged (desc o).slots args
            writeImplicitsOverlay afterSlots (desc o).implicit) := by
    cases (desc o).vecSem with
    | some _ => exact everSecretLe_writeVecSlotsOverlay abs.ct _ (desc o).slots args base
    | none =>
        have hst : EverSecretLe base
            (match (desc o).stack with
              | .push =>
                  let afterWrite :=
                    match abs.ct.spOff.getGpr .rsp with
                    | some curSp => base.recordStackWrite (curSp - 8) 8 (linearOutSec abs.ct o args)
                    | none => base.recordGeneralWrite
                  { afterWrite with gprZero := afterWrite.gprZero.setGpr .rsp false }
              | .pop => { base with gprZero := base.gprZero.setGpr .rsp false }
              | .none => base) := by
          cases (desc o).stack with
          | none => exact EverSecretLe.refl base
          | pop => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
          | push =>
              cases abs.ct.spOff.getGpr .rsp with
              | none => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
              | some curSp =>
                  have hw := everSecretLe_recordStackWrite base (curSp - 8) 8 (linearOutSec abs.ct o args)
                  exact ⟨hw.gpr, hw.xmm, hw.stack⟩
        exact EverSecretLe.trans hst
          (EverSecretLe.trans (everSecretLe_writeScalarSlotsOverlay abs.ct _ (desc o).slots args _)
            (everSecretLe_writeImplicitsOverlay (desc o).implicit _))
  exact EverSecretLe.trans hbase (EverSecretLe.trans hgen (applyZeroIdiom_everSecret abs _ o args))

private theorem callPostOverlay_everSecret (abs : ZeroAbs) (ctPost : AbsState) :
    EverSecretLe abs (callPostOverlay abs ctPost) := by
  unfold callPostOverlay
  cases abs.ct.spOff.getGpr .rsp with
  | none => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | some curSp =>
      have hw := everSecretLe_recordStackWrite abs (curSp - 8) 8 .pub
      exact ⟨hw.gpr, hw.xmm, hw.stack⟩

/-! ### Dynamic Stack-Spill Tracking Lemmas -/

private theorem zeroCheckSlotAddresses_cons {abs : AbsState} {slot : Slot} {slots : List Slot}
    {arg : Arg} {args : List Arg}
    (h : checkSlotAddresses abs (slot :: slots) (arg :: args) = none) :
    (∀ addr, arg = .mem addr → slot.role ≠ .address → abs.memAddrSec addr = .pub) ∧
    checkSlotAddresses abs slots args = none := by
  unfold checkSlotAddresses at h
  cases arg with
  | mem addr =>
      cases hr : slot.role with
      | address =>
          simp only [hr] at h
          exact ⟨fun _ _ hne => absurd rfl hne, h⟩
      | read | write | readWrite =>
          simp only [hr] at h
          cases hs : abs.memAddrSec addr with
          | pub =>
              exact ⟨fun a ha _ => by cases ha; exact hs, by simpa [hs] using h⟩
          | secret => simp [hs] at h
  | reg _ | xmm _ | imm _ =>
      exact ⟨fun _ ha _ => (by cases ha), by cases hr : slot.role <;> (simp only [hr] at h; exact h)⟩

private theorem writeSlots_same_vals_preserves_mem {beforeCt : AbsState}
    {textBase returnRip rsp₀ a : Word} {orig₁ orig₂ : Core}
    (horig : CoreLowEquiv beforeCt textBase returnRip rsp₀ orig₁ orig₂) :
    ∀ (slots : List Slot) (args : List Arg) (c₁ c₂ c₁' c₂' : Core) (vals : List Word),
      checkSlotAddresses beforeCt slots args = none →
      c₁.memory.bytes a = c₂.memory.bytes a →
      writeSlots orig₁ c₁ slots args vals = .ok c₁' →
      writeSlots orig₂ c₂ slots args vals = .ok c₂' →
      c₁'.memory.bytes a = c₂'.memory.bytes a
  | [], _, _, _, _, _, _, _, heq, h1, h2 => by cases h1; cases h2; exact heq
  | _ :: _, [], _, _, _, _, _, _, heq, h1, h2 => by cases h1; cases h2; exact heq
  | slot :: slots, arg :: args, c₁, c₂, c₁', c₂', vals, haddr, heq, h1, h2 => by
      obtain ⟨hargAddr, hrestAddr⟩ := zeroCheckSlotAddresses_cons haddr
      unfold writeSlots at h1 h2
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h1 h2
          exact writeSlots_same_vals_preserves_mem horig slots args c₁ c₂ c₁' c₂' vals hrestAddr heq h1 h2
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h1 h2
          cases hs1 : Arg.store orig₁ slot.width (vals.headD 0) c₁ arg with
          | error _ => simp only [hs1] at h1; cases h1
          | ok m1 =>
              cases hs2 : Arg.store orig₂ slot.width (vals.headD 0) c₂ arg with
              | error _ => simp only [hs2] at h2; cases h2
              | ok m2 =>
                  simp only [hs1] at h1
                  simp only [hs2] at h2
                  have hmeq : m1.memory.bytes a = m2.memory.bytes a := by
                    cases arg with
                    | reg r =>
                        simp only [Arg.store, Except.ok.injEq] at hs1 hs2
                        subst hs1; subst hs2
                        unfold Core.writeReg; split <;> exact heq
                    | mem addr =>
                        have hpubAddr : beforeCt.memAddrSec addr = .pub :=
                          hargAddr addr rfl (by simp [hrole])
                        have haEq : addr.eval orig₁ = addr.eval orig₂ :=
                          memAddr_eval_eq horig hpubAddr
                        simp only [Arg.store, bind, Except.bind, pure, Except.pure] at hs1 hs2
                        cases hw1 : c₁.memory.write? slot.width (addr.eval orig₁) (vals.headD 0) with
                        | error _ => simp only [hw1] at hs1; cases hs1
                        | ok mem1 =>
                            cases hw2 : c₂.memory.write? slot.width (addr.eval orig₂) (vals.headD 0) with
                            | error _ => simp only [hw2] at hs2; cases hs2
                            | ok mem2 =>
                                simp only [hw1, Except.ok.injEq] at hs1
                                simp only [hw2, Except.ok.injEq] at hs2
                                subst hs1; subst hs2
                                rw [← haEq] at hw2
                                exact write?_same_val_preserves_eq hw1 hw2 heq
                    | xmm _ => simp only [Arg.store, Except.ok.injEq] at hs1 hs2; subst hs1; subst hs2; exact heq
                    | imm _ => simp only [Arg.store, Except.ok.injEq] at hs1 hs2; subst hs1; subst hs2; exact heq
                  exact writeSlots_same_vals_preserves_mem horig slots args m1 m2 c₁' c₂' vals.tail
                    hrestAddr hmeq h1 h2

private theorem writeVecSlots_same_vals_preserves_mem {beforeCt : AbsState}
    {textBase returnRip rsp₀ a : Word} {orig₁ orig₂ : Core}
    (horig : CoreLowEquiv beforeCt textBase returnRip rsp₀ orig₁ orig₂) :
    ∀ (slots : List Slot) (args : List Arg) (c₁ c₂ c₁' c₂' : Core) (vals : List RegVal),
      checkSlotAddresses beforeCt slots args = none →
      c₁.memory.bytes a = c₂.memory.bytes a →
      writeVecSlots orig₁ c₁ slots args vals = .ok c₁' →
      writeVecSlots orig₂ c₂ slots args vals = .ok c₂' →
      c₁'.memory.bytes a = c₂'.memory.bytes a
  | [], _, _, _, _, _, _, _, heq, h1, h2 => by cases h1; cases h2; exact heq
  | _ :: _, [], _, _, _, _, _, _, heq, h1, h2 => by cases h1; cases h2; exact heq
  | slot :: slots, arg :: args, c₁, c₂, c₁', c₂', vals, haddr, heq, h1, h2 => by
      obtain ⟨hargAddr, hrestAddr⟩ := zeroCheckSlotAddresses_cons haddr
      unfold writeVecSlots at h1 h2
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h1 h2
          exact writeVecSlots_same_vals_preserves_mem horig slots args c₁ c₂ c₁' c₂' vals hrestAddr heq h1 h2
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h1 h2
          cases hs1 : Arg.storeVec orig₁ slot (vals.headD (.vec 0)) c₁ arg with
          | error _ => simp only [hs1] at h1; cases h1
          | ok m1 =>
              cases hs2 : Arg.storeVec orig₂ slot (vals.headD (.vec 0)) c₂ arg with
              | error _ => simp only [hs2] at h2; cases h2
              | ok m2 =>
                  simp only [hs1] at h1
                  simp only [hs2] at h2
                  have hmeq : m1.memory.bytes a = m2.memory.bytes a := by
                    cases arg with
                    | xmm x =>
                        simp only [Arg.storeVec, Except.ok.injEq] at hs1 hs2
                        subst hs1; subst hs2; exact heq
                    | reg r =>
                        simp only [Arg.storeVec, Except.ok.injEq] at hs1 hs2
                        subst hs1; subst hs2
                        unfold Core.writeReg; split <;> exact heq
                    | mem addr =>
                        have hpubAddr : beforeCt.memAddrSec addr = .pub :=
                          hargAddr addr rfl (by simp [hrole])
                        have haEq : addr.eval orig₁ = addr.eval orig₂ :=
                          memAddr_eval_eq horig hpubAddr
                        simp only [Arg.storeVec, bind, Except.bind, pure, Except.pure] at hs1 hs2
                        cases hvec : slot.vec with
                        | true =>
                            simp only [hvec, ↓reduceIte] at hs1 hs2
                            cases hw1 : c₁.memory.write128? (addr.eval orig₁) (vals.headD (.vec 0)).asVec with
                            | error _ => simp only [hw1] at hs1; cases hs1
                            | ok mem1 =>
                                cases hw2 : c₂.memory.write128? (addr.eval orig₂) (vals.headD (.vec 0)).asVec with
                                | error _ => simp only [hw2] at hs2; cases hs2
                                | ok mem2 =>
                                    simp only [hw1, Except.ok.injEq] at hs1
                                    simp only [hw2, Except.ok.injEq] at hs2
                                    subst hs1; subst hs2
                                    rw [← haEq] at hw2
                                    exact write128?_same_val_preserves_eq hw1 hw2 heq
                        | false =>
                            simp only [hvec, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
                            cases hw1 : c₁.memory.write? slot.width (addr.eval orig₁) (vals.headD (.vec 0)).asWord with
                            | error _ => simp only [hw1] at hs1; cases hs1
                            | ok mem1 =>
                                cases hw2 : c₂.memory.write? slot.width (addr.eval orig₂) (vals.headD (.vec 0)).asWord with
                                | error _ => simp only [hw2] at hs2; cases hs2
                                | ok mem2 =>
                                    simp only [hw1, Except.ok.injEq] at hs1
                                    simp only [hw2, Except.ok.injEq] at hs2
                                    subst hs1; subst hs2
                                    rw [← haEq] at hw2
                                    exact write?_same_val_preserves_eq hw1 hw2 heq
                    | imm _ => simp only [Arg.storeVec, Except.ok.injEq] at hs1 hs2; subst hs1; subst hs2; exact heq
                  exact writeVecSlots_same_vals_preserves_mem horig slots args m1 m2 c₁' c₂' vals.tail
                    hrestAddr hmeq h1 h2

private theorem writeImplicits_memory_eq (c : Core) (imps : List Implicit) (vals : List Word) :
    (writeImplicits c imps vals).memory = c.memory := by
  induction imps generalizing c vals with
  | nil => rw [writeImplicits_nil]
  | cons imp rest ih =>
      unfold writeImplicits
      cases imp.role.writes with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih c vals
      | true =>
          simp only [↓reduceIte]
          rw [ih]
          unfold Core.writeReg; split <;> rfl

private theorem inByteRange_false_of_disjointBuf {beforeCt : AbsState}
    {textBase returnRip rsp₀ off : Word} {orig₁ orig₂ : Core}
    {addr : MemAddr} {len : Nat}
    (horig : CoreLowEquiv beforeCt textBase returnRip rsp₀ orig₁ orig₂)
    (hbuf : beforeCt.memAddrInDisjointBuf addr len = true)
    (hres : inStackReserve beforeCt.stackReserve off = true) :
    inByteRange (addr.eval orig₁) len (rsp₀ + off) = false := by
  have hdisj := memAddrInDisjointBuf_disjoint horig hbuf
  obtain ⟨j, hj, heq⟩ := inStackReserve_eq hres
  cases hr : inByteRange (addr.eval orig₁) len (rsp₀ + off) with
  | false => rfl
  | true =>
      simp only [inByteRange, decide_eq_true_eq] at hr
      exfalso
      apply hdisj ((rsp₀ + off) - addr.eval orig₁).toNat hr j hj
      rw [word_ofNat_toNat, word_add_sub_cancel_right, heq]

private theorem absState_le_stackReserve {a b : AbsState}
    (h : AbsState.le a b = true) : a.stackReserve = b.stackReserve := by
  unfold AbsState.le at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem inStackReserve_of_stackWindow {r : Nat} {off : Word}
    (h : inByteRange (0 - UInt64.ofNat r) r off = true) :
    inStackReserve r off = true := by
  simp only [inStackReserve, inByteRange, decide_eq_true_eq] at h ⊢
  omega

private theorem writeMem_stackReserve (before abs : AbsState) (addr : MemAddr) (len : Nat) (valSec : Sec) :
    (before.writeMem abs addr len valSec).stackReserve = abs.stackReserve := by
  unfold AbsState.writeMem
  cases h : before.memAddrStackOff addr with
  | some _ => rfl
  | none =>
      dsimp only
      split
      · cases valSec <;> rfl
      · cases valSec <;> rfl

private theorem writeScalarSlotsAbs_stackReserve (before : AbsState) (outSec : Sec)
    (abs : AbsState) (slots : List Slot) (args : List Arg) :
    (writeScalarSlotsAbs before outSec abs slots args).stackReserve = abs.stackReserve := by
  induction slots generalizing abs args with
  | nil => rfl
  | cons s ss ih =>
      cases args with
      | nil => rfl
      | cons a aa =>
          unfold writeScalarSlotsAbs
          rw [ih]
          cases s.role <;> cases a <;> first | rfl | exact writeMem_stackReserve _ _ _ _ _

private theorem writeVecSlotsAbs_stackReserve (before : AbsState) (outSec : Sec)
    (abs : AbsState) (slots : List Slot) (args : List Arg) :
    (writeVecSlotsAbs before outSec abs slots args).stackReserve = abs.stackReserve := by
  induction slots generalizing abs args with
  | nil => rfl
  | cons s ss ih =>
      cases args with
      | nil => rfl
      | cons a aa =>
          unfold writeVecSlotsAbs
          rw [ih]
          cases s.role <;> cases a <;> first | rfl | exact writeMem_stackReserve _ _ _ _ _

private theorem writeImplicitsAbs_stackReserve (outSec : Sec) (abs : AbsState) (imps : List Implicit) :
    (writeImplicitsAbs outSec abs imps).stackReserve = abs.stackReserve := by
  induction imps generalizing abs with
  | nil => rfl
  | cons i ii ih =>
      unfold writeImplicitsAbs
      rw [ih]
      split <;> rfl

private theorem applySpOffTracking_stackReserve (before after : AbsState) (o : Op) (args : List Arg) :
    (applySpOffTracking before after o args).stackReserve = after.stackReserve := by
  unfold applySpOffTracking
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl
    · split
      · split <;> rfl
      · rfl
    · rfl

private theorem checkLinearOp_stackReserve {off : Nat} {rip : Word}
    {abs ctPost : AbsState} {o : Op} {args : List Arg}
    (hlin : checkLinearOp off rip abs o args = .ok ctPost) :
    ctPost.stackReserve = abs.stackReserve := by
  unfold checkLinearOp at hlin
  simp only [isHwFpOp_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hlin
  cases ha : checkSlotAddresses abs (desc o).slots args with
  | some _ => simp [ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hlin
  | none =>
      simp only [ha] at hlin
      split at hlin
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hlin
      · cases hvec : (desc o).vecSem with
        | some _ =>
            simp only [hvec, pure, Except.pure, Except.ok.injEq] at hlin
            subst hlin
            exact writeVecSlotsAbs_stackReserve _ _ _ _ _
        | none =>
            simp only [hvec, bind, Except.bind, pure, Except.pure] at hlin
            split at hlin
            · cases hlin
            · cases hlin
              simp only [AbsState.updateFlagsForOp, applySpOffTracking_stackReserve,
                writeImplicitsAbs_stackReserve, writeScalarSlotsAbs_stackReserve]
              cases (desc o).stack with
              | none => rfl
              | pop => rfl
              | push =>
                  cases abs.spOff.getGpr .rsp with
                  | some _ => rfl
                  | none =>
                      generalize hsec : (if isScalarSelfZero o args then (Sec.pub, Sec.pub) else _).1 = sec
                      cases sec <;> rfl

private theorem writeScalarSlots_diff_recorded {beforeCt : AbsState}
    {textBase returnRip rsp₀ off : Word} {orig₁ orig₂ : Core}
    (horig : CoreLowEquiv beforeCt textBase returnRip rsp₀ orig₁ orig₂)
    (hres : inStackReserve beforeCt.stackReserve off = true) :
    ∀ (slots : List Slot) (args : List Arg) (abs : ZeroAbs)
      (c₁ c₂ c₁' c₂' : Core) (vals₁ vals₂ : List Word),
      checkSlotAddresses beforeCt slots args = none →
      hasUntrackableStackMemWrite beforeCt false slots args = false →
      c₁.memory.bytes (rsp₀ + off) = c₂.memory.bytes (rsp₀ + off) →
      c₁'.memory.bytes (rsp₀ + off) ≠ c₂'.memory.bytes (rsp₀ + off) →
      writeSlots orig₁ c₁ slots args vals₁ = .ok c₁' →
      writeSlots orig₂ c₂ slots args vals₂ = .ok c₂' →
      off ∈ (writeScalarSlotsOverlay beforeCt .secret abs slots args).secretStack
  | [], _, _, _, _, _, _, _, _, _, _, heq, hne, h1, h2 => by
      cases h1; cases h2; exact absurd heq hne
  | _ :: _, [], _, _, _, _, _, _, _, _, _, heq, hne, h1, h2 => by
      cases h1; cases h2; exact absurd heq hne
  | slot :: slots, arg :: args, abs, c₁, c₂, c₁', c₂', vals₁, vals₂, haddr, huntr, heq, hne, h1, h2 => by
      obtain ⟨hargAddr, hrestAddr⟩ := zeroCheckSlotAddresses_cons haddr
      unfold hasUntrackableStackMemWrite at huntr
      simp only [Bool.or_eq_false_iff] at huntr
      obtain ⟨huntrHead, huntrTail⟩ := huntr
      unfold writeScalarSlotsOverlay
      unfold writeSlots at h1 h2
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h1 h2 ⊢
          exact writeScalarSlots_diff_recorded horig hres slots args abs c₁ c₂ c₁' c₂' vals₁ vals₂
            hrestAddr huntrTail heq hne h1 h2
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h1 h2 ⊢
          cases hs1 : Arg.store orig₁ slot.width (vals₁.headD 0) c₁ arg with
          | error _ => simp only [hs1] at h1; cases h1
          | ok m1 =>
              cases hs2 : Arg.store orig₂ slot.width (vals₂.headD 0) c₂ arg with
              | error _ => simp only [hs2] at h2; cases h2
              | ok m2 =>
                  simp only [hs1] at h1
                  simp only [hs2] at h2
                  by_cases hmEq : m1.memory.bytes (rsp₀ + off) = m2.memory.bytes (rsp₀ + off)
                  · exact writeScalarSlots_diff_recorded horig hres slots args _ m1 m2 c₁' c₂'
                      vals₁.tail vals₂.tail hrestAddr huntrTail hmEq hne h1 h2
                  · cases arg with
                    | reg r =>
                        simp only [Arg.store, Except.ok.injEq] at hs1 hs2
                        subst hs1; subst hs2
                        have : (c₁.writeReg slot.width r (vals₁.headD 0)).memory.bytes (rsp₀ + off) =
                               (c₂.writeReg slot.width r (vals₂.headD 0)).memory.bytes (rsp₀ + off) := by
                          unfold Core.writeReg; split <;> exact heq
                        exact absurd this hmEq
                    | xmm _ => simp only [Arg.store, Except.ok.injEq] at hs1 hs2; subst hs1; subst hs2; exact absurd heq hmEq
                    | imm _ => simp only [Arg.store, Except.ok.injEq] at hs1 hs2; subst hs1; subst hs2; exact absurd heq hmEq
                    | mem addr =>
                        simp only [hrole, Bool.false_eq_true, ↓reduceIte] at huntrHead
                        simp only [Arg.store, bind, Except.bind, pure, Except.pure] at hs1 hs2
                        cases hw1 : c₁.memory.write? slot.width (addr.eval orig₁) (vals₁.headD 0) with
                        | error _ => simp only [hw1] at hs1; cases hs1
                        | ok mem1 =>
                            cases hw2 : c₂.memory.write? slot.width (addr.eval orig₂) (vals₂.headD 0) with
                            | error _ => simp only [hw2] at hs2; cases hs2
                            | ok mem2 =>
                                simp only [hw1, Except.ok.injEq] at hs1
                                simp only [hw2, Except.ok.injEq] at hs2
                                subst hs1; subst hs2
                                cases hoff : beforeCt.memAddrStackOff addr with
                                | none =>
                                    have hbuf : beforeCt.memAddrInDisjointBuf addr slot.width.bytes = true := by
                                      cases hb : beforeCt.memAddrInDisjointBuf addr slot.width.bytes with
                                      | true => rfl
                                      | false => simp [hoff, hb] at huntrHead
                                    have hout1 := inByteRange_false_of_disjointBuf horig hbuf hres
                                    have hpubAddr : beforeCt.memAddrSec addr = .pub :=
                                      hargAddr addr rfl (by simp [hrole])
                                    have haEq : addr.eval orig₁ = addr.eval orig₂ :=
                                      memAddr_eval_eq horig hpubAddr
                                    have hout2 : inByteRange (addr.eval orig₂) slot.width.bytes (rsp₀ + off) = false := by
                                      rw [← haEq]; exact hout1
                                    exact absurd ((write?_other_byte hw1 hout1).trans
                                      (heq.trans (write?_other_byte hw2 hout2).symm)) hmEq
                                | some baseOff =>
                                    obtain ⟨hev1, hev2⟩ := memAddr_eval_of_stackOff horig hoff
                                    rw [hev1] at hw1; rw [hev2] at hw2
                                    have hin : inByteRange baseOff slot.width.bytes off = true := by
                                      cases hr : inByteRange baseOff slot.width.bytes off with
                                      | true => rfl
                                      | false =>
                                          have hout : inByteRange (rsp₀ + baseOff) slot.width.bytes (rsp₀ + off) = false := by
                                            rw [inByteRange_shift]; exact hr
                                          have h1' := write?_other_byte hw1 hout
                                          have h2' := write?_other_byte hw2 hout
                                          exact absurd (h1'.trans (heq.trans h2'.symm)) hmEq
                                    have hmem1 : off ∈ (writeScalarArgOverlay beforeCt .secret abs slot (.mem addr)).secretStack := by
                                      unfold writeScalarArgOverlay ZeroAbs.recordMemWrite ZeroAbs.recordStackWrite
                                      dsimp only
                                      rw [hoff]
                                      apply (mem_foldl_insertDedup_iff _ _ _).mpr
                                      right
                                      exact mem_byteOffsets_of_inByteRange hin
                                    exact (everSecretLe_writeScalarSlotsOverlay beforeCt .secret slots args _).stack off hmem1

/-! ### Note on `Slot.bytes` vs `Slot.width.bytes` for Scalar & Vector Rows -/

private theorem writeVecSlots_diff_recorded {beforeCt : AbsState}
    {textBase returnRip rsp₀ off : Word} {orig₁ orig₂ : Core}
    (horig : CoreLowEquiv beforeCt textBase returnRip rsp₀ orig₁ orig₂)
    (hres : inStackReserve beforeCt.stackReserve off = true) :
    ∀ (slots : List Slot) (args : List Arg) (abs : ZeroAbs)
      (c₁ c₂ c₁' c₂' : Core) (vals₁ vals₂ : List RegVal),
      checkSlotAddresses beforeCt slots args = none →
      hasUntrackableStackMemWrite beforeCt true slots args = false →
      c₁.memory.bytes (rsp₀ + off) = c₂.memory.bytes (rsp₀ + off) →
      c₁'.memory.bytes (rsp₀ + off) ≠ c₂'.memory.bytes (rsp₀ + off) →
      writeVecSlots orig₁ c₁ slots args vals₁ = .ok c₁' →
      writeVecSlots orig₂ c₂ slots args vals₂ = .ok c₂' →
      off ∈ (writeVecSlotsOverlay beforeCt .secret abs slots args).secretStack
  | [], _, _, _, _, _, _, _, _, _, _, heq, hne, h1, h2 => by
      cases h1; cases h2; exact absurd heq hne
  | _ :: _, [], _, _, _, _, _, _, _, _, _, heq, hne, h1, h2 => by
      cases h1; cases h2; exact absurd heq hne
  | slot :: slots, arg :: args, abs, c₁, c₂, c₁', c₂', vals₁, vals₂, haddr, huntr, heq, hne, h1, h2 => by
      obtain ⟨hargAddr, hrestAddr⟩ := zeroCheckSlotAddresses_cons haddr
      unfold hasUntrackableStackMemWrite at huntr
      simp only [Bool.or_eq_false_iff] at huntr
      obtain ⟨huntrHead, huntrTail⟩ := huntr
      unfold writeVecSlotsOverlay
      unfold writeVecSlots at h1 h2
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h1 h2 ⊢
          exact writeVecSlots_diff_recorded horig hres slots args abs c₁ c₂ c₁' c₂' vals₁ vals₂
            hrestAddr huntrTail heq hne h1 h2
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h1 h2 ⊢
          cases hs1 : Arg.storeVec orig₁ slot (vals₁.headD (.vec 0)) c₁ arg with
          | error _ => simp only [hs1] at h1; cases h1
          | ok m1 =>
              cases hs2 : Arg.storeVec orig₂ slot (vals₂.headD (.vec 0)) c₂ arg with
              | error _ => simp only [hs2] at h2; cases h2
              | ok m2 =>
                  simp only [hs1] at h1
                  simp only [hs2] at h2
                  by_cases hmEq : m1.memory.bytes (rsp₀ + off) = m2.memory.bytes (rsp₀ + off)
                  · exact writeVecSlots_diff_recorded horig hres slots args _ m1 m2 c₁' c₂'
                      vals₁.tail vals₂.tail hrestAddr huntrTail hmEq hne h1 h2
                  · cases arg with
                    | xmm _ =>
                        simp only [Arg.storeVec, Except.ok.injEq] at hs1 hs2
                        subst hs1; subst hs2; exact absurd heq hmEq
                    | reg r =>
                        simp only [Arg.storeVec, Except.ok.injEq] at hs1 hs2
                        subst hs1; subst hs2
                        have : (c₁.writeReg slot.width r (vals₁.headD (.vec 0)).asWord).memory.bytes (rsp₀ + off) =
                               (c₂.writeReg slot.width r (vals₂.headD (.vec 0)).asWord).memory.bytes (rsp₀ + off) := by
                          unfold Core.writeReg; split <;> exact heq
                        exact absurd this hmEq
                    | imm _ => simp only [Arg.storeVec, Except.ok.injEq] at hs1 hs2; subst hs1; subst hs2; exact absurd heq hmEq
                    | mem addr =>
                        simp only [hrole, ↓reduceIte] at huntrHead
                        simp only [Arg.storeVec, bind, Except.bind, pure, Except.pure] at hs1 hs2
                        cases hoff : beforeCt.memAddrStackOff addr with
                        | none =>
                            have hbuf : beforeCt.memAddrInDisjointBuf addr slot.bytes = true := by
                              cases hb : beforeCt.memAddrInDisjointBuf addr slot.bytes with
                              | true => rfl
                              | false => simp [hoff, hb] at huntrHead
                            have hpubAddr : beforeCt.memAddrSec addr = .pub :=
                              hargAddr addr rfl (by simp [hrole])
                            have haEq : addr.eval orig₁ = addr.eval orig₂ :=
                              memAddr_eval_eq horig hpubAddr
                            cases hvec : slot.vec with
                            | true =>
                                simp only [hvec, ↓reduceIte] at hs1 hs2
                                cases hw1 : c₁.memory.write128? (addr.eval orig₁) (vals₁.headD (.vec 0)).asVec with
                                | error _ => simp only [hw1] at hs1; cases hs1
                                | ok mem1 =>
                                    cases hw2 : c₂.memory.write128? (addr.eval orig₂) (vals₂.headD (.vec 0)).asVec with
                                    | error _ => simp only [hw2] at hs2; cases hs2
                                    | ok mem2 =>
                                        simp only [hw1, Except.ok.injEq] at hs1
                                        simp only [hw2, Except.ok.injEq] at hs2
                                        subst hs1; subst hs2
                                        have hbuf16 : beforeCt.memAddrInDisjointBuf addr 16 = true := by
                                          simpa only [Slot.bytes, hvec, ↓reduceIte] using hbuf
                                        have hout1 := inByteRange_false_of_disjointBuf horig hbuf16 hres
                                        have hout2 : inByteRange (addr.eval orig₂) 16 (rsp₀ + off) = false := by
                                          rw [← haEq]; exact hout1
                                        exact absurd ((write128?_other_byte hw1 hout1).trans
                                          (heq.trans (write128?_other_byte hw2 hout2).symm)) hmEq
                            | false =>
                                simp only [hvec, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
                                cases hw1 : c₁.memory.write? slot.width (addr.eval orig₁) (vals₁.headD (.vec 0)).asWord with
                                | error _ => simp only [hw1] at hs1; cases hs1
                                | ok mem1 =>
                                    cases hw2 : c₂.memory.write? slot.width (addr.eval orig₂) (vals₂.headD (.vec 0)).asWord with
                                    | error _ => simp only [hw2] at hs2; cases hs2
                                    | ok mem2 =>
                                        simp only [hw1, Except.ok.injEq] at hs1
                                        simp only [hw2, Except.ok.injEq] at hs2
                                        subst hs1; subst hs2
                                        have hbufW : beforeCt.memAddrInDisjointBuf addr slot.width.bytes = true := by
                                          simpa only [Slot.bytes, hvec, Bool.false_eq_true, ↓reduceIte] using hbuf
                                        have hout1 := inByteRange_false_of_disjointBuf horig hbufW hres
                                        have hout2 : inByteRange (addr.eval orig₂) slot.width.bytes (rsp₀ + off) = false := by
                                          rw [← haEq]; exact hout1
                                        exact absurd ((write?_other_byte hw1 hout1).trans
                                          (heq.trans (write?_other_byte hw2 hout2).symm)) hmEq
                        | some baseOff =>
                            obtain ⟨hev1, hev2⟩ := memAddr_eval_of_stackOff horig hoff
                            cases hvec : slot.vec with
                            | true =>
                                simp only [hvec, ↓reduceIte] at hs1 hs2
                                cases hw1 : c₁.memory.write128? (addr.eval orig₁) (vals₁.headD (.vec 0)).asVec with
                                | error _ => simp only [hw1] at hs1; cases hs1
                                | ok mem1 =>
                                    cases hw2 : c₂.memory.write128? (addr.eval orig₂) (vals₂.headD (.vec 0)).asVec with
                                    | error _ => simp only [hw2] at hs2; cases hs2
                                    | ok mem2 =>
                                        simp only [hw1, Except.ok.injEq] at hs1
                                        simp only [hw2, Except.ok.injEq] at hs2
                                        subst hs1; subst hs2
                                        rw [hev1] at hw1; rw [hev2] at hw2
                                        have hin : inByteRange baseOff 16 off = true := by
                                          cases hr : inByteRange baseOff 16 off with
                                          | true => rfl
                                          | false =>
                                              have hout : inByteRange (rsp₀ + baseOff) 16 (rsp₀ + off) = false := by
                                                rw [inByteRange_shift]; exact hr
                                              exact absurd ((write128?_other_byte hw1 hout).trans
                                                (heq.trans (write128?_other_byte hw2 hout).symm)) hmEq
                                        have hmem1 : off ∈ (writeVecArgOverlay beforeCt .secret abs slot (.mem addr)).secretStack := by
                                          unfold writeVecArgOverlay ZeroAbs.recordMemWrite ZeroAbs.recordStackWrite Slot.bytes
                                          simp only [hoff, hvec, ↓reduceIte]
                                          exact (mem_foldl_insertDedup_iff _ _ _).mpr
                                            (Or.inr (mem_byteOffsets_of_inByteRange hin))
                                        exact (everSecretLe_writeVecSlotsOverlay beforeCt .secret slots args _).stack off hmem1
                            | false =>
                                simp only [hvec, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
                                cases hw1 : c₁.memory.write? slot.width (addr.eval orig₁) (vals₁.headD (.vec 0)).asWord with
                                | error _ => simp only [hw1] at hs1; cases hs1
                                | ok mem1 =>
                                    cases hw2 : c₂.memory.write? slot.width (addr.eval orig₂) (vals₂.headD (.vec 0)).asWord with
                                    | error _ => simp only [hw2] at hs2; cases hs2
                                    | ok mem2 =>
                                        simp only [hw1, Except.ok.injEq] at hs1
                                        simp only [hw2, Except.ok.injEq] at hs2
                                        subst hs1; subst hs2
                                        rw [hev1] at hw1; rw [hev2] at hw2
                                        have hin : inByteRange baseOff slot.width.bytes off = true := by
                                          cases hr : inByteRange baseOff slot.width.bytes off with
                                          | true => rfl
                                          | false =>
                                              have hout : inByteRange (rsp₀ + baseOff) slot.width.bytes (rsp₀ + off) = false := by
                                                rw [inByteRange_shift]; exact hr
                                              exact absurd ((write?_other_byte hw1 hout).trans
                                                (heq.trans (write?_other_byte hw2 hout).symm)) hmEq
                                        have hmem1 : off ∈ (writeVecArgOverlay beforeCt .secret abs slot (.mem addr)).secretStack := by
                                          unfold writeVecArgOverlay ZeroAbs.recordMemWrite ZeroAbs.recordStackWrite Slot.bytes
                                          simp only [hoff, hvec, Bool.false_eq_true, ↓reduceIte]
                                          exact (mem_foldl_insertDedup_iff _ _ _).mpr
                                            (Or.inr (mem_byteOffsets_of_inByteRange hin))
                                        exact (everSecretLe_writeVecSlotsOverlay beforeCt .secret slots args _).stack off hmem1

private theorem stepLinear_diff_recorded {off : Nat} {rip textBase returnRip rsp₀ soff : Word}
    {abs : ZeroAbs} {ctPost : AbsState} {o : Op} {args : List Arg}
    {s₁ s₂ : ByteEval.State} {f₁ f₂ : Core} {out₁ out₂ : SemOut}
    (heq : LowEquiv abs.ct textBase returnRip rsp₀ s₁ s₂)
    (hlin : checkLinearOp off rip abs.ct o args = .ok ctPost)
    (hres : inStackReserve abs.ct.stackReserve soff = true)
    (hpushOk : linearOutSec abs.ct o args = .secret →
      (desc o).vecSem.isNone = true → (desc o).stack = .push →
      (abs.ct.spOff.getGpr .rsp).isNone = false)
    (hmemOk : linearOutSec abs.ct o args = .secret →
      hasUntrackableStackMemWrite abs.ct (desc o).vecSem.isSome (desc o).slots args = false)
    (hrun1 : o.run args s₁.core (s₁.flags.restrict (desc o).flagsIn) = .ok (f₁, out₁))
    (hrun2 : o.run args s₂.core (s₂.flags.restrict (desc o).flagsIn) = .ok (f₂, out₂))
    (hpreEq : s₁.core.memory.bytes (rsp₀ + soff) = s₂.core.memory.bytes (rsp₀ + soff))
    (hpostNe : f₁.memory.bytes (rsp₀ + soff) ≠ f₂.memory.bytes (rsp₀ + soff)) :
    soff ∈ (stepLinearOverlay abs ctPost o args).secretStack := by
  have haddr : checkSlotAddresses abs.ct (desc o).slots args = none := by
    unfold checkLinearOp at hlin
    simp only [isHwFpOp_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hlin
    cases ha : checkSlotAddresses abs.ct (desc o).slots args with
    | none => rfl
    | some bad => simp [ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hlin
  have hrsp : (desc o).stack ≠ .none → abs.ct.gpr.getGpr .rsp = .pub := by
    intro hne
    unfold checkLinearOp at hlin
    simp only [isHwFpOp_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hlin
    rw [haddr] at hlin
    cases hs : abs.ct.gpr.getGpr .rsp with
    | pub => rfl
    | secret =>
        have h1 : ((desc o).stack != .none) = true := bne_iff_ne.mpr hne
        simp [h1, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hlin
  unfold stepLinearOverlay
  apply (applyZeroIdiom_everSecret abs _ o args).stack
  cases hout : linearOutSec abs.ct o args with
  | pub =>
      -- When outSec = .pub, both runs write identical values to identical addresses, contradicting hpostNe!
      exfalso
      unfold Op.run at hrun1 hrun2
      cases hvec : (desc o).vecSem with
      | some vecFn =>
          simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun1 hrun2
          cases hr1 : readVecSlots s₁.core (desc o).slots args with
          | error _ => simp [hr1] at hrun1
          | ok vs1 =>
              cases hr2 : readVecSlots s₂.core (desc o).slots args with
              | error _ => simp [hr2] at hrun2
              | ok vs2 =>
                  simp only [hr1] at hrun1
                  simp only [hr2] at hrun2
                  cases hw1 : writeVecSlots s₁.core s₁.core (desc o).slots args (vecFn vs1) with
                  | error _ => simp [hw1] at hrun1
                  | ok c1' =>
                      cases hw2 : writeVecSlots s₂.core s₂.core (desc o).slots args (vecFn vs2) with
                      | error _ => simp [hw2] at hrun2
                      | ok c2' =>
                          simp only [hw1, Except.ok.injEq, Prod.mk.injEq] at hrun1
                          simp only [hw2, Except.ok.injEq, Prod.mk.injEq] at hrun2
                          obtain ⟨rfl, _⟩ := hrun1
                          obtain ⟨rfl, _⟩ := hrun2
                          have hvalEq : vecFn vs1 = vecFn vs2 := by
                            unfold linearOutSec at hout
                            dsimp only at hout
                            rw [hvec] at hout
                            by_cases hvz : isVecSelfZero o args = true
                            · obtain ⟨_, f', _, hf', hr1', hr2', hfv1, hfv2⟩ :=
                                isVecSelfZero_eq hvz s₁.core s₂.core
                              rw [hvec, Option.some.injEq] at hf'
                              subst hf'
                              rw [hr1, Except.ok.injEq] at hr1'
                              rw [hr2, Except.ok.injEq] at hr2'
                              subst hr1'; subst hr2'
                              rw [hfv1, hfv2]
                            · have hvzF : isVecSelfZero o args = false := Bool.eq_false_iff.mpr hvz
                              simp only [hvzF, Bool.false_eq_true, ↓reduceIte] at hout
                              have hrd := readVecSlots_sound heq.core (desc o).slots args haddr
                              rw [hout] at hrd
                              simp only [hr1, hr2, ExceptMemRel] at hrd
                              rw [hrd trivial]
                          rw [← hvalEq] at hw2
                          exact hpostNe (writeVecSlots_same_vals_preserves_mem heq.core
                            (desc o).slots args s₁.core s₂.core c1' c2' (vecFn vs1) haddr hpreEq hw1 hw2)
      | none =>
          simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun1 hrun2
          cases hi1 : o.inputs args s₁.core with
          | error _ => simp [hi1] at hrun1
          | ok in1 =>
              cases hi2 : o.inputs args s₂.core with
              | error _ => simp [hi2] at hrun2
              | ok in2 =>
                  simp only [hi1] at hrun1; simp only [hi2] at hrun2
                  cases hs1 : (desc o).sem ⟨in1, s₁.flags.restrict (desc o).flagsIn⟩ with
                  | error _ => simp [hs1] at hrun1
                  | ok so1 =>
                      cases hs2 : (desc o).sem ⟨in2, s₂.flags.restrict (desc o).flagsIn⟩ with
                      | error _ => simp [hs2] at hrun2
                      | ok so2 =>
                          simp only [hs1] at hrun1; simp only [hs2] at hrun2
                          cases hst1 : o.stage s₁.core so1 with
                          | error _ => simp [hst1] at hrun1
                          | ok st1 =>
                              cases hst2 : o.stage s₂.core so2 with
                              | error _ => simp [hst2] at hrun2
                              | ok st2 =>
                                  simp only [hst1] at hrun1; simp only [hst2] at hrun2
                                  cases hw1 : writeSlots s₁.core st1 (desc o).slots args so1.results with
                                  | error _ => simp [hw1] at hrun1
                                  | ok ws1 =>
                                      cases hw2 : writeSlots s₂.core st2 (desc o).slots args so2.results with
                                      | error _ => simp [hw2] at hrun2
                                      | ok ws2 =>
                                          simp only [hw1, Except.ok.injEq, Prod.mk.injEq] at hrun1
                                          simp only [hw2, Except.ok.injEq, Prod.mk.injEq] at hrun2
                                          obtain ⟨rfl, _⟩ := hrun1
                                          obtain ⟨rfl, _⟩ := hrun2
                                          have hsoEq : so1 = so2 := by
                                            unfold linearOutSec at hout
                                            dsimp only at hout
                                            rw [hvec] at hout
                                            dsimp only at hout
                                            by_cases hsz : isScalarSelfZero o args = true
                                            · obtain ⟨_, so', _, hi1', hi2', hse1, hse2⟩ :=
                                                isScalarSelfZero_sem_eq hsz s₁.core s₂.core
                                                  (s₁.flags.restrict (desc o).flagsIn)
                                                  (s₂.flags.restrict (desc o).flagsIn)
                                              rw [hi1, Except.ok.injEq] at hi1'
                                              rw [hi2, Except.ok.injEq] at hi2'
                                              subst hi1'; subst hi2'
                                              rw [hs1, Except.ok.injEq] at hse1
                                              rw [hs2, Except.ok.injEq] at hse2
                                              exact hse1.trans hse2.symm
                                            · have hszF : isScalarSelfZero o args = false := Bool.eq_false_iff.mpr hsz
                                              simp only [hszF, Bool.false_eq_true, ↓reduceIte] at hout
                                              obtain ⟨hslotP, hrest1⟩ := Sec.join_eq_pub hout
                                              obtain ⟨himpP, hrest2⟩ := Sec.join_eq_pub hrest1
                                              obtain ⟨hflP, hpopP⟩ := Sec.join_eq_pub hrest2
                                              have hinRel := op_inputs_sound heq.core o args haddr hrsp
                                              dsimp only at hinRel
                                              rw [hslotP, himpP] at hinRel
                                              have hinEq : in1 = in2 := by
                                                cases hsk : (desc o).stack with
                                                | none | push =>
                                                    simp only [hsk, Sec.join, hi1, hi2, ExceptMemRel] at hinRel
                                                    exact hinRel trivial
                                                | pop =>
                                                    simp only [hsk] at hpopP hinRel
                                                    cases hsp : abs.ct.spOff.getGpr .rsp with
                                                    | none =>
                                                        simp only [hsp] at hpopP hinRel
                                                        rw [hpopP] at hinRel
                                                        simp only [Sec.join, hi1, hi2, ExceptMemRel] at hinRel
                                                        exact hinRel trivial
                                                    | some curSp =>
                                                        simp only [hsp] at hpopP hinRel
                                                        rw [hpopP] at hinRel
                                                        simp only [Sec.join, hi1, hi2, ExceptMemRel] at hinRel
                                                        exact hinRel trivial
                                              have hflEq := flags_restrict_eq_of_pub heq.flagPub hflP
                                              rw [hinEq, hflEq] at hs1
                                              rw [hs1, Except.ok.injEq] at hs2
                                              exact hs2
                                          subst hsoEq
                                          have hstEq : st1.memory.bytes (rsp₀ + soff) = st2.memory.bytes (rsp₀ + soff) := by
                                            unfold Op.stage at hst1 hst2
                                            cases hsk : (desc o).stack with
                                            | none =>
                                                simp only [hsk, pure, Except.pure, Except.ok.injEq] at hst1 hst2
                                                subst hst1; subst hst2; exact hpreEq
                                            | pop =>
                                                simp only [hsk, pure, Except.pure, Except.ok.injEq] at hst1 hst2
                                                subst hst1; subst hst2; exact hpreEq
                                            | push =>
                                                have hrspEq : s₁.core.readReg .rsp = s₂.core.readReg .rsp :=
                                                  heq.core.gpr .rsp (hrsp (by simp [hsk]))
                                                simp only [hsk, bind, Except.bind, pure, Except.pure] at hst1 hst2
                                                cases hm1 : s₁.core.memory.write64? (s₁.core.readReg .rsp - 8) (so1.results.headD 0) with
                                                | error _ => simp only [hm1] at hst1; cases hst1
                                                | ok mem1 =>
                                                    cases hm2 : s₂.core.memory.write64? (s₂.core.readReg .rsp - 8) (so1.results.headD 0) with
                                                    | error _ => simp only [hm2] at hst2; cases hst2
                                                    | ok mem2 =>
                                                        simp only [hm1, Except.ok.injEq] at hst1
                                                        simp only [hm2, Except.ok.injEq] at hst2
                                                        subst hst1; subst hst2
                                                        rw [← hrspEq] at hm2
                                                        exact write?_same_val_preserves_eq hm1 hm2 hpreEq
                                          have hwsEq := writeSlots_same_vals_preserves_mem heq.core
                                            (desc o).slots args st1 st2 ws1 ws2 so1.results haddr hstEq hw1 hw2
                                          rw [writeImplicits_memory_eq, writeImplicits_memory_eq] at hpostNe
                                          exact hpostNe hwsEq
  | secret =>
      have huntr := hmemOk hout
      unfold Op.run at hrun1 hrun2
      cases hvec : (desc o).vecSem with
      | some vecFn =>
          simp only [hvec, Option.isSome_some] at huntr
          simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun1 hrun2 ⊢
          cases hr1 : readVecSlots s₁.core (desc o).slots args with
          | error _ => simp [hr1] at hrun1
          | ok vs1 =>
              cases hr2 : readVecSlots s₂.core (desc o).slots args with
              | error _ => simp [hr2] at hrun2
              | ok vs2 =>
                  simp only [hr1] at hrun1; simp only [hr2] at hrun2
                  cases hw1 : writeVecSlots s₁.core s₁.core (desc o).slots args (vecFn vs1) with
                  | error _ => simp [hw1] at hrun1
                  | ok c1' =>
                      cases hw2 : writeVecSlots s₂.core s₂.core (desc o).slots args (vecFn vs2) with
                      | error _ => simp [hw2] at hrun2
                      | ok c2' =>
                          simp only [hw1, Except.ok.injEq, Prod.mk.injEq] at hrun1
                          simp only [hw2, Except.ok.injEq, Prod.mk.injEq] at hrun2
                          obtain ⟨rfl, _⟩ := hrun1; obtain ⟨rfl, _⟩ := hrun2
                          exact writeVecSlots_diff_recorded heq.core hres (desc o).slots args _ s₁.core s₂.core
                            c1' c2' (vecFn vs1) (vecFn vs2) haddr huntr hpreEq hpostNe hw1 hw2
      | none =>
          simp only [hvec, Option.isSome_none] at huntr
          simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun1 hrun2 ⊢
          cases hi1 : o.inputs args s₁.core with
          | error _ => simp [hi1] at hrun1
          | ok in1 =>
              cases hi2 : o.inputs args s₂.core with
              | error _ => simp [hi2] at hrun2
              | ok in2 =>
                  simp only [hi1] at hrun1; simp only [hi2] at hrun2
                  cases hs1 : (desc o).sem ⟨in1, s₁.flags.restrict (desc o).flagsIn⟩ with
                  | error _ => simp [hs1] at hrun1
                  | ok so1 =>
                      cases hs2 : (desc o).sem ⟨in2, s₂.flags.restrict (desc o).flagsIn⟩ with
                      | error _ => simp [hs2] at hrun2
                      | ok so2 =>
                          simp only [hs1] at hrun1; simp only [hs2] at hrun2
                          cases hst1 : o.stage s₁.core so1 with
                          | error _ => simp [hst1] at hrun1
                          | ok st1 =>
                              cases hst2 : o.stage s₂.core so2 with
                              | error _ => simp [hst2] at hrun2
                              | ok st2 =>
                                  simp only [hst1] at hrun1; simp only [hst2] at hrun2
                                  cases hw1 : writeSlots s₁.core st1 (desc o).slots args so1.results with
                                  | error _ => simp [hw1] at hrun1
                                  | ok ws1 =>
                                      cases hw2 : writeSlots s₂.core st2 (desc o).slots args so2.results with
                                      | error _ => simp [hw2] at hrun2
                                      | ok ws2 =>
                                          simp only [hw1, Except.ok.injEq, Prod.mk.injEq] at hrun1
                                          simp only [hw2, Except.ok.injEq, Prod.mk.injEq] at hrun2
                                          obtain ⟨rfl, _⟩ := hrun1; obtain ⟨rfl, _⟩ := hrun2
                                          rw [writeImplicits_memory_eq, writeImplicits_memory_eq] at hpostNe
                                          apply (everSecretLe_writeImplicitsOverlay (desc o).implicit _).stack
                                          by_cases hstEq : st1.memory.bytes (rsp₀ + soff) = st2.memory.bytes (rsp₀ + soff)
                                          · exact writeScalarSlots_diff_recorded heq.core hres (desc o).slots args _
                                              st1 st2 ws1 ws2 so1.results so2.results haddr huntr hstEq hpostNe hw1 hw2
                                          · apply (everSecretLe_writeScalarSlotsOverlay abs.ct .secret (desc o).slots args _).stack
                                            unfold Op.stage at hst1 hst2
                                            cases hsk : (desc o).stack with
                                            | none =>
                                                simp only [hsk, pure, Except.pure, Except.ok.injEq] at hst1 hst2
                                                subst hst1; subst hst2; exact absurd hpreEq hstEq
                                            | pop =>
                                                simp only [hsk, pure, Except.pure, Except.ok.injEq] at hst1 hst2
                                                subst hst1; subst hst2; exact absurd hpreEq hstEq
                                            | push =>
                                                simp only [hsk, bind, Except.bind, pure, Except.pure] at hst1 hst2
                                                cases hm1 : s₁.core.memory.write64? (s₁.core.readReg .rsp - 8) (so1.results.headD 0) with
                                                | error _ => simp only [hm1] at hst1; cases hst1
                                                | ok mem1 =>
                                                    cases hm2 : s₂.core.memory.write64? (s₂.core.readReg .rsp - 8) (so2.results.headD 0) with
                                                    | error _ => simp only [hm2] at hst2; cases hst2
                                                    | ok mem2 =>
                                                        simp only [hm1, Except.ok.injEq] at hst1
                                                        simp only [hm2, Except.ok.injEq] at hst2
                                                        subst hst1; subst hst2
                                                        have hspSome := hpushOk hout (by simp [hvec]) hsk
                                                        cases hsp : abs.ct.spOff.getGpr .rsp with
                                                        | none => simp [hsp] at hspSome
                                                        | some curSp =>
                                                            obtain ⟨hs1r, hs2r⟩ := heq.core.spOff .rsp curSp hsp
                                                            rw [hs1r, word_add_sub_assoc] at hm1
                                                            rw [hs2r, word_add_sub_assoc] at hm2
                                                            have hin : inByteRange (curSp - 8) 8 soff = true := by
                                                              cases hr : inByteRange (curSp - 8) 8 soff with
                                                              | true => rfl
                                                              | false =>
                                                                  have houtR : inByteRange (rsp₀ + (curSp - 8)) 8 (rsp₀ + soff) = false := by
                                                                    rw [inByteRange_shift]; exact hr
                                                                  exact absurd ((write?_other_byte hm1 houtR).trans
                                                                    (hpreEq.trans (write?_other_byte hm2 houtR).symm)) hstEq
                                                            simp only [ZeroAbs.recordStackWrite]
                                                            exact (mem_foldl_insertDedup_iff _ _ _).mpr
                                                              (Or.inr (mem_byteOffsets_of_inByteRange hin))

/-! ### Exit Obligation Lemma & Single-Step 2-Execution Soundness -/

/-- Concrete single-run exit-path zeroization guarantee with respect to `exitAbs`. -/
structure ExitZeroizedAt (policy : ZeroPolicy) (rsp₀ : Word) (exitAbs : ZeroAbs) (c : Core) : Prop where
  gprZero : ∀ r : GPR, r ≠ .rsp → exitAbs.gprEverSecret.getGpr r = true →
    policy.allowedSecretOutGprs.contains r = false → c.readReg r = 0
  xmmZero : ∀ x : XMM, exitAbs.xmmEverSecret.getXmm x = true →
    policy.allowedSecretOutXmms.contains x = false → c.readXmm x = 0
  stackZero : ∀ off ∈ exitAbs.secretStack, c.memory.bytes (rsp₀ + off) = 0

private theorem checkExitObligation_none_sound {policy : ZeroPolicy} {abs : ZeroAbs}
    {rsp₀ : Word} {c : Core}
    (hz : ZeroConcreteSingle abs rsp₀ c)
    (hok : checkExitObligation policy abs = none) :
    ExitZeroizedAt policy rsp₀ abs c := by
  unfold checkExitObligation at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i hg
    split at hok
    · cases hok
    · rename_i hx
      split at hok
      · cases hok
      · rename_i hs
        have hgAll := List.find?_eq_none.mp hg
        have hxAll := List.find?_eq_none.mp hx
        have hsAll := List.find?_eq_none.mp hs
        refine ⟨fun r hrsp hever hall => ?_, fun x hever hall => ?_, fun off hoff => ?_⟩
        · have hp := hgAll r (mem_allGprs r)
          cases hzR : abs.gprZero.getGpr r with
          | true => exact hz.gprZero r hzR
          | false =>
              have hne : (r != .rsp) = true := bne_iff_ne.mpr hrsp
              simp [hne, hever, hzR] at hp
              have hct : policy.allowedSecretOutGprs.contains r = true := List.contains_iff_mem.mpr hp
              rw [hall] at hct; cases hct
        · have hp := hxAll x (mem_allXmms x)
          cases hzX : abs.xmmZero.getXmm x with
          | true => exact hz.xmmZero x hzX
          | false =>
              simp [hever, hzX] at hp
              have hct : policy.allowedSecretOutXmms.contains x = true := List.contains_iff_mem.mpr hp
              rw [hall] at hct; cases hct
        · have hp := hsAll off hoff
          have hcont : abs.zeroStack.contains off = true := by
            cases hct : abs.zeroStack.contains off <;> simp_all
          exact hz.zeroStack off (List.contains_iff_mem.mp hcont)

private theorem exitZeroizedAt_setRsp {policy : ZeroPolicy} {rsp₀ newRsp : Word}
    {exitAbs : ZeroAbs} {c : Core}
    (hz : ExitZeroizedAt policy rsp₀ exitAbs c) :
    ExitZeroizedAt policy rsp₀ exitAbs (c.setReg .rsp newRsp) :=
  { gprZero := fun r hrsp hev hall => by
      simp [Core.setReg, Core.readReg, Registers.set, hrsp]
      exact hz.gprZero r hrsp hev hall
    xmmZero := hz.xmmZero
    stackZero := hz.stackZero }

/-- Helper connecting `checkZeroInstr` on a non-control op to `Ct.checkInstr`. -/
private theorem checkInstr_of_linear {textSize off : Nat} {rip : Word}
    {ct ctPost : AbsState} {o : Op} {args : List Arg} {decodedLen : Nat}
    (hnonCtrl :
      (∀ d, o.mn = .call → args = [.imm d] → False) ∧
      (∀ d, o.mn = .jmp → args = [.imm d] → False) ∧
      (∀ c d, o.mn = .jcc c → args = [.imm d] → False) ∧
      (o.mn = .ret → args = [] → False))
    (hlin : checkLinearOp off rip ct o args = .ok ctPost)
    (hlt : off + decodedLen < textSize) :
    checkInstr textSize off rip ct ⟨.op o args, decodedLen⟩ = .ok [(off + decodedLen, ctPost)] := by
  unfold checkInstr
  dsimp only
  split
  · rename_i d hmn; exact absurd rfl (hnonCtrl.1 d hmn)
  · rename_i d hmn; exact absurd rfl (hnonCtrl.2.1 d hmn)
  · rename_i c d hmn; exact absurd rfl (hnonCtrl.2.2.1 c d hmn)
  · rename_i hmn; exact absurd rfl (hnonCtrl.2.2.2 hmn)
  · have hnb : (!(decide (off + decodedLen < textSize))) = false := by simp [hlt]
    simp [hlin, hnb, bind, Except.bind, pure, Except.pure]

private theorem checkZeroInstr_linear_sound {textSize off : Nat}
    {textBase returnRip rsp₀ : Word} {abs : ZeroAbs} {o : Op} {args : List Arg} {decodedLen : Nat}
    {succs : ZeroStepSuccs} {s₁ s₂ n₁ n₂ : ByteEval.State}
    (heq : LowEquiv abs.ct textBase returnRip rsp₀ s₁ s₂)
    (hz₁ : ZeroConcreteSingle abs rsp₀ s₁.core)
    (hz₂ : ZeroConcreteSingle abs rsp₀ s₂.core)
    (hrip : s₁.rip = textBase + UInt64.ofNat off)
    (hnonCtrl :
      (∀ d, o.mn = .call → args = [.imm d] → False) ∧
      (∀ d, o.mn = .jmp → args = [.imm d] → False) ∧
      (∀ c d, o.mn = .jcc c → args = [.imm d] → False) ∧
      (o.mn = .ret → args = [] → False))
    (hchk : checkZeroLinear textSize off (textBase + UInt64.ofNat off) abs o args decodedLen = .ok succs)
    (hex₁ : ByteEval.execute ⟨.op o args, decodedLen⟩ s₁ = .ok n₁)
    (hex₂ : ByteEval.execute ⟨.op o args, decodedLen⟩ s₂ = .ok n₂) :
    (executeTrace ⟨.op o args, decodedLen⟩ s₁).1 = (executeTrace ⟨.op o args, decodedLen⟩ s₂).1 ∧
    ∃ succOff succAbs, (succOff, succAbs) ∈ succs ∧
      n₁.rip = textBase + UInt64.ofNat succOff ∧
      n₂.rip = textBase + UInt64.ofNat succOff ∧
      LowEquiv succAbs.ct textBase returnRip rsp₀ n₁ n₂ ∧
      ZeroConcreteSingle succAbs rsp₀ n₁.core ∧
      ZeroConcreteSingle succAbs rsp₀ n₂.core ∧
      EverSecretLe abs succAbs ∧
      succAbs.ct.stackReserve = abs.ct.stackReserve ∧
      (∀ soff : Word, inStackReserve abs.ct.stackReserve soff = true →
        s₁.core.memory.bytes (rsp₀ + soff) = s₂.core.memory.bytes (rsp₀ + soff) →
        n₁.core.memory.bytes (rsp₀ + soff) ≠ n₂.core.memory.bytes (rsp₀ + soff) →
        soff ∈ succAbs.secretStack) := by
  unfold checkZeroLinear at hchk
  dsimp only at hchk
  cases hlin : checkLinearOp off (textBase + UInt64.ofNat off) abs.ct o args with
  | error e => rw [hlin] at hchk; cases hchk
  | ok ctPost =>
      rw [hlin] at hchk
      dsimp only at hchk
      have hnb : off + decodedLen < textSize := by
        by_cases hlt : off + decodedLen < textSize
        · exact hlt
        · have hcond : (!(decide (off + decodedLen < textSize))) = true := by simp [hlt]
          rw [hcond] at hchk; cases hchk
      have hnb' : (!(decide (off + decodedLen < textSize))) = false := by simp [hnb]
      simp only [hnb', Bool.false_eq_true, ↓reduceIte] at hchk
      have hpushOk : linearOutSec abs.ct o args = .secret →
          (desc o).vecSem.isNone = true → (desc o).stack = .push →
          (abs.ct.spOff.getGpr .rsp).isNone = false := by
        intro hs hv hsk
        cases hsp : (abs.ct.spOff.getGpr .rsp).isNone with
        | false => rfl
        | true => simp [hs, hv, hsk, hsp] at hchk
      have hmemOk : linearOutSec abs.ct o args = .secret →
          hasUntrackableStackMemWrite abs.ct (desc o).vecSem.isSome (desc o).slots args = false := by
        intro hs
        cases hm : hasUntrackableStackMemWrite abs.ct (desc o).vecSem.isSome (desc o).slots args with
        | false => rfl
        | true =>
            by_cases hp : ((linearOutSec abs.ct o args == .secret) && (desc o).vecSem.isNone &&
                ((desc o).stack == .push) && (abs.ct.spOff.getGpr .rsp).isNone) = true
            · rw [hp] at hchk; cases hchk
            · have hpF := Bool.eq_false_iff.mpr hp
              rw [hpF] at hchk
              simp [hs, hm] at hchk
      have hsuccs : succs = [(off + decodedLen, stepLinearOverlay abs ctPost o args)] := by
        split at hchk
        · cases hchk
        · split at hchk
          · cases hchk
          · cases hchk; rfl
      subst hsuccs
      have hctInstr := checkInstr_of_linear hnonCtrl hlin hnb
      obtain ⟨hobsEq, hstep⟩ := checkInstr_sound heq hrip hctInstr
      have htr1 : (executeTrace ⟨.op o args, decodedLen⟩ s₁).2 = some n₁ := by
        unfold executeTrace; simp [hex₁]
      have htr2 : (executeTrace ⟨.op o args, decodedLen⟩ s₂).2 = some n₂ := by
        unfold executeTrace; simp [hex₂]
      rw [htr1, htr2] at hstep
      have hexEq : ∀ (st : ByteEval.State),
          ByteEval.execute ⟨.op o args, decodedLen⟩ st =
          (do let (core, flags) ← (o.exec args st.core st.flags).mapError ByteEval.Fault.ofExec
              return { core, rip := st.rip + UInt64.ofNat decodedLen, flags }) := by
        intro st; unfold ByteEval.execute; dsimp only
        split
        · rename_i d hmn; exact absurd rfl (hnonCtrl.1 d hmn)
        · rename_i d hmn; exact absurd rfl (hnonCtrl.2.1 d hmn)
        · rename_i c d hmn; exact absurd rfl (hnonCtrl.2.2.1 c d hmn)
        · rename_i hmn; exact absurd rfl (hnonCtrl.2.2.2 hmn)
        · rfl
      rw [hexEq s₁] at hex₁
      rw [hexEq s₂] at hex₂
      simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hex₁ hex₂
      cases hx₁ : o.exec args s₁.core s₁.flags with
      | error _ => simp [hx₁] at hex₁
      | ok res₁ =>
          cases hx₂ : o.exec args s₂.core s₂.flags with
          | error _ => simp [hx₂] at hex₂
          | ok res₂ =>
              simp only [hx₁, Except.ok.injEq] at hex₁
              simp only [hx₂, Except.ok.injEq] at hex₂
              subst hex₁; subst hex₂
              unfold Op.exec at hx₁ hx₂
              simp only [bind, Except.bind, pure, Except.pure] at hx₁ hx₂
              cases hr₁ : o.run args s₁.core (s₁.flags.restrict (desc o).flagsIn) with
              | error _ => simp [hr₁] at hx₁
              | ok rp₁ =>
                  cases hr₂ : o.run args s₂.core (s₂.flags.restrict (desc o).flagsIn) with
                  | error _ => simp [hr₂] at hx₂
                  | ok rp₂ =>
                      rcases res₁ with ⟨rc₁, rf₁⟩
                      rcases res₂ with ⟨rc₂, rf₂⟩
                      rcases rp₁ with ⟨runC₁, runO₁⟩
                      rcases rp₂ with ⟨runC₂, runO₂⟩
                      simp only [hr₁, Except.ok.injEq, Prod.mk.injEq] at hx₁
                      simp only [hr₂, Except.ok.injEq, Prod.mk.injEq] at hx₂
                      obtain ⟨rfl, rfl⟩ := hx₁
                      obtain ⟨rfl, rfl⟩ := hx₂
                      have hnextEq : s₁.rip + UInt64.ofNat decodedLen =
                          textBase + UInt64.ofNat (off + decodedLen) := by
                        rw [hrip, word_add_assoc, ← word_ofNat_add]
                      have hnextEq2 : s₂.rip + UInt64.ofNat decodedLen =
                          textBase + UInt64.ofNat (off + decodedLen) := by
                        rw [← heq.rip]; exact hnextEq
                      have hlowPost : LowEquiv ctPost textBase returnRip rsp₀
                          { core := runC₁, rip := s₁.rip + UInt64.ofNat decodedLen,
                            flags := s₁.flags.merge (desc o).flagsOut runO₁.flags }
                          { core := runC₂, rip := s₂.rip + UInt64.ofNat decodedLen,
                            flags := s₂.flags.merge (desc o).flagsOut runO₂.flags } := by
                        -- From `checkLinearOp_sound`, we get exact `LowEquiv ctPost` directly!
                        obtain ⟨_, _, _, _, hlex⟩ := checkLinearOp_sound heq hlin
                        have h1 : o.exec args s₁.core s₁.flags = .ok (runC₁, s₁.flags.merge (desc o).flagsOut runO₁.flags) := by
                          unfold Op.exec; simp [hr₁, bind, Except.bind, pure, Except.pure]
                        have h2 : o.exec args s₂.core s₂.flags = .ok (runC₂, s₂.flags.merge (desc o).flagsOut runO₂.flags) := by
                          unfold Op.exec; simp [hr₂, bind, Except.bind, pure, Except.pure]
                        rw [h1, h2] at hlex
                        obtain ⟨hc', hfd', hfp'⟩ := hlex
                        exact ⟨by rw [heq.rip], hc', hfd', hfp'⟩
                      have hctEq : (stepLinearOverlay abs ctPost o args).ct = ctPost := by
                        unfold stepLinearOverlay applyZeroIdiom applyZeroStackIdiom applyZeroXmmIdiom applyZeroGprIdiom
                        have h1 : ∀ a b, (applyZeroGprIdiom a b o args).ct = b.ct := by
                          intro a b; unfold applyZeroGprIdiom
                          split
                          · split <;> rfl
                          · split
                            · split <;> (try split) <;> rfl
                            · rfl
                        have h2 : ∀ a b, (applyZeroXmmIdiom a b o args).ct = b.ct := by
                          intro a b; unfold applyZeroXmmIdiom
                          split
                          · split <;> rfl
                          · split
                            · split <;> (try split) <;> rfl
                            · rfl
                        have h3 : ∀ a b, (applyZeroStackIdiom a b o args).ct = b.ct := by
                          intro a b; unfold applyZeroStackIdiom
                          split <;> (try split) <;> (try split) <;> rfl
                        have hws : ∀ beforeCt outSec b slots args,
                            (writeScalarSlotsOverlay beforeCt outSec b slots args).ct = b.ct := by
                          intro beforeCt outSec b slots args
                          induction slots generalizing b args with
                          | nil => rfl
                          | cons s ss ih =>
                              cases args with
                              | nil => rfl
                              | cons a aa =>
                                  unfold writeScalarSlotsOverlay
                                  rw [ih]
                                  cases s.role <;> try rfl
                                  · cases a with
                                    | reg _ | xmm _ | imm _ => rfl
                                    | mem addr =>
                                        unfold writeScalarArgOverlay ZeroAbs.recordMemWrite
                                        dsimp only
                                        cases beforeCt.memAddrStackOff addr <;> rfl
                                  · cases a with
                                    | reg _ | xmm _ | imm _ => rfl
                                    | mem addr =>
                                        unfold writeScalarArgOverlay ZeroAbs.recordMemWrite
                                        dsimp only
                                        cases beforeCt.memAddrStackOff addr <;> rfl
                        have hwv : ∀ beforeCt outSec b slots args,
                            (writeVecSlotsOverlay beforeCt outSec b slots args).ct = b.ct := by
                          intro beforeCt outSec b slots args
                          induction slots generalizing b args with
                          | nil => rfl
                          | cons s ss ih =>
                              cases args with
                              | nil => rfl
                              | cons a aa =>
                                  unfold writeVecSlotsOverlay
                                  rw [ih]
                                  cases s.role <;> try rfl
                                  · cases a with
                                    | reg _ | xmm _ | imm _ => rfl
                                    | mem addr =>
                                        unfold writeVecArgOverlay ZeroAbs.recordMemWrite
                                        dsimp only
                                        cases beforeCt.memAddrStackOff addr <;> rfl
                                  · cases a with
                                    | reg _ | xmm _ | imm _ => rfl
                                    | mem addr =>
                                        unfold writeVecArgOverlay ZeroAbs.recordMemWrite
                                        dsimp only
                                        cases beforeCt.memAddrStackOff addr <;> rfl
                        have hwi : ∀ b imps, (writeImplicitsOverlay b imps).ct = b.ct := by
                          intro b imps
                          induction imps generalizing b with
                          | nil => rfl
                          | cons i ii ih =>
                              unfold writeImplicitsOverlay; rw [ih]; split <;> rfl
                        -- Directly close via h1, h2, h3, hws, hwv, hwi
                        change (applyZeroStackIdiom abs (applyZeroXmmIdiom abs (applyZeroGprIdiom abs _ o args) o args) o args).ct = ctPost
                        rw [h3, h2, h1]
                        cases (desc o).vecSem with
                        | some _ => rw [hwv]
                        | none =>
                            rw [hwi, hws]
                            cases (desc o).stack with
                            | none => rfl
                            | pop => rfl
                            | push => cases abs.ct.spOff.getGpr .rsp <;> rfl
                      refine ⟨hobsEq, off + decodedLen, stepLinearOverlay abs ctPost o args,
                        List.mem_singleton.mpr rfl, hnextEq, hnextEq2, ?_, ?_, ?_,
                        stepLinearOverlay_everSecret abs ctPost o args, ?_, ?_⟩
                      · rw [hctEq]; exact hlowPost
                      · exact stepLinearOverlay_sound (fun r k h => (heq.core.spOff r k h).1) hz₁ hr₁
                      · exact stepLinearOverlay_sound (fun r k h => (heq.core.spOff r k h).2) hz₂ hr₂
                      · rw [hctEq]; exact checkLinearOp_stackReserve hlin
                      · intro soff hres hpre hne
                        exact stepLinear_diff_recorded heq hlin hres hpushOk hmemOk hr₁ hr₂ hpre hne

private theorem checkZeroInstr_sound {policy : ZeroPolicy} {textSize off : Nat}
    {textBase returnRip rsp₀ : Word} {abs : ZeroAbs} {decoded : Decode.Decoded}
    {succs : ZeroStepSuccs} {s₁ s₂ n₁ n₂ : ByteEval.State}
    (hretOut : ∀ o < textSize, textBase + UInt64.ofNat o ≠ returnRip)
    (heq : LowEquiv abs.ct textBase returnRip rsp₀ s₁ s₂)
    (hz₁ : ZeroConcreteSingle abs rsp₀ s₁.core)
    (hz₂ : ZeroConcreteSingle abs rsp₀ s₂.core)
    (hrip : s₁.rip = textBase + UInt64.ofNat off)
    (hchk : checkZeroInstr policy textSize off (textBase + UInt64.ofNat off) abs decoded = .ok succs)
    (hex₁ : ByteEval.execute decoded s₁ = .ok n₁)
    (hex₂ : ByteEval.execute decoded s₂ = .ok n₂) :
    (executeTrace decoded s₁).1 = (executeTrace decoded s₂).1 ∧
    ((n₁.rip = returnRip ∧ n₂.rip = returnRip ∧
      ExitZeroizedAt policy rsp₀ abs n₁.core ∧
      ExitZeroizedAt policy rsp₀ abs n₂.core ∧
      (∀ r : GPR, r ≠ .rsp → n₁.core.readReg r = s₁.core.readReg r ∧ n₂.core.readReg r = s₂.core.readReg r) ∧
      n₁.core.readReg .rsp = n₂.core.readReg .rsp ∧
      (∀ x : XMM, n₁.core.readXmm x = s₁.core.readXmm x ∧ n₂.core.readXmm x = s₂.core.readXmm x) ∧
      n₁.core.memory = s₁.core.memory ∧ n₂.core.memory = s₂.core.memory) ∨
     ∃ succOff succAbs, (succOff, succAbs) ∈ succs ∧
       n₁.rip = textBase + UInt64.ofNat succOff ∧
       n₂.rip = textBase + UInt64.ofNat succOff ∧
       LowEquiv succAbs.ct textBase returnRip rsp₀ n₁ n₂ ∧
       ZeroConcreteSingle succAbs rsp₀ n₁.core ∧
       ZeroConcreteSingle succAbs rsp₀ n₂.core ∧
       EverSecretLe abs succAbs ∧
       succAbs.ct.stackReserve = abs.ct.stackReserve ∧
       (∀ soff : Word,
         inStackReserve abs.ct.stackReserve soff = true →
         s₁.core.memory.bytes (rsp₀ + soff) = s₂.core.memory.bytes (rsp₀ + soff) →
         n₁.core.memory.bytes (rsp₀ + soff) ≠ n₂.core.memory.bytes (rsp₀ + soff) →
         soff ∈ succAbs.secretStack)) := by
  cases decoded with
  | mk op decodedLen =>
      cases op with
      | op o args =>
          unfold checkZeroInstr at hchk
          dsimp only at hchk
          split at hchk
          · -- 1. `call rel32`
            rename_i displacement hmn
            cases hct : checkInstr textSize off (textBase + UInt64.ofNat off) abs.ct ⟨.op o [.imm displacement], decodedLen⟩ with
            | error _ => simp [hct] at hchk
            | ok ctSuccs =>
                simp only [hct] at hchk
                cases ctSuccs with
                | nil => cases hchk
                | cons p rest =>
                    cases rest with
                    | cons _ _ => cases hchk
                    | nil =>
                        rcases p with ⟨targetOff, ctPost⟩
                        simp only [Except.ok.injEq] at hchk
                        subst hchk
                        obtain ⟨hobsEq, hstep⟩ := checkInstr_sound heq hrip hct
                        have htr1 : (executeTrace ⟨.op o [.imm displacement], decodedLen⟩ s₁).2 = some n₁ := by
                          unfold executeTrace; simp [hex₁]
                        have htr2 : (executeTrace ⟨.op o [.imm displacement], decodedLen⟩ s₂).2 = some n₂ := by
                          unfold executeTrace; simp [hex₂]
                        rw [htr1, htr2] at hstep
                        -- `call` cannot produce top-level return via checkInstr_sound; verify directly from ByteEval.execute
                        unfold ByteEval.execute at hex₁ hex₂
                        simp only [hmn, bind, Except.bind, pure, Except.pure, Except.mapError] at hex₁ hex₂
                        cases hw1 : s₁.core.memory.write64? (s₁.core.readReg .rsp - 8) (s₁.rip + UInt64.ofNat decodedLen) with
                        | error _ => simp [hw1] at hex₁
                        | ok m1' =>
                            cases hw2 : s₂.core.memory.write64? (s₂.core.readReg .rsp - 8) (s₂.rip + UInt64.ofNat decodedLen) with
                            | error _ => simp [hw2] at hex₂
                            | ok m2' =>
                                simp only [hw1, Except.ok.injEq] at hex₁
                                simp only [hw2, Except.ok.injEq] at hex₂
                                subst hex₁; subst hex₂
                                have hctUnf := hct
                                unfold checkInstr at hctUnf
                                dsimp only at hctUnf
                                simp only [hmn] at hctUnf
                                have hrspPub : abs.ct.gpr.getGpr .rsp = .pub := by
                                  cases hs : abs.ct.gpr.getGpr .rsp with
                                  | pub => rfl
                                  | secret => simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                                have hrspEq : s₁.core.readReg .rsp = s₂.core.readReg .rsp :=
                                  heq.core.gpr .rsp hrspPub
                                rcases hstep with ⟨hr1, _⟩ | ⟨sOff, sCt, hmem, hr1, hr2, hlow⟩
                                · have htb : relTargetOff off decodedLen displacement < textSize := by
                                    by_cases hlt : relTargetOff off decodedLen displacement < textSize
                                    · exact hlt
                                    · simp [hrspPub, hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                                  have hnextEq : s₁.rip + UInt64.ofNat decodedLen =
                                      textBase + UInt64.ofNat (off + decodedLen) := by
                                    rw [hrip, word_add_assoc, ← word_ofNat_add]
                                  have htgt : (s₁.rip + UInt64.ofNat decodedLen) + displacement =
                                      textBase + UInt64.ofNat (relTargetOff off decodedLen displacement) := by
                                    rw [hnextEq, word_add_assoc]; congr 1; exact (word_ofNat_toNat _).symm
                                  exact absurd (htgt.symm.trans hr1) (hretOut _ htb)
                                · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                                  obtain ⟨rfl, rfl⟩ := hmem
                                  have hzPost : ∀ (c : Core) (m' : Memory)
                                      (hsp : ∀ r k, abs.ct.spOff.getGpr r = some k → c.readReg r = rsp₀ + k)
                                      (hz : ZeroConcreteSingle abs rsp₀ c)
                                      (hw : c.memory.write64? (c.readReg .rsp - 8) (s₁.rip + UInt64.ofNat decodedLen) = .ok m'),
                                      ZeroConcreteSingle (callPostOverlay abs sCt) rsp₀
                                        { c.setReg .rsp (c.readReg .rsp - 8) with memory := m' } := by
                                    intro c m' hsp hz hw
                                    unfold callPostOverlay
                                    have hcore : ({ c.setReg .rsp (c.readReg .rsp - 8) with memory := m' } : Core) =
                                        ({ c with memory := m' } : Core).setReg .rsp (c.readReg .rsp - 8) := rfl
                                    rw [hcore]
                                    cases hspR : abs.ct.spOff.getGpr .rsp with
                                    | none =>
                                        have hz' := zeroConcreteSingle_setGprFalse (r := .rsp) (v := c.readReg .rsp - 8)
                                          (zeroConcreteSingle_recordGeneralWrite (m' := m') hz)
                                        exact ⟨hz'.gprZero, hz'.xmmZero, hz'.zeroStack⟩
                                    | some curSp =>
                                        rw [hsp .rsp curSp hspR, word_add_sub_assoc] at hw
                                        have hz' := zeroConcreteSingle_setGprFalse (r := .rsp) (v := c.readReg .rsp - 8)
                                          (zeroConcreteSingle_recordStackWrite (valSec := .pub) hz hw)
                                        exact ⟨hz'.gprZero, hz'.xmmZero, hz'.zeroStack⟩
                                  have hcallRes : sCt.stackReserve = abs.ct.stackReserve := by
                                    have htb : relTargetOff off decodedLen displacement < textSize := by
                                      by_cases hlt : relTargetOff off decodedLen displacement < textSize
                                      · exact hlt
                                      · simp [hrspPub, hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                                    simp only [hrspPub, bne_self_eq_false, htb, decide_true, Bool.not_true,
                                      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                                      List.cons.injEq, Prod.mk.injEq, and_true] at hctUnf
                                    obtain ⟨_, hsctEq⟩ := hctUnf
                                    rw [← hsctEq]
                                    cases abs.ct.spOff.getGpr .rsp <;> rfl
                                  refine ⟨hobsEq, Or.inr ⟨sOff, callPostOverlay abs sCt,
                                    List.mem_singleton.mpr rfl, hr1, hr2, hlow,
                                    hzPost s₁.core m1' (fun r k h => (heq.core.spOff r k h).1) hz₁ hw1,
                                    hzPost s₂.core m2' (fun r k h => (heq.core.spOff r k h).2) hz₂ (by rw [heq.rip]; exact hw2),
                                    callPostOverlay_everSecret abs sCt, hcallRes, ?_⟩⟩
                                  intro soff _ hpre hne
                                  rw [← hrspEq, ← heq.rip] at hw2
                                  exact absurd (write?_same_val_preserves_eq hw1 hw2 hpre) hne
          · -- 2. `jmp rel32`
            rename_i displacement hmn
            cases hct : checkInstr textSize off (textBase + UInt64.ofNat off) abs.ct ⟨.op o [.imm displacement], decodedLen⟩ with
            | error _ => simp [hct] at hchk
            | ok ctSuccs =>
                simp only [hct] at hchk
                cases ctSuccs with
                | nil => cases hchk
                | cons p rest =>
                    cases rest with
                    | cons _ _ => cases hchk
                    | nil =>
                        rcases p with ⟨targetOff, ctPost⟩
                        simp only [Except.ok.injEq] at hchk
                        subst hchk
                        obtain ⟨hobsEq, _⟩ := checkInstr_sound heq hrip hct
                        have hctUnf := hct
                        unfold checkInstr at hctUnf
                        dsimp only at hctUnf
                        simp only [hmn] at hctUnf
                        have htb : relTargetOff off decodedLen displacement < textSize := by
                          by_cases hlt : relTargetOff off decodedLen displacement < textSize
                          · exact hlt
                          · simp [hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                        simp only [htb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          pure, Except.pure, Except.ok.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at hctUnf
                        obtain ⟨rfl, rfl⟩ := hctUnf
                        unfold ByteEval.execute at hex₁ hex₂
                        simp only [hmn, pure, Except.pure, Except.ok.injEq] at hex₁ hex₂
                        subst hex₁; subst hex₂
                        have hnextEq : s₁.rip + UInt64.ofNat decodedLen =
                            textBase + UInt64.ofNat (off + decodedLen) := by
                          rw [hrip, word_add_assoc, ← word_ofNat_add]
                        have htgt1 : (s₁.rip + UInt64.ofNat decodedLen) + displacement =
                            textBase + UInt64.ofNat (relTargetOff off decodedLen displacement) := by
                          rw [hnextEq, word_add_assoc]; congr 1; exact (word_ofNat_toNat _).symm
                        have htgt2 : (s₂.rip + UInt64.ofNat decodedLen) + displacement =
                            textBase + UInt64.ofNat (relTargetOff off decodedLen displacement) := by
                          rw [← heq.rip]; exact htgt1
                        refine ⟨hobsEq, Or.inr ⟨relTargetOff off decodedLen displacement, abs,
                          List.mem_singleton.mpr rfl, htgt1, htgt2,
                          ⟨by rw [heq.rip], heq.core, heq.flagDef, heq.flagPub⟩,
                          hz₁, hz₂, EverSecretLe.refl abs, rfl, ?_⟩⟩
                        intro _ _ hpre hne; exact absurd hpre hne
          · -- 3. `jcc cond rel32`
            rename_i cond displacement hmn
            cases hct : checkInstr textSize off (textBase + UInt64.ofNat off) abs.ct ⟨.op o [.imm displacement], decodedLen⟩ with
            | error _ => simp [hct] at hchk
            | ok ctSuccs =>
                simp only [hct] at hchk
                cases ctSuccs with
                | nil => cases hchk
                | cons p1 rest1 =>
                    cases rest1 with
                    | nil => cases hchk
                    | cons p2 rest2 =>
                        cases rest2 with
                        | cons _ _ => cases hchk
                        | nil =>
                            rcases p1 with ⟨takenOff, ctTaken⟩
                            rcases p2 with ⟨fallOff, ctFall⟩
                            simp only [Except.ok.injEq] at hchk
                            subst hchk
                            obtain ⟨hobsEq, _⟩ := checkInstr_sound heq hrip hct
                            have hctUnf := hct
                            unfold checkInstr at hctUnf
                            dsimp only at hctUnf
                            simp only [hmn] at hctUnf
                            have hcPub : readFlagsSec abs.ct cond.reads = .pub := by
                              cases hc : readFlagsSec abs.ct cond.reads with
                              | pub => rfl
                              | secret => simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                            have htb : relTargetOff off decodedLen displacement < textSize := by
                              by_cases hlt : relTargetOff off decodedLen displacement < textSize
                              · exact hlt
                              · simp [hcPub, hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                            have hnb : off + decodedLen < textSize := by
                              by_cases hlt : off + decodedLen < textSize
                              · exact hlt
                              · simp [hcPub, htb, hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                            simp only [hcPub, bne_self_eq_false, htb, hnb, decide_true, Bool.not_true,
                              Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                              List.cons.injEq, Prod.mk.injEq, and_true] at hctUnf
                            obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hctUnf
                            have hflagsIn : (desc o).flagsIn = cond.reads := by
                              simp [desc, hmn, Table.jccDesc]
                            have hrestEq : s₁.flags.restrict (desc o).flagsIn = s₂.flags.restrict (desc o).flagsIn := by
                              rw [hflagsIn]
                              exact flags_restrict_eq_of_pub heq.flagPub hcPub
                            unfold ByteEval.execute at hex₁ hex₂
                            simp only [hmn, hrestEq, bind, Except.bind, pure, Except.pure, Except.mapError] at hex₁ hex₂
                            cases hsem : (desc o).sem ⟨[displacement], s₂.flags.restrict (desc o).flagsIn⟩ with
                            | error _ => simp [hsem] at hex₁
                            | ok out =>
                                simp only [hsem, Except.ok.injEq] at hex₁ hex₂
                                subst hex₁; subst hex₂
                                have hnextEq : s₁.rip + UInt64.ofNat decodedLen =
                                    textBase + UInt64.ofNat (off + decodedLen) := by
                                  rw [hrip, word_add_assoc, ← word_ofNat_add]
                                have hnextEq2 : s₂.rip + UInt64.ofNat decodedLen =
                                    textBase + UInt64.ofNat (off + decodedLen) := by
                                  rw [← heq.rip]; exact hnextEq
                                by_cases htk : (out.taken == some true) = true
                                · simp only [htk, ↓reduceIte]
                                  have htgt1 : (s₁.rip + UInt64.ofNat decodedLen) + displacement =
                                      textBase + UInt64.ofNat (relTargetOff off decodedLen displacement) := by
                                    rw [hnextEq, word_add_assoc]; congr 1; exact (word_ofNat_toNat _).symm
                                  have htgt2 : (s₂.rip + UInt64.ofNat decodedLen) + displacement =
                                      textBase + UInt64.ofNat (relTargetOff off decodedLen displacement) := by
                                    rw [← heq.rip]; exact htgt1
                                  refine ⟨hobsEq, Or.inr ⟨relTargetOff off decodedLen displacement, abs,
                                    List.mem_cons_self, htgt1, htgt2,
                                    ⟨by rw [heq.rip], heq.core, heq.flagDef, heq.flagPub⟩,
                                    hz₁, hz₂, EverSecretLe.refl abs, rfl, ?_⟩⟩
                                  intro _ _ hpre hne; exact absurd hpre hne
                                · simp only [htk, Bool.false_eq_true, ↓reduceIte]
                                  refine ⟨hobsEq, Or.inr ⟨off + decodedLen, abs,
                                    List.mem_cons_of_mem _ List.mem_cons_self, hnextEq, hnextEq2,
                                    ⟨by rw [heq.rip], heq.core, heq.flagDef, heq.flagPub⟩,
                                    hz₁, hz₂, EverSecretLe.refl abs, rfl, ?_⟩⟩
                                  intro _ _ hpre hne; exact absurd hpre hne
          · -- 4. `ret`
            rename_i hmn
            cases hct : checkInstr textSize off (textBase + UInt64.ofNat off) abs.ct ⟨.op o [], decodedLen⟩ with
            | error _ => simp [hct] at hchk
            | ok ctSuccs =>
                simp only [hct] at hchk
                obtain ⟨hobsEq, _⟩ := checkInstr_sound heq hrip hct
                have hctUnf := hct
                unfold checkInstr at hctUnf
                dsimp only at hctUnf
                simp only [hmn] at hctUnf
                have hrspPub : abs.ct.gpr.getGpr .rsp = .pub := by
                  cases hs : abs.ct.gpr.getGpr .rsp with
                  | pub => rfl
                  | secret => simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                have hrspEq : s₁.core.readReg .rsp = s₂.core.readReg .rsp := heq.core.gpr .rsp hrspPub
                simp only [hrspPub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hctUnf
                cases hsp : abs.ct.spOff.getGpr .rsp with
                | none => simp [hsp, throw, throwThe, MonadExceptOf.throw] at hctUnf
                | some curSp =>
                    simp only [hsp] at hctUnf
                    cases hfind : abs.ct.retSlots.find? (fun entry => entry.1 == curSp) with
                    | none => simp [hfind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                    | some entry =>
                        have hmem := List.mem_of_find?_eq_some hfind
                        have hpred : entry.1 = curSp := by
                          have hs := List.find?_some hfind
                          exact beq_iff_eq.mp hs
                        rcases entry with ⟨slotOff, target?⟩
                        dsimp only at hpred
                        subst hpred
                        obtain ⟨hsp1, hsp2⟩ := heq.core.spOff .rsp slotOff hsp
                        obtain ⟨hretVal1, hretVal2⟩ := heq.core.retSlots (slotOff, target?) hmem
                        unfold ByteEval.execute at hex₁ hex₂
                        simp only [hmn, bind, Except.bind, pure, Except.pure, Except.mapError] at hex₁ hex₂
                        cases hrd1 : s₁.core.memory.read64? (s₁.core.readReg .rsp) with
                        | error _ => simp [hrd1] at hex₁
                        | ok rv1 =>
                            cases hrd2 : s₂.core.memory.read64? (s₂.core.readReg .rsp) with
                            | error _ => simp [hrd2] at hex₂
                            | ok rv2 =>
                                simp only [hrd1, Except.ok.injEq] at hex₁
                                simp only [hrd2, Except.ok.injEq] at hex₂
                                subst hex₁; subst hex₂
                                have hrv1 : rv1 = targetRip textBase returnRip target? := by
                                  unfold Memory.read64? Memory.read? at hrd1
                                  split at hrd1
                                  · simp only [Except.ok.injEq] at hrd1
                                    rw [← hrd1, hsp1]; exact hretVal1
                                  · cases hrd1
                                have hrv2 : rv2 = targetRip textBase returnRip target? := by
                                  unfold Memory.read64? Memory.read? at hrd2
                                  split at hrd2
                                  · simp only [Except.ok.injEq] at hrd2
                                    rw [← hrd2, hsp2]; exact hretVal2
                                  · cases hrd2
                                cases target? with
                                | none =>
                                    simp only [hfind, pure, Except.pure, Except.ok.injEq] at hctUnf
                                    subst hctUnf
                                    cases hob : checkExitObligation policy abs with
                                    | some _ => simp [hob] at hchk
                                    | none =>
                                        simp only [hob, Except.ok.injEq] at hchk
                                        subst hchk
                                        refine ⟨hobsEq, Or.inl ⟨hrv1, hrv2,
                                          exitZeroizedAt_setRsp (checkExitObligation_none_sound hz₁ hob),
                                          exitZeroizedAt_setRsp (checkExitObligation_none_sound hz₂ hob),
                                          fun r hr => by simp [Core.setReg, Core.readReg, Registers.set, hr],
                                          by simp only [Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]; rw [← Core.readReg, ← Core.readReg, hrspEq],
                                          fun x => ⟨rfl, rfl⟩, rfl, rfl⟩⟩
                                | some retOff =>
                                    simp only [hfind] at hctUnf
                                    have hrb : retOff < textSize := by
                                      by_cases hlt : retOff < textSize
                                      · exact hlt
                                      · simp [hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hctUnf
                                    simp only [hrb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                      pure, Except.pure, Except.ok.injEq] at hctUnf
                                    subst hctUnf
                                    simp only [Except.ok.injEq] at hchk
                                    subst hchk
                                    have hcorePost : CoreLowEquiv
                                        { abs.ct with
                                          gpr := abs.ct.gpr.setGpr .rsp .pub
                                          spOff := abs.ct.spOff.setGpr .rsp (some (slotOff + 8))
                                          bufOff := abs.ct.bufOff.setGpr .rsp none }
                                        textBase returnRip rsp₀
                                        (s₁.core.setReg .rsp (s₁.core.readReg .rsp + 8))
                                        (s₂.core.setReg .rsp (s₂.core.readReg .rsp + 8)) :=
                                      { gpr := fun r hr => by
                                          by_cases hdr : r = .rsp
                                          · subst hdr
                                            simp only [Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
                                            rw [← Core.readReg, ← Core.readReg, hrspEq]
                                          · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hr
                                            simp [Core.setReg, Core.readReg, Registers.set, hdr]
                                            exact heq.core.gpr r hr
                                        spOff := fun r soff hsoff => by
                                          by_cases hdr : r = .rsp
                                          · subst hdr
                                            rw [RegMap.getGpr_setGpr_same, Option.some.injEq] at hsoff
                                            subst hsoff
                                            simp only [Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
                                            exact ⟨by rw [← Core.readReg, hsp1, word_add_assoc],
                                                   by rw [← Core.readReg, hsp2, word_add_assoc]⟩
                                          · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hsoff
                                            simp [Core.setReg, Core.readReg, Registers.set, hdr]
                                            exact heq.core.spOff r soff hsoff
                                        bufOff := fun r boff bsz hboff => by
                                          by_cases hdr : r = .rsp
                                          · subst hdr
                                            rw [RegMap.getGpr_setGpr_same] at hboff
                                            cases hboff
                                          · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hboff
                                            simp [Core.setReg, Core.readReg, Registers.set, hdr]
                                            exact heq.core.bufOff r boff bsz hboff
                                        xmm := heq.core.xmm
                                        readable := heq.core.readable
                                        writable := heq.core.writable
                                        roMem := heq.core.roMem
                                        rwMem := heq.core.rwMem
                                        pubStack := heq.core.pubStack
                                        pubRegions := heq.core.pubRegions
                                        retSlots := heq.core.retSlots }
                                    have hz1' := zeroConcreteSingle_setGprFalse (r := .rsp) (v := s₁.core.readReg .rsp + 8) hz₁
                                    have hz2' := zeroConcreteSingle_setGprFalse (r := .rsp) (v := s₂.core.readReg .rsp + 8) hz₂
                                    refine ⟨hobsEq, Or.inr ⟨retOff,
                                      { abs with
                                        ct := { abs.ct with
                                          gpr := abs.ct.gpr.setGpr .rsp .pub
                                          spOff := abs.ct.spOff.setGpr .rsp (some (slotOff + 8))
                                          bufOff := abs.ct.bufOff.setGpr .rsp none }
                                        gprZero := abs.gprZero.setGpr .rsp false },
                                      List.mem_singleton.mpr rfl, hrv1, hrv2,
                                      ⟨by rw [hrv1, hrv2], hcorePost, heq.flagDef, heq.flagPub⟩,
                                      ⟨hz1'.gprZero, hz1'.xmmZero, hz1'.zeroStack⟩,
                                      ⟨hz2'.gprZero, hz2'.xmmZero, hz2'.zeroStack⟩,
                                      ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩, rfl, ?_⟩⟩
                                    intro _ _ hpre hne; exact absurd hpre hne
          · -- 5. Non-control linear instruction
            rename_i _ _ hnc1 hnc2 hnc3 hnc4
            obtain ⟨hobsEq, succOff, succAbs, hmem, hr1, hr2, hlow, hz1', hz2', hev, hsr, hdiff⟩ :=
              checkZeroInstr_linear_sound heq hz₁ hz₂ hrip
                ⟨fun d hm ha => hnc1 d hm ha, fun d hm ha => hnc2 d hm ha,
                 fun c d hm ha => hnc3 c d hm ha, fun hm ha => hnc4 hm ha⟩
                hchk hex₁ hex₂
            exact ⟨hobsEq, Or.inr ⟨succOff, succAbs, hmem, hr1, hr2, hlow, hz1', hz2', hev, hsr, hdiff⟩⟩

/-! ### Multi-Step Soundness (`checkZeroInvariants_reach2_sound` & `checkExitZeroize_sound`) -/

private theorem reachesReturn2_head {text : ByteArray} {textBase returnRip : Word}
    {fuel : Nat} {s₁ s₂ f₁ f₂ : ByteEval.State} {states}
    (hr : ReachesReturn2 text textBase returnRip fuel s₁ s₂ f₁ f₂ states) :
    ∃ tl, states = (s₁, s₂) :: tl := by
  cases hr with
  | done _ _ => exact ⟨[], rfl⟩
  | step _ _ _ _ _ => exact ⟨_, rfl⟩

private theorem checkZeroInvariants_reach2_sound
    {text : ByteArray} {textBase returnRip rsp₀ : Word}
    {entryOff : Nat} {policy : ZeroPolicy} {inv : ZeroInvMap}
    (hinv : checkZeroInvariants text textBase entryOff policy inv = true)
    (hretOut : ∀ off < text.size, textBase + UInt64.ofNat off ≠ returnRip) :
    ∀ (fuel : Nat) (off : Nat) (abs : ZeroAbs)
      (s₁ s₂ final₁ final₂ : ByteEval.State)
      (states : List (ByteEval.State × ByteEval.State)),
      inv.lookup off = some abs →
      abs.ct.stackReserve = policy.base.stackReserve →
      s₁.rip = textBase + UInt64.ofNat off →
      LowEquiv abs.ct textBase returnRip rsp₀ s₁ s₂ →
      ZeroConcreteSingle abs rsp₀ s₁.core →
      ZeroConcreteSingle abs rsp₀ s₂.core →
      ReachesReturn2 text textBase returnRip fuel s₁ s₂ final₁ final₂ states →
      runTrace text textBase returnRip fuel s₁ = runTrace text textBase returnRip fuel s₂ ∧
      ∃ exitAbs : ZeroAbs,
        EverSecretLe abs exitAbs ∧
        ExitZeroizedAt policy rsp₀ exitAbs final₁.core ∧
        ExitZeroizedAt policy rsp₀ exitAbs final₂.core ∧
        (∀ r : GPR, r ≠ .rsp → exitAbs.ct.gpr.getGpr r = .pub →
          final₁.core.readReg r = final₂.core.readReg r) ∧
        (∀ x : XMM, exitAbs.ct.xmm.getXmm x = .pub →
          final₁.core.readXmm x = final₂.core.readXmm x) ∧
        exitAbs.secretCovered = true ∧
        (∀ p ∈ states, ∀ r : GPR, p.1.core.readReg r ≠ p.2.core.readReg r →
          exitAbs.gprEverSecret.getGpr r = true) ∧
        (∀ p ∈ states, ∀ x : XMM, p.1.core.readXmm x ≠ p.2.core.readXmm x →
          exitAbs.xmmEverSecret.getXmm x = true) ∧
        (∀ s₁' s₂' n₁' n₂', StepInTrace s₁' s₂' n₁' n₂' states →
          ∀ soff : Word,
            inStackReserve policy.base.stackReserve soff = true →
            s₁'.core.memory.bytes (rsp₀ + soff) = s₂'.core.memory.bytes (rsp₀ + soff) →
            n₁'.core.memory.bytes (rsp₀ + soff) ≠ n₂'.core.memory.bytes (rsp₀ + soff) →
            soff ∈ exitAbs.secretStack) := by
  simp only [checkZeroInvariants, Bool.and_eq_true, decide_eq_true_eq] at hinv
  obtain ⟨⟨hsize, _⟩, hrest⟩ := hinv
  cases hluE : inv.lookup entryOff with
  | none => simp [hluE] at hrest
  | some entryAbs =>
      simp only [hluE, Bool.and_eq_true, List.all_eq_true] at hrest
      have hall := hrest.2
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hreach; cases hreach
      | succ fuel ih =>
          intro off abs s₁ s₂ final₁ final₂ states hlu hsrEq hrip heq hz₁ hz₂ hreach
          have hcell := hall (off, abs) (zeroInvMap_lookup_mem hlu)
          simp only [decide_eq_true_eq] at hcell
          obtain ⟨⟨hoffLt, hcov⟩, hcell⟩ := hcell
          cases hreach with
          | done hr₁ _ =>
              exact absurd (hrip.symm.trans hr₁) (hretOut off hoffLt)
          | step hne₁ hne₂ hstep₁ hstep₂ hrestR =>
              rename_i n₁ n₂ restStates
              have hsub₁ : (s₁.rip - textBase).toNat = off := by
                rw [hrip, word_add_sub_cancel_left, word_toNat_ofNat_lt (Nat.lt_trans hoffLt hsize)]
              have hsub₂ : (s₂.rip - textBase).toNat = off := by
                rw [← heq.rip]; exact hsub₁
              cases hdec : Decode.decodeAt text off with
              | none => simp [hdec] at hcell
              | some decoded =>
                  simp only [hdec] at hcell
                  cases hchk : checkZeroInstr policy text.size off (textBase + UInt64.ofNat off) abs decoded with
                  | error _ => simp [hchk] at hcell
                  | ok succs =>
                      simp only [hchk, List.all_eq_true] at hcell
                      simp only [ByteEval.step, hsub₁, hdec] at hstep₁
                      simp only [ByteEval.step, hsub₂, hdec] at hstep₂
                      obtain ⟨hobsEq, hstep⟩ := checkZeroInstr_sound hretOut heq hz₁ hz₂ hrip hchk hstep₁ hstep₂
                      have hne1B : (s₁.rip == returnRip) = false := beq_false_of_ne hne₁
                      have hne2B : (s₂.rip == returnRip) = false := beq_false_of_ne hne₂
                      have htr1 : stepTrace text textBase s₁ = ((executeTrace decoded s₁).1, some n₁) := by
                        unfold stepTrace executeTrace; dsimp only; rw [hsub₁, hdec]; simp [hstep₁]
                      have htr2 : stepTrace text textBase s₂ = ((executeTrace decoded s₂).1, some n₂) := by
                        unfold stepTrace executeTrace; dsimp only; rw [hsub₂, hdec]; simp [hstep₂]
                      have hcurGpr : ∀ r : GPR, s₁.core.readReg r ≠ s₂.core.readReg r →
                          abs.gprEverSecret.getGpr r = true := by
                        intro r hneR
                        cases hsec : abs.ct.gpr.getGpr r with
                        | pub => exact absurd (heq.core.gpr r hsec) hneR
                        | secret => exact secretCovered_gpr hcov hsec
                      have hcurXmm : ∀ x : XMM, s₁.core.readXmm x ≠ s₂.core.readXmm x →
                          abs.xmmEverSecret.getXmm x = true := by
                        intro x hneX
                        cases hsec : abs.ct.xmm.getXmm x with
                        | pub => exact absurd (heq.core.xmm x hsec) hneX
                        | secret => exact secretCovered_xmm hcov hsec
                      rcases hstep with
                        ⟨hnr₁, hnr₂, hexit₁, hexit₂, hregPres, hrspPres, hxmmPres, hmem1, hmem2⟩ |
                        ⟨succOff, succAbs, hmem, hnrip₁, hnrip₂, hlow', hz₁', hz₂', hevStep, hsrStep, hdiff⟩
                      · -- Top-level `ret`: `hrestR` must be `ReachesReturn2.done`!
                        cases hrestR with
                        | step hne1' _ _ _ _ => exact absurd hnr₁ hne1'
                        | done _ _ =>
                            constructor
                            · unfold runTrace
                              simp only [hne1B, hne2B, Bool.false_eq_true, ↓reduceIte, htr1, htr2, hobsEq]
                              congr 1
                              unfold runTrace
                              simp [hnr₁, hnr₂]
                            · refine ⟨abs, EverSecretLe.refl abs, hexit₁, hexit₂, ?_, ?_, hcov, ?_, ?_, ?_⟩
                              · intro r hr hpub
                                obtain ⟨h1, h2⟩ := hregPres r hr
                                rw [h1, h2]; exact heq.core.gpr r hpub
                              · intro x hpub
                                obtain ⟨h1, h2⟩ := hxmmPres x
                                rw [h1, h2]; exact heq.core.xmm x hpub
                              · intro p hp r hneR
                                rcases List.mem_cons.mp hp with rfl | hp2
                                · exact hcurGpr r hneR
                                · rcases List.mem_cons.mp hp2 with rfl | hp3
                                  · by_cases hr : r = .rsp
                                    · subst hr; exact absurd hrspPres hneR
                                    · obtain ⟨h1, h2⟩ := hregPres r hr
                                      rw [h1, h2] at hneR
                                      exact hcurGpr r hneR
                                  · cases hp3
                              · intro p hp x hneX
                                rcases List.mem_cons.mp hp with rfl | hp2
                                · exact hcurXmm x hneX
                                · rcases List.mem_cons.mp hp2 with rfl | hp3
                                  · obtain ⟨h1, h2⟩ := hxmmPres x
                                    rw [h1, h2] at hneX
                                    exact hcurXmm x hneX
                                  · cases hp3
                              · intro s₁' s₂' n₁' n₂' hst soff _ hpre hneM
                                cases hst with
                                | head =>
                                    rw [hmem1, hmem2] at hneM
                                    exact absurd hpre hneM
                                | tail htl => cases htl with | tail htl2 => cases htl2
                      · -- Non-returning step to `(succOff, succAbs)`
                        have hsucc := hcell (succOff, succAbs) hmem
                        cases hlu' : inv.lookup succOff with
                        | none => simp [hlu'] at hsucc
                        | some targetAbs =>
                            simp only [hlu'] at hsucc
                            have htargetSr : targetAbs.ct.stackReserve = policy.base.stackReserve := by
                              rw [← absState_le_stackReserve (zeroAbs_le_ct hsucc), hsrStep, hsrEq]
                            obtain ⟨htraceRest, exitAbs, hevRest, hexit₁, hexit₂, hfinGpr, hfinXmm,
                              hcovE, htrGpr, htrXmm, htrSpill⟩ :=
                              ih succOff targetAbs n₁ n₂ final₁ final₂ restStates hlu' htargetSr hnrip₁
                                (lowEquiv_mono (zeroAbs_le_ct hsucc) hlow')
                                (zeroConcreteSingle_mono hsucc hz₁')
                                (zeroConcreteSingle_mono hsucc hz₂') hrestR
                            have hevAll : EverSecretLe abs exitAbs :=
                              EverSecretLe.trans hevStep (EverSecretLe.trans (everSecretLe_of_le hsucc) hevRest)
                            have hevSucc : EverSecretLe succAbs exitAbs :=
                              EverSecretLe.trans (everSecretLe_of_le hsucc) hevRest
                            constructor
                            · unfold runTrace
                              simp only [hne1B, hne2B, Bool.false_eq_true, ↓reduceIte, htr1, htr2, hobsEq]
                              congr 1
                            · refine ⟨exitAbs, hevAll, hexit₁, hexit₂, hfinGpr, hfinXmm, hcovE, ?_, ?_, ?_⟩
                              · intro p hp r hneR
                                rcases List.mem_cons.mp hp with rfl | hpRest
                                · exact hevAll.gpr r (hcurGpr r hneR)
                                · exact htrGpr p hpRest r hneR
                              · intro p hp x hneX
                                rcases List.mem_cons.mp hp with rfl | hpRest
                                · exact hevAll.xmm x (hcurXmm x hneX)
                                · exact htrXmm p hpRest x hneX
                              · intro s₁' s₂' n₁' n₂' hst soff hresSoff hpre hneM
                                obtain ⟨tl, htlEq⟩ := reachesReturn2_head hrestR
                                rw [htlEq] at hst
                                cases hst with
                                | head =>
                                    rw [← hsrEq] at hresSoff
                                    exact hevSucc.stack soff (hdiff soff hresSoff hpre hneM)
                                | tail htl =>
                                    rw [← htlEq] at htl
                                    exact htrSpill s₁' s₂' n₁' n₂' htl soff hresSoff hpre hneM

/-- Soundness of `checkZeroInvariants`: any verified `ZeroInvMap` guarantees full
2-execution `ExitZeroRemanence` (constant-time trace equality, non-exempt GPR/XMM
agreement and zeroization on initial or dynamic secrecy, initial secret stack slot
zeroization, and dynamic stack-window spill zeroization). -/
theorem checkZeroInvariants_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : ZeroPolicy} {inv : ZeroInvMap}
    (hinv : checkZeroInvariants text textBase entryOff policy inv = true) :
    ∀ (returnRip rsp₀ : Word) (s₁ s₂ final₁ final₂ : ByteEval.State) (fuel : Nat)
      (states : List (ByteEval.State × ByteEval.State)),
      (∀ off < text.size, textBase + UInt64.ofNat off ≠ returnRip) →
      ZeroInitialLowEquiv policy textBase entryOff returnRip rsp₀ s₁ s₂ →
      ReachesReturn2 text textBase returnRip fuel s₁ s₂ final₁ final₂ states →
      ExitZeroRemanence policy text textBase returnRip rsp₀ fuel s₁ s₂ final₁ final₂ states := by
  intro returnRip rsp₀ s₁ s₂ final₁ final₂ fuel states hretOut hinit hreach
  have hinv' := hinv
  simp only [checkZeroInvariants, Bool.and_eq_true, decide_eq_true_eq] at hinv'
  obtain ⟨⟨_, _⟩, hrest⟩ := hinv'
  cases hlu : inv.lookup entryOff with
  | none => simp [hlu] at hrest
  | some entryAbs =>
      simp only [hlu, Bool.and_eq_true] at hrest
      have hleEntry := hrest.1
      have hlow0 : LowEquiv (ZeroAbs.ofPolicy policy).ct textBase returnRip rsp₀ s₁ s₂ :=
        lowEquiv_of_initial hinit
      have hz10 := zeroConcreteSingle_ofPolicy policy rsp₀ s₁.core
      have hz20 := zeroConcreteSingle_ofPolicy policy rsp₀ s₂.core
      have hentrySr : entryAbs.ct.stackReserve = policy.base.stackReserve := by
        rw [← absState_le_stackReserve (zeroAbs_le_ct hleEntry)]
        rfl
      obtain ⟨htrace, exitAbs, hevE, hexit₁, hexit₂, hfinGpr, hfinXmm, hcovE, htrGpr, htrXmm, htrSpill⟩ :=
        checkZeroInvariants_reach2_sound hinv hretOut fuel entryOff entryAbs s₁ s₂ final₁ final₂ states
          hlu hentrySr hinit.rip₁
          (lowEquiv_mono (zeroAbs_le_ct hleEntry) hlow0)
          (zeroConcreteSingle_mono hleEntry hz10)
          (zeroConcreteSingle_mono hleEntry hz20) hreach
      have hev0 : EverSecretLe (ZeroAbs.ofPolicy policy) exitAbs :=
        EverSecretLe.trans (everSecretLe_of_le hleEntry) hevE
      refine ⟨htrace, ?_, ?_, ?_, ?_⟩
      · intro r hrsp hall
        constructor
        · cases hsec : exitAbs.ct.gpr.getGpr r with
          | pub => exact hfinGpr r hrsp hsec
          | secret =>
              have hev := secretCovered_gpr hcovE hsec
              rw [hexit₁.gprZero r hrsp hev hall, hexit₂.gprZero r hrsp hev hall]
        · rintro (hinitS | ⟨p, hp, hdiff⟩)
          · have hevInit : (ZeroAbs.ofPolicy policy).gprEverSecret.getGpr r = true := by
              unfold ZeroAbs.ofPolicy
              rw [RegMap.getGpr_setGpr_ne _ _ hrsp, RegMap.getGpr_ofGpr]
              simp [hinitS]
            have hev := hev0.gpr r hevInit
            exact ⟨hexit₁.gprZero r hrsp hev hall, hexit₂.gprZero r hrsp hev hall⟩
          · have hev := htrGpr p hp r hdiff
            exact ⟨hexit₁.gprZero r hrsp hev hall, hexit₂.gprZero r hrsp hev hall⟩
      · intro x hall
        constructor
        · cases hsec : exitAbs.ct.xmm.getXmm x with
          | pub => exact hfinXmm x hsec
          | secret =>
              have hev := secretCovered_xmm hcovE hsec
              rw [hexit₁.xmmZero x hev hall, hexit₂.xmmZero x hev hall]
        · rintro (hinitS | ⟨p, hp, hdiff⟩)
          · have hevInit : (ZeroAbs.ofPolicy policy).xmmEverSecret.getXmm x = true := by
              unfold ZeroAbs.ofPolicy
              rw [RegMap.getXmm_ofXmm]
              simp [hinitS]
            have hev := hev0.xmm x hevInit
            exact ⟨hexit₁.xmmZero x hev hall, hexit₂.xmmZero x hev hall⟩
          · have hev := htrXmm p hp x hdiff
            exact ⟨hexit₁.xmmZero x hev hall, hexit₂.xmmZero x hev hall⟩
      · intro slot hslot hsec i hi
        have hmem0 : slot.1 + UInt64.ofNat i ∈ (ZeroAbs.ofPolicy policy).secretStack :=
          mem_initSecretStack_of_slot hslot hsec hi
        have hmemE := hev0.stack _ hmem0
        exact ⟨hexit₁.stackZero _ hmemE, hexit₂.stackZero _ hmemE⟩
      · rintro soff hwin ⟨s₁', s₂', n₁', n₂', hst, hpre, hneM⟩
        have hmemE := htrSpill s₁' s₂' n₁' n₂' hst soff (inStackReserve_of_stackWindow hwin) hpre hneM
        exact ⟨hexit₁.stackZero soff hmemE, hexit₂.stackZero soff hmemE⟩

/-- Soundness of `verifyExitZeroizeBytes`. -/
theorem verifyExitZeroizeBytes_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : ZeroPolicy} {maxSteps : Nat} {cert : ZeroCert}
    (h : verifyExitZeroizeBytes text textBase entryOff policy maxSteps = .ok cert) :
    ∀ (returnRip rsp₀ : Word) (s₁ s₂ final₁ final₂ : ByteEval.State) (fuel : Nat)
      (states : List (ByteEval.State × ByteEval.State)),
      (∀ off < text.size, textBase + UInt64.ofNat off ≠ returnRip) →
      ZeroInitialLowEquiv policy textBase entryOff returnRip rsp₀ s₁ s₂ →
      ReachesReturn2 text textBase returnRip fuel s₁ s₂ final₁ final₂ states →
      ExitZeroRemanence policy text textBase returnRip rsp₀ fuel s₁ s₂ final₁ final₂ states := by
  unfold verifyExitZeroizeBytes at h
  split at h
  · cases h
  · simp only [bind, Except.bind] at h
    cases hsolve : solveZeroLoop policy text textBase maxSteps [entryOff]
        [(entryOff, ZeroAbs.ofPolicy policy)] with
    | error _ => simp [hsolve] at h
    | ok inv =>
        simp only [hsolve] at h
        split at h
        · rename_i hcheck
          exact checkZeroInvariants_sound hcheck
        · cases h

/-- **Main Soundness Theorem (`checkExitZeroize_sound`)**: if `checkExitZeroize` accepts
compiled x86-64 machine code `(text, textBase, entryOff)` under `policy`, then for every
pair of `ZeroInitialLowEquiv` initial machine states `(s₁, s₂)` executing to `returnRip`
(outside `text`), execution satisfies full 2-execution `ExitZeroRemanence`:
- bit-identical constant-time observation traces `runTrace`,
- every non-exempt GPR (`r ≠ .rsp`) and XMM register agrees at exit and equals `0` in both
  runs whenever it was initially secret or ever differed along the trace,
- every initially-secret stack slot byte and every stack-window byte in
  `[rsp₀ - stackReserve, rsp₀)` written with differing values along any step of the
  trace equals `0` in both runs! -/
theorem checkExitZeroize_sound {text : ByteArray} {textBase : Word} {entryOff : Nat}
    {policy : ZeroPolicy}
    (h : checkExitZeroize text textBase entryOff policy = true) :
    ∀ (returnRip rsp₀ : Word) (s₁ s₂ final₁ final₂ : ByteEval.State) (fuel : Nat)
      (states : List (ByteEval.State × ByteEval.State)),
      (∀ off < text.size, textBase + UInt64.ofNat off ≠ returnRip) →
      ZeroInitialLowEquiv policy textBase entryOff returnRip rsp₀ s₁ s₂ →
      ReachesReturn2 text textBase returnRip fuel s₁ s₂ final₁ final₂ states →
      ExitZeroRemanence policy text textBase returnRip rsp₀ fuel s₁ s₂ final₁ final₂ states := by
  unfold checkExitZeroize at h
  cases hv : verifyExitZeroizeBytes text textBase entryOff policy with
  | error _ => simp [hv, Except.isOk, Except.toBool] at h
  | ok cert => exact verifyExitZeroizeBytes_sound hv

/-- **End-to-End Program Soundness (`checkExitZeroizeProgram_sound`)**: if a validated
`X86.Checked` program encodes to `output` and passes `checkExitZeroizeProgram`, then its
compiled x86-64 machine code satisfies full 2-execution `ExitZeroRemanence`! -/
theorem checkExitZeroizeProgram_sound {checked : Checked} {textBase : Word}
    {policy : ZeroPolicy} {output : Encode.Output}
    (henc : Encode.encode checked = .ok output)
    (hchk : checkExitZeroizeProgram checked textBase policy = true) :
    ∀ (returnRip rsp₀ : Word) (s₁ s₂ final₁ final₂ : ByteEval.State) (fuel : Nat)
      (states : List (ByteEval.State × ByteEval.State)),
      (∀ off < output.text.size, textBase + UInt64.ofNat off ≠ returnRip) →
      ZeroInitialLowEquiv policy textBase
        (output.blockOffsets[checked.program.entry.toNat]?.getD 0) returnRip rsp₀ s₁ s₂ →
      ReachesReturn2 output.text textBase returnRip fuel s₁ s₂ final₁ final₂ states →
      ExitZeroRemanence policy output.text textBase returnRip rsp₀ fuel s₁ s₂ final₁ final₂ states := by
  unfold checkExitZeroizeProgram verifyExitZeroizeProgram at hchk
  simp only [henc, Except.mapError, bind, Except.bind] at hchk
  cases hv : verifyExitZeroizeBytes output.text textBase
      (output.blockOffsets[checked.program.entry.toNat]?.getD 0) policy with
  | error _ => simp [hv, Except.isOk, Except.toBool] at hchk
  | ok cert => exact verifyExitZeroizeBytes_sound hv

end IxCC.X86.Ct
