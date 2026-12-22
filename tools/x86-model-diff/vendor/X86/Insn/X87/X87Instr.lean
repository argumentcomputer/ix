-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.X87.Arithmetic
public import X86.Insn.X87.Environment
public import X86.Insn.X87.LoadStore
public import X86.Insn.X87.Wait
public import X86.Arith.Scalar

/-! x87 instructions: what each does, then the bookkeeping they share. -/

@[expose] public section
namespace X86.Insn
open Sem
open Extended (indefinite)

/-- FCOMI clears OF, SF and AF, except under `fcomiKeepsFlags`. -/
def clearOtherFlags : Sem Unit := do
  let old := (← regs).flags
  unlessShownIf .fcomiKeepsFlags (old.of || old.sf || old.af)
    (setFlags fun f => { f with of := false, sf := false, af := false })

/-- A denormal is pushed even if its exception is unmasked, except under `denormalLoadStops`. SDM
2 FLD. -/
def pushLoaded (x : Bits 80) : Sem Unit := do
  unlessShownIf .denormalLoadStops ((← x87).stopped [.denormal]) (pushSt x)

def popTwice : Sem Unit := do
  popSt
  popSt

def X87Cond.toCond : X87Cond → Cond
  | .below => .below
  | .equal => .equal
  | .belowOrEqual => .belowOrEqual
  | .unordered => .parityEven
  | .notBelow => .aboveOrEqual
  | .notEqual => .notEqual
  | .notBelowOrEqual => .above
  | .notUnordered => .parityOdd

def X87Numeric.exec : X87Numeric → Sem Unit
  | .fld src => do pushLoaded (← src.loaded)  -- FLD FILD FBLD
  | .fldConst c => do pushSt (← beforePush indefinite c.value)
  | .fst dst => dst.writeTop .short  -- FST FIST
  | .fstp dst => do  -- FSTP FISTP FBSTP
    dst.writeTop id
    popSt
  | .fstpnce i => do
    let f ← x87
    when (f.holds st0) (writeSt i (f.st st0))
    popSt
  | .fisttp size a => do
    writeConverted a fun _ => Extended.toSigned size.bits .towardZero
    popSt
  | .fxch i => do
    let x ← copySt st0
    writeSt st0 (← copySt i)
    writeSt i x
  | .fcmov cond i => do
    match ← readSt st0, ← readSt i with
    | some x, some y => writeSt st0 (if cond.toCond.holds (← regs).flags then y else x)
    | _, _ => writeSt st0 indefinite
  | .arithSt0 op src => do op.run st0 (← src.value)  -- FADD FSUBR FIADD FIDIVR and so on
  | .arithSti op dst after => do  -- FADD FMUL FSUB FSUBR FDIV FDIVR, and FADDP and so on
    op.run dst (← valueSt st0)
    after.run
  | .fcom src after => compareTop .signaling src.value after.run setCodes  -- FCOM FICOM
  | .fucom src after => compareTop .quiet (valueSt src) after.run setCodes
  | .fcompp kind => compareTop kind (valueSt st1) popTwice setCodes  -- FCOMPP FUCOMPP
  | .fcomi kind src after => do  -- FCOMI FUCOMI
    clearOtherFlags
    compareTop kind (valueSt src) after.run fun zf pf cf =>
      setFlags fun f => { f with zf := zf, pf := pf, cf := cf }
  | .ftst => compareTop .signaling (pure (.number (.finite false 0) false)) (pure ()) setCodes
  | .fxam => execFxam
  | .fprem op => adjustTop X87Value.isInfinite op.remainder
  | .fscale => adjustTop X87Value.isZero fun x y => pure (Extended.scale x y)
  | .fabs => changeSign fun _ => false
  | .fchs => changeSign fun s => !s
  | .fsqrt => do
    let root := fun x _ => pure (Ieee.sqrt Extended.format x)
    computeInto st0 (← chosenPrecision) root (← valueSt st0)
  | .frndint => do computeInto st0 (← fullPrecision) (fun x _ => roundToWhole x) (← valueSt st0)
  | .fxtract => do
    let x ← beforePush .unsupported (valueSt st0)
    writeSt st0 (← computeOne Extended.exponent x)
    pushSt (← computeOne Extended.significand x)
  | .trigonometric op => op.run
  | .fpatan => approximatedTwo .atan Series.fpatan
  | .f2xm1 => execF2xm1
  | .fyl2x => approximatedTwo .log2 Series.fyl2x
  | .fyl2xp1 => execFyl2xp1
  | .ffree i after => do
    freeSt i
    after.run
  | .fincstp => moveTop 1#3
  | .fdecstp => moveTop (-1#3)
  | .fnop => pure ()

/-- The condition codes that are zero unless the instruction sets them. -/
def X87Numeric.clearCodes : X87Numeric → Sem Unit
  | .fcmov _ _ | .fnop => pure ()
  | .fcomi _ _ _ => do whenShownIf .fcomiClearsC1 (← x87).status.c1 (setC1 false)
  | .fprem _ | .trigonometric _ => setX87Status fun s => { s with c1 := false, c2 := false }
  | _ => setC1 false

/-- Chips keep the codes that SDM 1 8.1.3.2 leaves undefined. -/
def mayUndefine (codes : Sem Unit) : Sem Unit := whenShown .unsetCodesFree codes

def X87Numeric.undefineCodes : X87Numeric → Sem Unit
  | .fcom _ _ | .fucom _ _ | .fcompp _ | .fcomi _ _ _ | .ftst => pure ()
  | .fxam | .fprem _ => pure ()
  | .trigonometric _ => mayUndefine undefineC3C0
  | .ffree _ _ | .fnop => mayUndefine undefineAllCodes
  | _ => mayUndefine undefineC3C2C0

/-- The exceptions that stop the instruction if unmasked. Comparisons stop themselves. -/
def X87Numeric.stops : X87Numeric → List FloatException
  | .fcom _ _ | .fucom _ _ | .fcompp _ | .fcomi _ _ _ | .ftst => []
  | .fld _ => [.invalid]
  | .fst _ | .fstp _ | .fisttp _ _ => storeStops
  | _ => operandStops

def X87Numeric.memory : X87Numeric → Option Address
  | .fld (.mem _ a) | .fstp (.mem _ a) | .fisttp _ a => some a
  | .fst (.mem _ a) | .arithSt0 _ (.mem _ a) | .fcom (.mem _ a) _ => some a
  | .fld (.reg _) | .fstp (.reg _) | .fst (.reg _) | .arithSt0 _ (.reg _) | .fcom (.reg _) _
  | .fldConst _ | .fstpnce _ | .fxch _ | .fcmov _ _ | .arithSti _ _ _ | .fucom _ _
  | .fcompp _ | .fcomi _ _ _ | .fprem _ | .trigonometric _ | .ffree _ _
  | .ftst | .fxam | .fabs | .fchs | .fsqrt | .frndint | .fscale | .fxtract | .f2xm1 | .fyl2x
  | .fyl2xp1 | .fpatan | .fincstp | .fdecstp | .fnop => none

/-- Neither manual promises that an address tag is recorded. APM 2 5.10.3. -/
def recordData : Option Address → Sem Unit
  | some a => do
    let r ← regs
    let offset ← effectiveAddress a
    let tag ← if Segmentation.tagged r offset then anyBits 16 else pure (offset.slice 48 16)
    let selector := (r.segment a.seg).selector.toBits
    setX87 fun f => { f with lastData := offset.splice 48 tag, lastDs := selector }
  | none => do
    whenShown .dataPointerLost do
      let x ← anyBits 80
      setX87 fun f => { f with lastData := x.zext 64, lastDs := x.slice 64 16 }

/-- Note the instruction for exception handlers. SDM 1 8.1.8 and 8.1.9, APM 1 6.2.5. -/
def recordInstruction (opcode : Bits 11) (data : Option Address) : Sem Unit := do
  let start ← startRegs
  let pending := (← x87).pending
  setX87 fun f => { f with lastIp := start.rip, lastCs := start.cs.selector.toBits }
  when (pending || !(← quirk .opcodeOnException)) (setX87 fun f => { f with lastOpcode := opcode })
  when (pending || !(← cpu).has Feature.x87DataOnException) (recordData data)

def X87Instr.waits : X87Instr → Bool
  | .numeric _ _ | .fldcw _ | .fldenv _ _ | .frstor _ _ | .fwait => true
  | .fnstcw _ | .fnstsw _ | .fnstenv _ _ | .fnsave _ _ | .fninit | .fnclex | .feni | .fdisi
  | .fsetpm => false

/-- FWAIT keeps the condition codes: FSTSW is FWAIT then FNSTSW, and must see them.
FENI, FDISI and FSETPM are obsolete and do nothing. -/
def X87Instr.exec : X87Instr → Sem Unit
  | .numeric opcode i => withOwnExceptions do
    i.clearCodes
    stoppable i.stops i.exec
    i.undefineCodes
    recordInstruction opcode i.memory
  | .fldcw src => do
    let x ← readMem .b16 src
    setX87 fun f => { f with control := X87Control.ofBits x }
    mayUndefine undefineAllCodes
  | .fnstcw dst => do
    store (← locateMem dst 2 .write) (← x87).control.toBits
    mayUndefine undefineAllCodes
  | .fnstsw (some dst) => do
    store (← locateMem dst 2 .write) (← x87).statusWord
    mayUndefine undefineAllCodes
  | .fnstsw none => do
    writeGpr .b16 .rax (← x87).statusWord
    mayUndefine undefineAllCodes
  | .fldenv layout src => restoreX87 layout 0 src
  | .fnstenv layout dst => do
    saveX87 layout 0 dst
    setX87 fun f => { f with control.masked := Table.const true }
    mayUndefine undefineAllCodes
  | .frstor layout src => restoreX87 layout 8 src
  | .fnsave layout dst => do
    saveX87 layout 8 dst
    execFninit
  | .fninit => execFninit
  | .fnclex => do
    setX87Status fun s => { s with raised := Table.const false, stackFault := false }
    mayUndefine undefineAllCodes
  | .fwait | .feni | .fdisi | .fsetpm => pure ()

def X87Instr.run (i : X87Instr) : Sem Unit := do
  when i.waits x87Wait
  i.exec

end X86.Insn
