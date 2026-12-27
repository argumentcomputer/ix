import IxCCSdm.Isa
import IxCCSdm.Mem
import IxCCSdm.Generated.Types

/-!
# Intel SDM Architectural Machine Environment (`IxCCSdm.Env`)

Adapted from AeneasVerif/kraken `bugfinders/KrakenSDM/Env.lean` (MIT License,
commit `0ed346cb96b11324208bfecc55392edd8e5a25c7`) for classic Lean 4.37.1 and
extended with AES-NI / VAES / MXCSR reserved-bit hooks for `IxCC`.

Models 64-bit user-mode execution over flat byte-addressed memory (`Mem 64`).
Unmodelled privileged or debug mechanisms fail closed (`Outcome.fail`).
-/

set_option autoImplicit false

namespace IxCCSdm.Spec

open Std

/-- Architectural CPU state matching Intel SDM XML's unpublished global variables. -/
structure St where
  /-- RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8..R31 in encoding order. -/
  gpr : Fin 32 → BitVec 64
  /-- ZMM0..ZMM31 (`BitVec 512`), aliasing YMM0..15 and XMM0..15 in their low bits. -/
  zmm : Fin 32 → BitVec 512
  /-- Opmask registers `k0`–`k7` (EVEX). -/
  k : Fin 8 → BitVec 64
  rflags : BitVec 64
  rip : BitVec 64
  cr0 : BitVec 64
  cr3 : BitVec 64
  cr4 : BitVec 64
  efer : BitVec 64
  xcr0 : BitVec 64
  cpl : Int
  cs : Segment
  ds : Segment
  ss : Segment
  es : Segment
  fs : Segment
  gs : Segment
  /-- Data memory: missing byte raises `#PF` (vector 14). -/
  mem : Mem 64
  /-- Instruction bytes by linear address. -/
  code : Mem 64
  nextIp : BitVec 64
  branchTaken : Bool
  defaultErrorCode : BitVec 32
  cpuidLa57 : Bool
  cpuidLam : Bool
  cpuidLass : Bool
  dr7 : BitVec 64
  cpuidApxF : Bool
  flat4G : Bool
  lamMoffs : Bool := false
  cpuidSha : Bool := true
  cpuidAdx : Bool := true
  cpuidBmi2 : Bool := true
  cpuidBmi1 : Bool := true
  cpuidLzcnt : Bool := true
  cpuidAesni : Bool := true
  cpuidVaes : Bool := true
  cpuidAvx512Fp16 : Bool := false
  /-- `MSR_IA32_FEATURE_CONFIG` AES disable bit (`false` = AES enabled). -/
  aesDisabledInMsr : Bool := false
  /-- `MXCSR` SSE/AVX control & status register (default `0x1F80`). -/
  mxcsr : BitVec 32 := 0x1F80#32
  repeatString : Bool := false

abbrev M := StateT St Outcome

def update {α} (f : Fin 32 → α) (i : Fin 32) (v : α) : Fin 32 → α :=
  fun j => if j = i then v else f j

def Bits.as (n : Nat) (x : Bits) : Outcome (BitVec n) :=
  if h : x.w = n then .ok (h ▸ x.v) else .fail s!"width {x.w}, expected {n}"

-- Registers -------------------------------------------------------------------------------------

def gprRead (i : Fin 32) : M Bits := do return ⟨64, (← get).gpr i⟩

def gprWrite (i : Fin 32) (v : Bits) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with gpr := update s.gpr i v }

def gprPartRead (i : Fin 32) (lo w : Nat) : M Bits := do
  return Sliceable.slice (← gprRead i) lo w

def gprPartWrite (i : Fin 32) (lo w : Nat) (v : Bits) : M Unit := do
  let _ ← Bits.as w v
  gprWrite i (Isa.setSlice (← gprRead i) lo w v)

def RAX := gprRead 0
def RCX := gprRead 1
def RDX := gprRead 2
def RBX := gprRead 3
def RSP := gprRead 4
def RBP := gprRead 5
def RSI := gprRead 6
def RDI := gprRead 7
def R8 := gprRead 8
def R9 := gprRead 9
def R10 := gprRead 10
def R11 := gprRead 11
def R12 := gprRead 12
def R13 := gprRead 13
def R14 := gprRead 14
def R15 := gprRead 15
def R16 := gprRead 16
def R17 := gprRead 17
def R18 := gprRead 18
def R19 := gprRead 19
def R20 := gprRead 20
def R21 := gprRead 21
def R22 := gprRead 22
def R23 := gprRead 23
def R24 := gprRead 24
def R25 := gprRead 25
def R26 := gprRead 26
def R27 := gprRead 27
def R28 := gprRead 28
def R29 := gprRead 29
def R30 := gprRead 30
def R31 := gprRead 31

def RAX_write := gprWrite 0
def RCX_write := gprWrite 1
def RDX_write := gprWrite 2
def RBX_write := gprWrite 3
def RSP_write := gprWrite 4
def RBP_write := gprWrite 5
def RSI_write := gprWrite 6
def RDI_write := gprWrite 7
def R8_write := gprWrite 8
def R9_write := gprWrite 9
def R10_write := gprWrite 10
def R11_write := gprWrite 11
def R12_write := gprWrite 12
def R13_write := gprWrite 13
def R14_write := gprWrite 14
def R15_write := gprWrite 15
def R16_write := gprWrite 16
def R17_write := gprWrite 17
def R18_write := gprWrite 18
def R19_write := gprWrite 19
def R20_write := gprWrite 20
def R21_write := gprWrite 21
def R22_write := gprWrite 22
def R23_write := gprWrite 23
def R24_write := gprWrite 24
def R25_write := gprWrite 25
def R26_write := gprWrite 26
def R27_write := gprWrite 27
def R28_write := gprWrite 28
def R29_write := gprWrite 29
def R30_write := gprWrite 30
def R31_write := gprWrite 31

def AL := gprPartRead 0 0 8
def CL := gprPartRead 1 0 8
def DL := gprPartRead 2 0 8
def BL := gprPartRead 3 0 8
def AH := gprPartRead 0 8 8
def CH := gprPartRead 1 8 8
def DH := gprPartRead 2 8 8
def BH := gprPartRead 3 8 8
def SPL := gprPartRead 4 0 8
def BPL := gprPartRead 5 0 8
def SIL := gprPartRead 6 0 8
def DIL := gprPartRead 7 0 8
def AX := gprPartRead 0 0 16
def DX := gprPartRead 2 0 16

def AL_write := gprPartWrite 0 0 8
def CL_write := gprPartWrite 1 0 8
def DL_write := gprPartWrite 2 0 8
def BL_write := gprPartWrite 3 0 8
def AH_write := gprPartWrite 0 8 8
def CH_write := gprPartWrite 1 8 8
def DH_write := gprPartWrite 2 8 8
def BH_write := gprPartWrite 3 8 8
def SPL_write := gprPartWrite 4 0 8
def BPL_write := gprPartWrite 5 0 8
def SIL_write := gprPartWrite 6 0 8
def DIL_write := gprPartWrite 7 0 8
def AX_write := gprPartWrite 0 0 16
def DX_write := gprPartWrite 2 0 16

def regIndex (i : Int) : Outcome (Fin 32) :=
  if h : 0 ≤ i ∧ i < 32 then .ok ⟨i.toNat, by omega⟩ else .fail s!"register index {i}"

def ZMM (i : Int) : M Bits := do
  let i ← regIndex i
  return ⟨512, (← get).zmm i⟩

def ZMM_write (i : Int) (v : Bits) : M Unit := do
  let i ← regIndex i
  let v ← Bits.as 512 v
  modify fun s => { s with zmm := update s.zmm i v }

def K (i : Int) : M Bits := do
  if h : 0 ≤ i ∧ i < 8 then return ⟨64, (← get).k ⟨i.toNat, by omega⟩⟩
  else Isa.fail s!"opmask register index {i}"

-- Control & status register bitfield views (SDM Vol. 1 §3.4.3, §10.2.3; Vol. 3A §2.3–2.5) ------

abbrev RFLAGS_Type := Bits
abbrev CR0_Type := Bits
abbrev CR3_Type := Bits
abbrev CR4_Type := Bits
abbrev IA32_EFER_Type := Bits
abbrev XCR0_Type := Bits
abbrev IA32_U_CET_Type := Bits
abbrev MXCSR_Type := Bits

def RFLAGS_Type.CF (x : RFLAGS_Type) : Bits := Sliceable.slice x 0 1
def RFLAGS_Type.PF (x : RFLAGS_Type) : Bits := Sliceable.slice x 2 1
def RFLAGS_Type.AF (x : RFLAGS_Type) : Bits := Sliceable.slice x 4 1
def RFLAGS_Type.ZF (x : RFLAGS_Type) : Bits := Sliceable.slice x 6 1
def RFLAGS_Type.SF (x : RFLAGS_Type) : Bits := Sliceable.slice x 7 1
def RFLAGS_Type.DF (x : RFLAGS_Type) : Bits := Sliceable.slice x 10 1
def RFLAGS_Type.OF (x : RFLAGS_Type) : Bits := Sliceable.slice x 11 1
def RFLAGS_Type.VM (x : RFLAGS_Type) : Bits := Sliceable.slice x 17 1
def RFLAGS_Type.AC (x : RFLAGS_Type) : Bits := Sliceable.slice x 18 1
def RFLAGS_Type.set_CF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 0 1 v
def RFLAGS_Type.set_PF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 2 1 v
def RFLAGS_Type.set_AF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 4 1 v
def RFLAGS_Type.set_ZF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 6 1 v
def RFLAGS_Type.set_SF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 7 1 v
def RFLAGS_Type.set_DF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 10 1 v
def RFLAGS_Type.set_OF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 11 1 v

def CR0_Type.PE (x : CR0_Type) : Bits := Sliceable.slice x 0 1
def CR0_Type.EM (x : CR0_Type) : Bits := Sliceable.slice x 2 1
def CR0_Type.TS (x : CR0_Type) : Bits := Sliceable.slice x 3 1
def CR0_Type.AM (x : CR0_Type) : Bits := Sliceable.slice x 18 1
def CR0_Type.PG (x : CR0_Type) : Bits := Sliceable.slice x 31 1
def CR3_Type.LAM_U57 (x : CR3_Type) : Bits := Sliceable.slice x 61 1
def CR3_Type.LAM_U48 (x : CR3_Type) : Bits := Sliceable.slice x 62 1
def CR4_Type.PAE (x : CR4_Type) : Bits := Sliceable.slice x 5 1
def CR4_Type.OSFXSR (x : CR4_Type) : Bits := Sliceable.slice x 9 1
def CR4_Type.OSXMMEXCPT (x : CR4_Type) : Bits := Sliceable.slice x 10 1
def CR4_Type.LA57 (x : CR4_Type) : Bits := Sliceable.slice x 12 1
def CR4_Type.OSXSAVE (x : CR4_Type) : Bits := Sliceable.slice x 18 1
def CR4_Type.SMAP (x : CR4_Type) : Bits := Sliceable.slice x 21 1
def CR4_Type.CET (x : CR4_Type) : Bits := Sliceable.slice x 23 1
def CR4_Type.LASS (x : CR4_Type) : Bits := Sliceable.slice x 27 1
def CR4_Type.LAM_SUP (x : CR4_Type) : Bits := Sliceable.slice x 28 1
def IA32_EFER_Type.LME (x : IA32_EFER_Type) : Bits := Sliceable.slice x 8 1
def IA32_EFER_Type.LMA (x : IA32_EFER_Type) : Bits := Sliceable.slice x 10 1
def XCR0_Type.SSE (x : XCR0_Type) : Bits := Sliceable.slice x 1 1
def XCR0_Type.AVX (x : XCR0_Type) : Bits := Sliceable.slice x 2 1
def XCR0_Type.ZMM_Hi256 (x : XCR0_Type) : Bits := Sliceable.slice x 6 1
def XCR0_Type.Hi16_ZMM (x : XCR0_Type) : Bits := Sliceable.slice x 7 1
def XCR0_Type.APX_F (x : XCR0_Type) : Bits := Sliceable.slice x 19 1

/-- `MXCSR` layout (SDM Vol. 1 §10.2.3, Fig. 10-3). On processors without AVX512_FP16,
bits `[31:16]` are all reserved (`MXCSR_MASK = 0xFFFF`), so setting any bit in `[31:16]`
causes `LDMXCSR` to raise `#GP(0)`. -/
def MXCSR_Type.Exception_Flags (x : MXCSR_Type) : Bits := Sliceable.slice x 0 6
def MXCSR_Type.DAZ (x : MXCSR_Type) : Bits := Sliceable.slice x 6 1
def MXCSR_Type.Exception_Masks (x : MXCSR_Type) : Bits := Sliceable.slice x 7 6
def MXCSR_Type.OM (x : MXCSR_Type) : Bits := Sliceable.slice x 10 1
def MXCSR_Type.UM (x : MXCSR_Type) : Bits := Sliceable.slice x 11 1
def MXCSR_Type.RC (x : MXCSR_Type) : Bits := Sliceable.slice x 13 2
def MXCSR_Type.FTZ (x : MXCSR_Type) : Bits := Sliceable.slice x 15 1
def MXCSR_Type.RESERVED (x : MXCSR_Type) : Bits := Sliceable.slice x 16 16
def MXCSR_Type.DAZ16 (x : MXCSR_Type) : Bits := Sliceable.slice x 16 1
def MXCSR_Type.FTZ16 (x : MXCSR_Type) : Bits := Sliceable.slice x 17 1
def MXCSR_Type.set_Exception_Flags (x : MXCSR_Type) (v : Bits) : MXCSR_Type :=
  Isa.setSlice x 0 6 v

def IA32_U_CET_Type.SH_STK_EN (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 0 1
def IA32_U_CET_Type.ENDBR_EN (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 2 1
def IA32_U_CET_Type.NO_TRACK_EN (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 4 1
def IA32_U_CET_Type.SUPPRESS (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 11 1

def RFLAGS : M RFLAGS_Type := do return ⟨64, (← get).rflags⟩
def RFLAGS_write (v : RFLAGS_Type) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with rflags := v }
def CR0 : M CR0_Type := do return ⟨64, (← get).cr0⟩
def CR3 : M CR3_Type := do return ⟨64, (← get).cr3⟩
def CR4 : M CR4_Type := do return ⟨64, (← get).cr4⟩
def IA32_EFER : M IA32_EFER_Type := do return ⟨64, (← get).efer⟩
def XCR0 : M XCR0_Type := do return ⟨64, (← get).xcr0⟩
def MXCSR : M MXCSR_Type := do return ⟨32, (← get).mxcsr⟩
def MXCSR_write (v : MXCSR_Type) : M Unit := do
  let v ← Bits.as 32 v
  modify fun s => { s with mxcsr := v }

def RIP : M Bits := do return ⟨64, (← get).rip⟩
def RIP_write (v : Bits) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with rip := v }
def Next_IP : M Bits := do return ⟨64, (← get).nextIp⟩
def Next_IP_write (v : Bits) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with nextIp := v }
def Branch_Taken : M Bool := do return (← get).branchTaken
def Branch_Taken_write (v : Bool) : M Unit := modify fun s => { s with branchTaken := v }
def Default_Error_Code : M Bits := do return ⟨32, (← get).defaultErrorCode⟩
def Repeat_String_Operation : M Bool := do return (← get).repeatString
def Repeat_String_Operation_write (v : Bool) : M Unit :=
  modify fun s => { s with repeatString := v }

def CPL : M Int := do return (← get).cpl
def CS : M Segment := do return (← get).cs
def DS : M Segment := do return (← get).ds
def SS : M Segment := do return (← get).ss
def ES : M Segment := do return (← get).es
def FS : M Segment := do return (← get).fs
def GS : M Segment := do return (← get).gs
def CPUID_LA57 : M Bool := do return (← get).cpuidLa57
def CPUID_LAM : M Bool := do return (← get).cpuidLam
def CPUID_LASS : M Bool := do return (← get).cpuidLass
def CPUID_APX_F : M Bool := do return (← get).cpuidApxF
def CPUID_SHA : M Bool := do return (← get).cpuidSha
def CPUID_ADX : M Bool := do return (← get).cpuidAdx
def CPUID_BMI2 : M Bool := do return (← get).cpuidBmi2
def CPUID_BMI1 : M Bool := do return (← get).cpuidBmi1
def CPUID_LZCNT : M Bool := do return (← get).cpuidLzcnt
def CPUID_AESNI : M Bool := do return (← get).cpuidAesni
def CPUID_VAES : M Bool := do return (← get).cpuidVaes
def CPUID_AVX512_FP16 : M Bool := do return (← get).cpuidAvx512Fp16
def Config.Feature_4G_Limit_Treated_As_Flat_Segment : M Bool := do return (← get).flat4G
def Config.Feature_LAM_Moffs_Displacement : M Bool := do return (← get).lamMoffs
def Config.MODEP5 : M Bool := do return false

-- CET (unmodelled; disabled when CR4.CET = 0) ---------------------------------------------------

def IA32_CET (_ : Int) : M IA32_U_CET_Type := Isa.fail "CET is not modelled"
def SSP : M Bits := Isa.fail "CET is not modelled"
def SSP_write (_ : Bits) : M Unit := Isa.fail "CET is not modelled"
def cet_Shadow_Stack_Push (_ : Bits) (_ : Bits) : M Bits := Isa.fail "CET is not modelled"
def cet_Check_Return_RIP (_ : Int) (_ : Bits) : M Bits := Isa.fail "CET is not modelled"
def cet_Set_Tracker_Status (_ : Int) : M Unit := Isa.fail "CET is not modelled"

-- Memory ----------------------------------------------------------------------------------------

def inMode64 : M Bool := do
  let s ← get
  let d := s.cs.descriptor
  return Isa.Is_All_Ones (← IA32_EFER).LMA && Isa.Is_All_Ones (Sliceable.slice d 44 1) &&
    Isa.Is_All_Ones (Sliceable.slice d 43 1) && Isa.Is_All_Ones (Sliceable.slice d 53 1) &&
    Isa.Is_Zero (Sliceable.slice d 54 1)

def isCanonical (a : BitVec 64) : M Bool := do
  let n := if Isa.Is_All_Ones (← CR4).LA57 then 57 else 48
  return (a.setWidth n).signExtend 64 == a

def readBytes (m : Mem 64) (a : BitVec 64) (n : Nat) : Outcome (BitVec (8 * n)) :=
  match m.loadBytes a n with
  | some bs => .ok (BitVec.ofNat (8 * n) (bs.foldr (fun b acc => b.toNat + 256 * acc) 0))
  | none => Isa.raise 14

def Translate_Linear_To_Physical (linear : Address_Translation) (_ : Memory_Access_Type) :
    M Address_Translation := do
  let a ← Bits.as 64 linear.linear_address
  let _ ← readBytes (← get).mem a linear.num_bytes.toNat
  return { linear with translation1 := { linear.translation1 with physical_address := ⟨64, a⟩ } }

def Physical_Mem_Read (physical : Address_Translation) (size : Int) : M Bits := do
  let n := (size / 8).toNat
  let a ← Bits.as 64 physical.translation1.physical_address
  return ⟨8 * n, ← readBytes (← get).mem a n⟩

def Physical_Mem_Write (physical : Address_Translation) (size : Int) (value : Bits) : M Unit := do
  let n := (size / 8).toNat
  let a ← Bits.as 64 physical.translation1.physical_address
  let bytes := (List.range n).map fun i => (value.v >>> (8 * i)).toNat.toUInt8
  modify fun s => { s with mem := s.mem.storeBytes a bytes }

def breakpointsEnabled : M Bool := do return ((← get).dr7 &&& 0xFF) != 0

def Check_Data_Read_Breakpoint (_ : Bits) (_ : Int) : M Unit := do
  if ← breakpointsEnabled then Isa.fail "data breakpoints are not modelled"

def Check_Data_Write_Breakpoint (_ : Bits) (_ : Int) : M Unit := do
  if ← breakpointsEnabled then Isa.fail "data breakpoints are not modelled"

def Check_UC_Lock (_ : Memory_Type) : M Unit := Isa.fail "locked accesses are not modelled"
def Check_Split_Lock (_ : Bits) (_ : Int) : M Unit := Isa.fail "locked accesses are not modelled"
def Check_Bus_Lock_Trap (_ : Bits) (_ : Int) (_ : Memory_Type) : M Unit :=
  Isa.fail "locked accesses are not modelled"

set_option linter.unusedVariables false in
def Unimplemented_Feature (name : String) (continue_with_step : Bool := false)
    (fuzz_result : Bool := true) : M Unit :=
  Isa.fail s!"unimplemented in the spec: {name}"

def Mem_Fetch (rip : Bits) (size : Int) : M Bits := do
  let n := (size / 8).toNat
  if Isa.Unsigned (rip - (← RIP) + (n : Int)) > 15 then Isa.raise 13
  unless ← inMode64 do Isa.fail "only 64-bit mode is modelled"
  let a ← Bits.as 64 rip
  for i in List.range n do
    unless ← isCanonical (a + BitVec.ofNat 64 i) do Isa.raise 13
  return ⟨8 * n, ← readBytes (← get).code a n⟩

-- Forms -----------------------------------------------------------------------------------------

structure Decode where
  ip : Bits
  context : Instruction_Context
  mod : Bits
  reg : Bits
  rm : Bits
  opcode : Bits
  operand_size : Int
  address_size : Int
  stack_address_size : Int

structure VexForm where
  L : Option Nat
  W : Option Bool
  z : Option Bool

def ppOf : Option Nat → Nat
  | none => 0
  | some 0x66 => 1
  | some 0xF3 => 2
  | some 0xF2 => 3
  | some _ => 4

structure FormEncoding where
  mandatoryPrefix : Option Nat
  map : Instruction_Map
  opcode : Nat
  plusR : Bool
  modrm : Option (Option Nat)
  memory : Bool
  operandSize : Option Int
  default64 : Bool
  vex : Option VexForm := none
  disp8n : Nat := 1

-- Exception conditions (`<exception_check>`) ----------------------------------------------------

def cond_LockPrefix (c : Instruction_Context) : M Bool := return c.lock_prefix_present
def cond_REP_Not0 (c : Instruction_Context) : M Bool := return c.rep_prefix != 0
def cond_VEX_W_0 (c : Instruction_Context) : M Bool := return c.rex_w.v.toNat == 0
def cond_VEX_W_1 (c : Instruction_Context) : M Bool := return c.rex_w.v.toNat == 1
def cond_VEX_L_1 (c : Instruction_Context) : M Bool := return c.vex_LL.v.toNat == 1
def cond_OSZ_Prefix (c : Instruction_Context) : M Bool := return c.osz_prefix_present
def cond_CR4_OSFXSR_0 (_ : Instruction_Context) : M Bool := do return Isa.Is_Zero (← CR4).OSFXSR
def cond_CR0_EM_1 (_ : Instruction_Context) : M Bool := do return Isa.Is_All_Ones (← CR0).EM
def cond_CR0_TS_1 (_ : Instruction_Context) : M Bool := do return Isa.Is_All_Ones (← CR0).TS
def «cond_CPUID(ADX)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_ADX)
def «cond_CPUID(SHA)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_SHA)
def «cond_CPUID(BMI2)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_BMI2)
def «cond_CPUID(AESNI)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_AESNI)
def «cond_CPUID(VAES)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_VAES)
def cond_AES_Disabled_In_MSR (_ : Instruction_Context) : M Bool := do
  return (← get).aesDisabledInMsr

def cond_ModeRealOrVirtual (_ : Instruction_Context) : M Bool := do
  if Isa.Is_Zero (← CR0).PE then return true
  if Isa.Is_All_Ones (← IA32_EFER).LMA then return false
  return Isa.Is_All_Ones (← RFLAGS).VM

def cond_CR4_OSXSAVE_0 (_ : Instruction_Context) : M Bool := do return Isa.Is_Zero (← CR4).OSXSAVE
def cond_XCR0_AVX_0 (_ : Instruction_Context) : M Bool := do
  let x ← XCR0
  return Isa.Is_Zero x.AVX || Isa.Is_Zero x.SSE

/-- One architectural step in 64-bit mode: reset `Branch_Taken` and `Default_Error_Code`,
run `form`, and commit `RIP := Next_IP` unless `Branch_Taken`. -/
def step (form : M Unit) : M Unit := do
  Branch_Taken_write false
  modify fun s => { s with defaultErrorCode := 0 }
  form
  unless (← Branch_Taken) do RIP_write (← Next_IP)

end IxCCSdm.Spec
