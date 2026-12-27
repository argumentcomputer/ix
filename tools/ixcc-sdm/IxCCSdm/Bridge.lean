import IxCCSdm.Generated.Code
import IxCC.X86.Spec.Deterministic
import IxCC.X86.Avx2.Avx512.Ext
import IxCC.X86.EncodeBytes

/-!
# Bridge Between `IxCC.X86` and Intel SDM XML Semantics (`IxCCSdm.Bridge`)

Connects `IxCC.X86.Spec.Deterministic` (`SpecState`, `specExec`), `IxCC.X86.ByteEval`,
`IxCC.X86.Avx2` (`Avx2State`), `IxCC.X86.Avx2.Avx512` (`Avx512State`), and
`IxCC.X86.Avx2.Avx512.Ext` to the Intel SDM XML formal semantics (`IxCCSdm.Spec`).

Provides:
1. Architectural register/flag/memory mappings (`gprIndex`, `xmmIndex`, `ymmIndex`, `zmmIndex`).
2. `decodeForm` (running Intel's translated `Decode_Prefixes` and validating `FormName.encoding`)
   and `Sdm.run` (single architectural step).
3. Executable `runSdmBytes` / `selectForms` for Phase A differential testing across raw
   encoded `IxCC` machine-code bytes.
4. Formal `Inv`, `Placed`, `FlagsRefine`, `RelSpec`, `RelAvx2`, `RelAvx512` predicates for
   Phase B `ixcc_matches_sdm` equivalence proofs.
-/

set_option autoImplicit false

namespace IxCCSdm

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Spec
open IxCCSdm.Spec

/-! ## Architectural Register & Flag Mappings -/

def gprIndex : GPR → Fin 32
  | .rax => ⟨0, by decide⟩  | .rcx => ⟨1, by decide⟩
  | .rdx => ⟨2, by decide⟩  | .rbx => ⟨3, by decide⟩
  | .rsp => ⟨4, by decide⟩  | .rbp => ⟨5, by decide⟩
  | .rsi => ⟨6, by decide⟩  | .rdi => ⟨7, by decide⟩
  | .r8  => ⟨8, by decide⟩  | .r9  => ⟨9, by decide⟩
  | .r10 => ⟨10, by decide⟩ | .r11 => ⟨11, by decide⟩
  | .r12 => ⟨12, by decide⟩ | .r13 => ⟨13, by decide⟩
  | .r14 => ⟨14, by decide⟩ | .r15 => ⟨15, by decide⟩

def xmmIndex : XMM → Fin 32
  | .xmm0  => ⟨0, by decide⟩  | .xmm1  => ⟨1, by decide⟩
  | .xmm2  => ⟨2, by decide⟩  | .xmm3  => ⟨3, by decide⟩
  | .xmm4  => ⟨4, by decide⟩  | .xmm5  => ⟨5, by decide⟩
  | .xmm6  => ⟨6, by decide⟩  | .xmm7  => ⟨7, by decide⟩
  | .xmm8  => ⟨8, by decide⟩  | .xmm9  => ⟨9, by decide⟩
  | .xmm10 => ⟨10, by decide⟩ | .xmm11 => ⟨11, by decide⟩
  | .xmm12 => ⟨12, by decide⟩ | .xmm13 => ⟨13, by decide⟩
  | .xmm14 => ⟨14, by decide⟩ | .xmm15 => ⟨15, by decide⟩

def ymmIndex (y : Ymm) : Fin 32 := ⟨y.code, by have := y.code_lt; omega⟩

def zmmIndex (z : Zmm) : Fin 32 := ⟨z.code, z.code_lt⟩

def allGprs : List GPR :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def allXmms : List XMM :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Encode `IxCC`'s 4 flags (`CF`, `ZF`, `SF`, `OF`) into architectural `RFLAGS`
(bit 1 reserved=1, `DF=0`, `AC=0`, `VM=0`). -/
def rflagsOfByteFlags (f : ByteEval.Flags) : BitVec 64 :=
  let cf := (f.carry.getD false).toNat
  let zf := (f.zero.getD false).toNat
  let sf := (f.sign.getD false).toNat
  let of_ := (f.overflow.getD false).toNat
  BitVec.ofNat 64 (2 + cf + 64 * zf + 128 * sf + 2048 * of_)

/-- Extract `Option Bool` for the 4 flags from two SDM runs (`pick=0` vs `pick=allOnes`). -/
def mergeSdmFlags (r0 r1 : BitVec 64) : ByteEval.Flags :=
  let bit (k : Nat) : Option Bool :=
    let b0 := r0.getLsbD k
    let b1 := r1.getLsbD k
    if b0 == b1 then some b0 else none
  { carry := bit 0, zero := bit 6, sign := bit 7, overflow := bit 11 }

def mkSeg (desc : Nat) (stack code : Bool) : Segment :=
  { selector := Isa.bv 16 0
    descriptor := Isa.bv 64 desc
    descriptor_high := Isa.bv 64 0
    descriptor_valid := true
    is_stack := stack
    is_code := code
    is_64bit_mode_data_segment := false }

/-- Construct a clean 64-bit user-mode Intel SDM state with all `IxCC` ISA extensions enabled
(SSE2, SSSE3, SSE4.2/POPCNT, AES-NI, VAES, PCLMULQDQ, ABM/LZCNT, BMI1, BMI2, ADX, AVX2, AVX-512). -/
def mkSdmState
    (gprs : GPR → Word)
    (zmms : Zmm → Vec512)
    (flags : ByteEval.Flags)
    (rip : Word)
    (dataMem : List (Nat × UInt8))
    (codeBytes : List UInt8)
    (mxcsr : UInt32 := 0x1F80) : St :=
  let gprArr : Array (BitVec 64) :=
    (allGprs.map fun r => (gprs r).toBitVec).toArray
  let zmmArr : Array (BitVec 512) :=
    (Zmm.all.map fun z => zmms z).toArray
  let memMap : Mem 64 :=
    dataMem.foldl (fun m p => m.insert (BitVec.ofNat 64 p.1) p.2) ∅
  let codeMap : Mem 64 := Mem.ofByteList rip.toBitVec codeBytes
  { gpr := fun i => if h : i.val < gprArr.size then gprArr[i.val] else 0#64
    zmm := fun i => if h : i.val < zmmArr.size then zmmArr[i.val] else 0#512
    k := fun _ => 0#64
    rflags := rflagsOfByteFlags flags
    rip := rip.toBitVec
    cr0 := BitVec.ofNat 64 (2 ^ 31 + 1)
    cr3 := 0#64
    cr4 := BitVec.ofNat 64 (2 ^ 5 + 2 ^ 9 + 2 ^ 10 + 2 ^ 18)
    efer := BitVec.ofNat 64 (2 ^ 8 + 2 ^ 10)
    xcr0 := 0xE7#64
    cpl := 3
    cs := mkSeg (2 ^ 44 + 2 ^ 43 + 2 ^ 47 + 2 ^ 53 + 2 ^ 41) false true
    ds := mkSeg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    ss := mkSeg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) true false
    es := mkSeg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    fs := mkSeg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    gs := mkSeg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    mem := memMap
    code := codeMap
    nextIp := 0#64
    branchTaken := false
    defaultErrorCode := 0#32
    cpuidLa57 := false
    cpuidLam := false
    cpuidLass := false
    dr7 := 0#64
    cpuidApxF := false
    flat4G := false
    lamMoffs := false
    cpuidSha := true
    cpuidAdx := true
    cpuidBmi2 := true
    cpuidBmi1 := true
    cpuidLzcnt := true
    cpuidAesni := true
    cpuidVaes := true
    cpuidAvx512Fp16 := false
    aesDisabledInMsr := false
    mxcsr := mxcsr.toBitVec
    repeatString := false }

/-! ## SDM Instruction Decoding & Execution -/

/-- Decode instruction bytes at `RIP` as SDM form `f` using Intel's translated `Decode_Prefixes`
and validating `f.encoding` (`map`, `mandatoryPrefix`, `VEX`/`EVEX`, `opcode`, `ModRM`). -/
def decodeForm (f : FormName) : M Decode := do
  let enc := f.encoding
  let (context, map, opcode_ip) ← Decode_Prefixes (← RIP)
  unless map == enc.map do Isa.fail "the opcode map is not the form's"
  if context.vex_prefix_present || context.evex_prefix_present then
    let some v := enc.vex | Isa.fail "a VEX or EVEX prefix on a legacy form"
    unless context.vex_pp.v.toNat == ppOf enc.mandatoryPrefix do
      Isa.fail "VEX.pp or EVEX.pp is not the form's mandatory prefix"
    if let some l := v.L then
      unless context.vex_LL.v.toNat == l do Isa.fail "the vector length is not the form's"
    if let some w := v.W then
      unless context.rex_w.v.toNat == w.toNat do Isa.fail "VEX.W or EVEX.W is not the form's"
    if let some z := v.z then
      unless context.evex_z.v.toNat == z.toNat do Isa.fail "EVEX.z is not the form's"
  else
    match enc.mandatoryPrefix with
    | some 0x66 => unless context.osz_prefix_present do Isa.fail "no mandatory 66 prefix"
    | some p => unless context.rep_prefix == p do Isa.fail "no mandatory F2/F3 prefix"
    | none => pure ()
  let opcode ← Mem_Fetch opcode_ip 8
  unless (if enc.plusR then opcode.v.toNat / 8 == enc.opcode / 8 else opcode.v.toNat == enc.opcode) do
    Isa.fail "the opcode is not the form's"
  let ip := opcode_ip + (1 : Int)
  let operand_size := enc.operandSize.getD
    (if enc.default64 && context.operand_size == 32 then 64 else context.operand_size)
  let address_size := context.address_size
  match enc.modrm with
  | none =>
    return { ip, context, mod := Isa.bv 2 0, reg := Isa.bv 3 0, rm := Isa.bv 3 0, opcode,
             operand_size, address_size, stack_address_size := 64 }
  | some digit =>
    let modrm ← Mem_Fetch ip 8
    let mod := Sliceable.slice modrm 6 2
    let reg := Sliceable.slice modrm 3 3
    unless (mod.v.toNat != 3) = enc.memory do Isa.fail "the ModRM mod field is not the form's operand kind"
    if let some n := digit then
      unless reg.v.toNat == n do Isa.fail "the ModRM reg field is not the form's /digit"
    return { ip := ip + (1 : Int), context, mod, reg,
             rm := Sliceable.slice modrm 0 3, opcode, operand_size, address_size,
             stack_address_size := 64 }

/-- Execute one Intel SDM step for form `f` starting from state `σ`. -/
def sdmRunForm (f : FormName) (σ : St) : Outcome (Unit × St) :=
  (step (do f.run (← decodeForm f))).run σ

/-! ## Executable Two-Pass SDM Runner & Automatic Form Selector (Phase A) -/

inductive SdmResult where
  | ok (form : FormName) (st0 st1 : St)
  | exc (form : FormName) (vector : Int)
  | noMatchingForm (detail : String)
  | specFail (form : FormName) (msg : String)

def excName (vec : Int) : String :=
  match vec with
  | 0  => "#DE"
  | 6  => "#UD"
  | 7  => "#NM"
  | 12 => "#SS"
  | 13 => "#GP"
  | 14 => "#PF"
  | 17 => "#AC"
  | v  => s!"#EXC({v})"

def pickZero (w : Nat) : BitVec w := 0#w
def pickOnes (w : Nat) : BitVec w := BitVec.allOnes w

/-- Evaluate a single SDM form with both `UNSPECIFIED = 0` and `UNSPECIFIED = allOnes`. -/
def evalSdmFormTwoPass (f : FormName) (σ : St) : SdmResult :=
  let out := sdmRunForm f σ
  match out.eval pickZero with
  | .error (.inl vec) => .exc f vec
  | .error (.inr msg) => .specFail f msg
  | .ok ((), st0) =>
    match out.eval pickOnes with
    | .error (.inl vec) => .exc f vec
    | .error (.inr msg) => .specFail f msg
    | .ok ((), st1) => .ok f st0 st1

/-- Precomputed form buckets keyed by `(Instruction_Map, opcode)` for O(1) lookup. -/
structure FormIndex where
  exact : Std.HashMap (Nat × Nat) (List FormName)
  plusR : Std.HashMap (Nat × Nat) (List FormName)

def mapId : Instruction_Map → Nat
  | .Map_Legacy_0 => 0
  | .Map_Legacy_1 => 1
  | .Map_Legacy_2 => 2
  | .Map_Legacy_3 => 3
  | .Map_VEX_1    => 4
  | .Map_VEX_2    => 5
  | .Map_VEX_3    => 6
  | .Map_EVEX_1   => 7
  | .Map_EVEX_2   => 8
  | .Map_EVEX_3   => 9
  | _             => 10

def buildFormIndex : FormIndex := Id.run do
  let mut ex : Std.HashMap (Nat × Nat) (List FormName) := {}
  let mut pr : Std.HashMap (Nat × Nat) (List FormName) := {}
  for f in FormName.all do
    let enc := f.encoding
    let mid := mapId enc.map
    if enc.plusR then
      let k := (mid, enc.opcode / 8)
      pr := pr.insert k (f :: (pr.getD k []))
    else
      let k := (mid, enc.opcode)
      ex := ex.insert k (f :: (ex.getD k []))
  return { exact := ex, plusR := pr }

/-- Fast check whether `FormEncoding` matches pre-decoded `(context, map, opcode, modrm?)`. -/
private def encodingMatches (enc : FormEncoding) (context : Instruction_Context)
    (map : Instruction_Map) (opcode : Nat) (modrm? : Option Nat) : Bool :=
  if map != enc.map then false
  else
    let prefOk :=
      if context.vex_prefix_present || context.evex_prefix_present then
        match enc.vex with
        | none => false
        | some v =>
          context.vex_pp.v.toNat == ppOf enc.mandatoryPrefix &&
          (match v.L with | none => true | some l => context.vex_LL.v.toNat == l) &&
          (match v.W with | none => true | some w => context.rex_w.v.toNat == w.toNat) &&
          (match v.z with | none => true | some z => context.evex_z.v.toNat == z.toNat)
      else
        match enc.mandatoryPrefix with
        | some 0x66 => context.osz_prefix_present
        | some p => context.rep_prefix == p
        | none => true
    if !prefOk then false
    else
      let opOk := if enc.plusR then opcode / 8 == enc.opcode / 8 else opcode == enc.opcode
      if !opOk then false
      else
        match enc.modrm with
        | none => true
        | some digit =>
          match modrm? with
          | none => false
          | some m =>
            let mod := (m / 64) % 4
            let reg := (m / 8) % 8
            ((mod != 3) == enc.memory) &&
            (match digit with | none => true | some n => reg == n)

/-- Automatically decode the raw instruction bytes at `σ.rip` using Intel's `Decode_Prefixes`,
select the matching Intel SDM form(s) from `idx`, and run two-pass evaluation.

When multiple SDM forms share an opcode and distinguish themselves via `#UD` form-selector
exception checks (e.g. `MOVSX`/`MOVZX` `VEX_W_0`/`VEX_W_1`/`OSZ_Prefix`, `CDQ`/`CQO`,
`NOP_90` vs `NOP_0F1F`), we pick the form that does not raise `#UD` (`exc 6`).
For forms with mandatory legacy prefix (`66`/`F2`/`F3`), forms requiring a mandatory prefix
take priority over `none`-prefix forms when that prefix is present. -/
def runSdmBytes (idx : FormIndex) (σ : St) : SdmResult :=
  match ((do Decode_Prefixes (← RIP)).run σ).eval pickZero with
  | .error (.inl vec) => .noMatchingForm s!"Decode_Prefixes raised {excName vec}"
  | .error (.inr msg) => .noMatchingForm s!"Decode_Prefixes failed: {msg}"
  | .ok ((context, map, opcode_ip), _) =>
    match ((Mem_Fetch opcode_ip 8).run σ).eval pickZero with
    | .error (.inl vec) => .noMatchingForm s!"opcode fetch raised {excName vec}"
    | .error (.inr msg) => .noMatchingForm s!"opcode fetch failed: {msg}"
    | .ok (opBits, _) =>
      let opNat := opBits.v.toNat
      let modrm? : Option Nat :=
        match ((Mem_Fetch (opcode_ip + (1 : Int)) 8).run σ).eval pickZero with
        | .ok (mb, _) => some mb.v.toNat
        | .error _ => none
      let mid := mapId map
      let rawCands := (idx.exact.getD (mid, opNat) []) ++ (idx.plusR.getD (mid, opNat / 8) [])
      let matched := rawCands.filter fun f =>
        encodingMatches f.encoding context map opNat modrm?
      if matched.isEmpty then
        .noMatchingForm s!"no SDM form for map={reprStr map} op=0x{String.ofList (Nat.toDigits 16 opNat)}"
      else
        -- Prefer forms with explicit mandatoryPrefix over generic `none`-prefix forms
        -- when a legacy 66/F2/F3 prefix is present (e.g. `F3 0F BD` = LZCNT over BSR).
        let prefSpecific := matched.filter fun f => f.encoding.mandatoryPrefix.isSome
        let ordered := prefSpecific ++ (matched.filter fun f => f.encoding.mandatoryPrefix.isNone)
        -- Run candidates; prefer `.ok`, then non-#UD exceptions (like `#DE`/`#GP`/`#PF`), else first.
        let results := ordered.map fun f => evalSdmFormTwoPass f σ
        match results.find? (fun r => match r with | .ok .. => true | _ => false) with
        | some r => r
        | none =>
          match results.find? (fun r => match r with | .exc _ v => v != 6 | _ => false) with
          | some r => r
          | none => results.headD (.noMatchingForm "empty candidate results")

/-! ## Formal Invariants & Simulation Relations (Phase B) -/

/-- Address in the canonical low user half (`< 2^47`, valid under both 4- and 5-level paging). -/
def Low (a : BitVec 64) : Prop := a.toNat < 2 ^ 47

/-- A 64-bit code segment descriptor (`S=1`, executable, `L=1`, `D=0`). -/
def Cs64 (c : Segment) : Prop :=
  ∃ d : BitVec 64, c.descriptor = ⟨64, d⟩ ∧
    d.getLsbD 44 ∧ d.getLsbD 43 ∧ d.getLsbD 53 ∧ ¬d.getLsbD 54

/-- 64-bit user-mode architectural environment invariant (matching `mkSdmState`). -/
structure Inv (σ : St) : Prop where
  longMode : σ.efer.getLsbD 8 ∧ σ.efer.getLsbD 10
  paging : σ.cr0.getLsbD 31 ∧ σ.cr0.getLsbD 0 ∧ σ.cr4.getLsbD 5
  cs64 : Cs64 σ.cs
  user : σ.cpl = 3
  dataSegs : σ.ds.is_64bit_mode_data_segment = false ∧
    σ.ss.is_64bit_mode_data_segment = false ∧ σ.ss.is_stack = true
  noAlignmentCheck : ¬σ.rflags.getLsbD 18
  sse : σ.cr4.getLsbD 9 ∧ ¬σ.cr0.getLsbD 2 ∧ ¬σ.cr0.getLsbD 3
  noBreakpoints : σ.dr7 &&& 0xFF = 0
  noCet : ¬σ.cr4.getLsbD 23
  avx512 : σ.cr4.getLsbD 18 ∧ σ.xcr0 &&& 0xE7 = 0xE7
  adx : σ.cpuidAdx = true
  bmi1 : σ.cpuidBmi1 = true
  bmi2 : σ.cpuidBmi2 = true
  lzcnt : σ.cpuidLzcnt = true
  aesni : σ.cpuidAesni = true
  vaes : σ.cpuidVaes = true
  aesEnabled : σ.aesDisabledInMsr = false

/-- Instruction bytes `bs` are placed at `pc` in `σ.code` within canonical low user space. -/
structure Placed (bs : List UInt8) (pc : BitVec 64) (σ : St) : Prop where
  lenLe15 : bs.length ≤ 15
  bytes : ∀ k (hk : k < bs.length), σ.code.get? (pc + BitVec.ofNat 64 k) = some bs[k]
  low : pc.toNat + bs.length ≤ 2 ^ 47

/-- `IxCC` flags soundly refine SDM `RFLAGS`: every defined `IxCC` flag equals the
corresponding `RFLAGS` bit (`CF`=0, `ZF`=6, `SF`=7, `OF`=11). -/
structure FlagsRefine (ix : ByteEval.Flags) (rflags : BitVec 64) : Prop where
  cf : ∀ b, ix.carry = some b → rflags.getLsbD 0 = b
  zf : ∀ b, ix.zero = some b → rflags.getLsbD 6 = b
  sf : ∀ b, ix.sign = some b → rflags.getLsbD 7 = b
  of_ : ∀ b, ix.overflow = some b → rflags.getLsbD 11 = b

/-- Exact flag agreement when all 4 `IxCC` flags are defined. -/
def flagsOfRflags (r : BitVec 64) : ByteEval.Flags :=
  { carry := some (r.getLsbD 0)
    zero := some (r.getLsbD 6)
    sign := some (r.getLsbD 7)
    overflow := some (r.getLsbD 11) }

/-- Memory correspondence between `IxCC.X86.Memory` and SDM `Mem 64`. -/
structure MemRel (ixMem : Memory) (sdmMem : Mem 64) : Prop where
  agree : ∀ a b, sdmMem.get? a = some b →
    ixMem.readable (UInt64.ofBitVec a) = true ∧
    ixMem.writable (UInt64.ofBitVec a) = true ∧
    ixMem.bytes (UInt64.ofBitVec a) = b
  low : ∀ a, a ∈ sdmMem → Low a

/-- State relation between `IxCC.X86.Spec.SpecState` and Intel SDM `St`. -/
structure RelSpec (st : SpecState) (σ : St) : Prop where
  gpr : ∀ r : GPR, σ.gpr (gprIndex r) = (st.gprs r).toBitVec
  xmm : ∀ x : XMM, (σ.zmm (xmmIndex x)).extractLsb' 0 128 = st.xmms x
  flags : FlagsRefine st.flags σ.rflags
  rip : σ.rip = st.rip.toBitVec
  mem : MemRel st.mem σ.mem

/-- State relation between `IxCC.X86.Avx2.Avx2State` and Intel SDM `St`. -/
structure RelAvx2 (st : Avx2State) (σ : St) : Prop where
  gpr : ∀ r : GPR, σ.gpr (gprIndex r) = (st.core.registers r).toBitVec
  ymm : ∀ y : Ymm, (σ.zmm (ymmIndex y)).extractLsb' 0 256 = st.ymms y
  flags : FlagsRefine st.flags σ.rflags
  rip : σ.rip = st.rip.toBitVec
  mem : MemRel st.core.memory σ.mem

/-- State relation between `IxCC.X86.Avx2.Avx512.Avx512State` and Intel SDM `St`. -/
structure RelAvx512 (st : Avx512State) (σ : St) : Prop where
  gpr : ∀ r : GPR, σ.gpr (gprIndex r) = (st.core.registers r).toBitVec
  zmm : ∀ z : Zmm, σ.zmm (zmmIndex z) = st.zmms z
  flags : FlagsRefine st.flags σ.rflags
  rip : σ.rip = st.rip.toBitVec
  mem : MemRel st.core.memory σ.mem

end IxCCSdm
