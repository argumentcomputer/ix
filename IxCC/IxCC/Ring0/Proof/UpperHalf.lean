import IxCC.Ring0.UpperHalf
import IxCC.Ring0.Proof

/-!
# `IxCC.Ring0.Proof.UpperHalf`: Upper-Half Canonical Layout, Strict RW Confinement & Fuel-Metered Frame Proofs

Proves:
1. **Upper-Half Canonical Linux Layout (`isUpperCanonical_iff_high17`,
   `upperCanonicalOk_high16_ones`, `upperCanonicalOk_no_wrap`,
   `upperCanonicalOk_wx_disjoint`, `exists_upperCanonicalOk`)**:
   Every address in `.text`, `.rodata`, `region`, `stack`, and `ret` lies in
   `[0xFFFF800000000000, 2^64)` with high-16-bit sign extension `0xFFFF`,
   zero `2^64` wraparound, and W^X separation of `.text`/`.rodata` from writable
   `R.mapped`.
2. **Dynamic D20 & Decoder Footprint Confinement (`decodeAt_isDirectControlOrData`,
   `byteEval_execute_accesses_confined`)**:
   Every dynamically decoded instruction is unprivileged and direct-control-or-data
   (preserving `op_rows_no_privileged_opcode` and `op_rows_direct_control_and_unprivileged`),
   and every read/write access in `decodedReads`/`decodedWrites` lies within
   `readable`/`writable`.
3. **Semantic Read Non-Interference (`byteEval_execute_agreeOn`,
   `runFuelBound_read_noninterference`)**:
   Mutating any byte outside `R.allowedRead` (`R.mapped ∪ R.inText ∪ R.inRodata`)
   produces the exact same `Ring0FuelOutcome`, fault, step count, metered edge
   count, observable trace, final registers, and final bytes inside `R.allowedRead`.
4. **Deterministic Fuel Termination (`fuelMetered_terminates`)**:
   Any non-halting / infinite-loop SIP terminates deterministically with `.fuel`
   within the exact prologue/back-edge fuel budget while preserving `RwConfined`
   and `FramePreserved`.
5. **Admitted Ring-0 SIP Read+Write Frame Theorem (`admittedRing0Sip_rw_frame`)**:
   Combines certificate replay (`UpperHalfSip.verifyProgram`) with `UpperCanonicalOk`,
   D20/unprivileged opcode preservation, strict `RwConfined` trace confinement,
   zero out-of-region writes (`.text`, `.rodata`, kernel page tables, peer SIPs),
   and exact read non-interference across every `Ring0FuelOutcome`
   (`.ok`, `.fuel`, `.heap`, `.stack`, `.cancelled`).
-/

set_option autoImplicit false

namespace IxCC.Ring0

open IxCC.X86 (Word GPR Width Memory Core Registers Op Mnemonic Arg Slot Implicit Access)

/-! ## 1. Upper-Half Canonical Bounds, Sign Extension, Zero Wraparound & W^X -/

/-- An address lies in `[0xFFFF800000000000, 2^64)` iff its top 17 bits
(bits 47..63) are all `1` (`a >>> 47 = 0x1FFFF`). -/
theorem isUpperCanonical_iff_high17 (a : Word) :
    isUpperCanonical a = true ↔ a >>> 47 = 0x1FFFF := by
  have hlt : a.toNat < 2 ^ 64 := a.toNat_lt_size
  unfold isUpperCanonical upperHalfBaseNat
  rw [decide_eq_true_eq]
  constructor
  · intro h
    apply UInt64.toNat_inj.mp
    have hs : (a >>> (47 : Word)).toNat = a.toNat / 2 ^ 47 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [hs]
    change a.toNat / 2 ^ 47 = 0x1FFFF
    omega
  · intro h
    have hnat := congrArg UInt64.toNat h
    have hs : (a >>> (47 : Word)).toNat = a.toNat / 2 ^ 47 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [hs] at hnat
    change a.toNat / 2 ^ 47 = 0x1FFFF at hnat
    omega

/-- Any upper-half canonical address has canonical high-16-bit sign extension
`0xFFFF` (`a >>> 48 = 0xFFFF`). -/
theorem isUpperCanonical_high16 {a : Word} (h : isUpperCanonical a = true) :
    a >>> 48 = 0xFFFF := by
  have hlt : a.toNat < 2 ^ 64 := a.toNat_lt_size
  unfold isUpperCanonical upperHalfBaseNat at h
  rw [decide_eq_true_eq] at h
  apply UInt64.toNat_inj.mp
  have hs : (a >>> (48 : Word)).toNat = a.toNat / 2 ^ 48 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [hs]
  change a.toNat / 2 ^ 48 = 0xFFFF
  omega

/-- Adding any in-bounds offset `i < len` to an `UpperRangeOk start len` base
never wraps across `2^64` and stays upper-half canonical. -/
theorem upperRangeOk_no_wrap {start : Word} {len i : Nat}
    (h : UpperRangeOk start len) (hi : i < len) :
    (start + UInt64.ofNat i).toNat = start.toNat + i ∧
    isUpperCanonical (start + UInt64.ofNat i) = true := by
  rcases h with ⟨hup, hnw⟩
  unfold wordModulus at hnw
  have hadd : (start + UInt64.ofNat i).toNat = start.toNat + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
    have hi64 : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hadd, ?_⟩
  unfold isUpperCanonical
  rw [decide_eq_true_eq]
  omega

/-- Under `UpperCanonicalOk R`, every segment (`.text`, `.rodata`, `region`,
and `stack`) lies in `[0xFFFF800000000000, 2^64)` with zero `2^64` wraparound. -/
theorem upperCanonicalOk_no_wrap {R : SipRegion} (hR : UpperCanonicalOk R) :
    UpperRangeOk R.driver.base R.textSize ∧
    UpperRangeOk R.rodataBase R.rodataSize ∧
    UpperRangeOk R.driver.region R.driver.size.toNat ∧
    (upperHalfBaseNat ≤ R.stackLowNat ∧ R.stackLowNat + R.stackLenNat ≤ wordModulus ∧
      R.stackLowNat + R.stackLenNat = R.driver.sp.toNat + 8) := by
  have hspLow := hR.spLow
  have hstackNoWrap := hR.stackNoWrap
  refine ⟨⟨hR.textUpper, hR.textNoWrap⟩, ⟨hR.rodataUpper, hR.rodataNoWrap⟩,
    ⟨hR.regionUpper, hR.regionNoWrap⟩, ?_⟩
  unfold SipRegion.stackLowNat SipRegion.stackLenNat
  omega

/-- Under `UpperCanonicalOk R`, every readable address in `R.allowedRead`
(`R.mapped ∪ R.inText ∪ R.inRodata`) and `R.driver.ret` is upper-half canonical
with high-17 bits `0x1FFFF` and high-16 bits `0xFFFF`. -/
theorem upperCanonicalOk_high16_ones {R : SipRegion} (hR : UpperCanonicalOk R) :
    (∀ a, R.allowedRead a = true →
      isUpperCanonical a = true ∧ a >>> 47 = 0x1FFFF ∧ a >>> 48 = 0xFFFF) ∧
    (isUpperCanonical R.driver.ret = true ∧
      R.driver.ret >>> 47 = 0x1FFFF ∧ R.driver.ret >>> 48 = 0xFFFF) := by
  have hspLow := hR.spLow
  have htextUp := hR.textUpper
  have hroUp := hR.rodataUpper
  have hregUp := hR.regionUpper
  have hretUp : isUpperCanonical R.driver.ret = true := by
    simp [isUpperCanonical, hR.retUpper]
  refine ⟨?_, hretUp, (isUpperCanonical_iff_high17 _).mp hretUp, isUpperCanonical_high16 hretUp⟩
  intro a ha
  have hcan : isUpperCanonical a = true := by
    simp only [SipRegion.allowedRead, SipRegion.mapped, X86.Driver.mapped,
      X86.Driver.inRegion, X86.Driver.inStack, SipRegion.inText, X86.Driver.inText,
      SipRegion.inRodata, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [isUpperCanonical, decide_eq_true_eq]
    rcases ha with ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩ <;> omega
  exact ⟨hcan, (isUpperCanonical_iff_high17 a).mp hcan, isUpperCanonical_high16 hcan⟩

/-- Under `UpperCanonicalOk R`, strict W^X and internal arena disjointness hold:
`.text` and `.rodata` are disjoint from writable `R.mapped` and from each other,
and `inRegion` is disjoint from `inStack`. -/
theorem upperCanonicalOk_wx_disjoint {R : SipRegion} (hR : UpperCanonicalOk R) :
    (∀ a, R.inText a = true → R.mapped a = false) ∧
    (∀ a, R.inRodata a = true → R.mapped a = false) ∧
    (∀ a, R.inText a = true → R.inRodata a = false) ∧
    (∀ a, R.inRegion a = true → R.inStack a = false) := by
  have hspLow := hR.spLow
  have hstackEq : R.stackLowNat + R.stackLenNat = R.driver.sp.toNat + 8 := by
    unfold SipRegion.stackLowNat SipRegion.stackLenNat; omega
  have hstackApart := hR.stackApartRegion
  have htReg := hR.textDisjointRegion
  have htStk := hR.textDisjointStack
  have hrReg := hR.rodataDisjointRegion
  have hrStk := hR.rodataDisjointStack
  have htRo := hR.textDisjointRodata
  unfold RangeDisjoint at hstackApart htReg htStk hrReg hrStk htRo
  unfold SipRegion.stackLowNat SipRegion.stackLenNat at hstackApart htStk hrStk hstackEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ht
    simp only [SipRegion.inText, X86.Driver.inText, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [SipRegion.mapped, X86.Driver.mapped, X86.Driver.inRegion, X86.Driver.inStack,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> omega
  · intro a hr
    simp only [SipRegion.inRodata, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [SipRegion.mapped, X86.Driver.mapped, X86.Driver.inRegion, X86.Driver.inStack,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> omega
  · intro a ht
    simp only [SipRegion.inText, X86.Driver.inText, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [SipRegion.inRodata, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · intro a hr
    simp only [SipRegion.inRegion, X86.Driver.inRegion, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [SipRegion.inStack, X86.Driver.inStack, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- Concrete canonical Linux x86-64 upper-half Ring-0 `X86.Driver` layout:
- `.text` at `0xFFFFFFFFC0000000` (kernel module space)
- SIP heap arena at `[0xFFFF888000000000, 0xFFFF888000010000)` (direct-map space)
- SIP stack at `sp = 0xFFFF888010000008` (`budget = 0x2000`)
- Return trampoline at `0xFFFFFFFF81000000` (kernel `.text` space). -/
def upperHalfDriver_default (init : Word → UInt8 := fun _ => 0) : X86.Driver where
  base   := UInt64.ofNat 0xFFFFFFFFC0000000
  region := UInt64.ofNat 0xFFFF888000000000
  size   := UInt64.ofNat 0x00010000
  budget := UInt64.ofNat 0x00002000
  sp     := UInt64.ofNat 0xFFFF888010000008
  ret    := UInt64.ofNat 0xFFFFFFFF81000000
  init   := init
  flags  := {}
  other  := fun _ => 0

/-- Concrete canonical Linux x86-64 upper-half `SipRegion` pairing
`upperHalfDriver_default` with `.rodata` at `0xFFFFFFFFC0400000`. -/
def upperHalfRegion_default (init : Word → UInt8 := fun _ => 0)
    (textSize rodataSize : Nat) : SipRegion where
  driver     := upperHalfDriver_default init
  textSize   := textSize
  rodataBase := UInt64.ofNat 0xFFFFFFFFC0400000
  rodataSize := rodataSize

private theorem word_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- Non-vacuity witness: for any `textSize ≤ 0x400000` and `rodataSize ≤ 0x400000`,
`upperHalfRegion_default` satisfies `UpperCanonicalOk`. -/
theorem exists_upperCanonicalOk (init : Word → UInt8) {textSize rodataSize : Nat}
    (htext : textSize ≤ 0x00400000) (hrodata : rodataSize ≤ 0x00400000) :
    UpperCanonicalOk (upperHalfRegion_default init textSize rodataSize) := by
  have hb : (UInt64.ofNat 0xFFFFFFFFC0000000).toNat = 0xFFFFFFFFC0000000 :=
    word_ofNat_toNat (by omega)
  have hro : (UInt64.ofNat 0xFFFFFFFFC0400000).toNat = 0xFFFFFFFFC0400000 :=
    word_ofNat_toNat (by omega)
  have hreg : (UInt64.ofNat 0xFFFF888000000000).toNat = 0xFFFF888000000000 :=
    word_ofNat_toNat (by omega)
  have hsz : (UInt64.ofNat 0x00010000).toNat = 0x00010000 :=
    word_ofNat_toNat (by omega)
  have hbg : (UInt64.ofNat 0x00002000).toNat = 0x00002000 :=
    word_ofNat_toNat (by omega)
  have hsp : (UInt64.ofNat 0xFFFF888010000008).toNat = 0xFFFF888010000008 :=
    word_ofNat_toNat (by omega)
  have hret : (UInt64.ofNat 0xFFFFFFFF81000000).toNat = 0xFFFFFFFF81000000 :=
    word_ofNat_toNat (by omega)
  have hretSub : (UInt64.ofNat 0xFFFFFFFF81000000 - UInt64.ofNat 0xFFFFFFFFC0000000).toNat =
      0xFFFFFFFFC1000000 := by
    rw [UInt64.toNat_sub, hb, hret]
  refine
    { aligned := by dsimp only [upperHalfRegion_default, upperHalfDriver_default]; rw [hreg]
      minSize := by dsimp only [upperHalfRegion_default, upperHalfDriver_default]; rw [hsz]; omega
      spAlign := by dsimp only [upperHalfRegion_default, upperHalfDriver_default]; rw [hsp]
      budgetMin := by dsimp only [upperHalfRegion_default, upperHalfDriver_default]; rw [hbg]; omega
      spLow := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, upperHalfBaseNat]
        rw [hsp, hbg]; omega
      textUpper := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, upperHalfBaseNat]
        rw [hb]; omega
      textNoWrap := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, wordModulus]
        rw [hb]; omega
      rodataUpper := by
        dsimp only [upperHalfRegion_default, upperHalfBaseNat]
        rw [hro]; omega
      rodataNoWrap := by
        dsimp only [upperHalfRegion_default, wordModulus]
        rw [hro]; omega
      regionUpper := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, upperHalfBaseNat]
        rw [hreg]; omega
      regionNoWrap := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, wordModulus]
        rw [hreg, hsz]; omega
      stackNoWrap := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, wordModulus]
        rw [hsp]; omega
      retUpper := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, upperHalfBaseNat]
        rw [hret]; omega
      retOut := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default]
        rw [hretSub]; omega
      stackApartRegion := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default,
          RangeDisjoint, SipRegion.stackLowNat, SipRegion.stackLenNat]
        rw [hreg, hsz, hsp, hbg]; left; omega
      textDisjointRegion := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, RangeDisjoint]
        rw [hb, hreg, hsz]; right; omega
      textDisjointStack := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default,
          RangeDisjoint, SipRegion.stackLowNat, SipRegion.stackLenNat]
        rw [hb, hsp, hbg]; right; omega
      rodataDisjointRegion := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, RangeDisjoint]
        rw [hro, hreg, hsz]; right; omega
      rodataDisjointStack := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default,
          RangeDisjoint, SipRegion.stackLowNat, SipRegion.stackLenNat]
        rw [hro, hsp, hbg]; right; omega
      textDisjointRodata := by
        dsimp only [upperHalfRegion_default, upperHalfDriver_default, RangeDisjoint]
        rw [hb, hro]; left; omega }

@[simp] theorem sipRegion_mem_readable (R : SipRegion) (bytes : Word → UInt8) :
    (R.mem bytes).readable = R.allowedRead := rfl

@[simp] theorem sipRegion_mem_writable (R : SipRegion) (bytes : Word → UInt8) :
    (R.mem bytes).writable = R.mapped := rfl

/-- Under `UpperCanonicalOk R`, every byte outside `R.mapped` lies outside the
return slot `[R.driver.sp, R.driver.sp + 8)` and is unchanged by `R.mem`. -/
theorem sipRegion_mem_unmapped_bytes {R : SipRegion} (hR : UpperCanonicalOk R)
    (bytes : Word → UInt8) {addr : Word} (hunm : R.mapped addr = false) :
    (R.mem bytes).bytes addr = bytes addr := by
  unfold SipRegion.mem Memory.write
  apply Rt.Proof.writeLittle_bytes_out (by simp [Width.bytes])
  · simp only [Width.bytes]
    have := hR.stackNoWrap
    unfold wordModulus at this
    exact this
  · simp only [SipRegion.mapped, X86.Driver.mapped, X86.Driver.inRegion, X86.Driver.inStack,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hunm
    have hspLow := hR.spLow
    simp only [Width.bytes]
    omega

/-- If two byte maps agree on `R.allowedRead`, the corresponding `R.mem` memories
satisfy `MemAgreeOn R.allowedRead`. -/
theorem sipRegion_mem_agreeOn (R : SipRegion) {bytes₁ bytes₂ : Word → UInt8}
    (hagree : ∀ a, R.allowedRead a = true → bytes₁ a = bytes₂ a) :
    MemAgreeOn R.allowedRead (R.mem bytes₁) (R.mem bytes₂) := by
  refine ⟨rfl, rfl, ?_⟩
  intro addr hread
  unfold SipRegion.mem Memory.write
  suffices ∀ n,
      ((⟨bytes₁, R.allowedRead, R.allowedWrite⟩ : Memory).writeLittle R.driver.sp R.driver.ret n).bytes addr =
      ((⟨bytes₂, R.allowedRead, R.allowedWrite⟩ : Memory).writeLittle R.driver.sp R.driver.ret n).bytes addr from
    this Width.w64.bytes
  intro n
  induction n with
  | zero => exact hagree addr hread
  | succ n ih =>
    simp only [Memory.writeLittle, Memory.writeByte]
    split
    · rfl
    · exact ih

/-! ## 2. Dynamic Decoder Bounds & D20 Unprivileged Direct-Control Preservation -/

/-- Any instruction decoded by `X86.Decode.decodeAt` lies strictly within `text`
with architectural length in `1..15`. -/
theorem decodeAt_bounds {text : ByteArray} {offset : Nat} {decoded : X86.Decode.Decoded}
    (h : X86.Decode.decodeAt text offset = some decoded) :
    offset < text.size ∧ 0 < decoded.length ∧ decoded.length ≤ 15 := by
  unfold X86.Decode.decodeAt at h
  by_cases hge : offset ≥ text.size
  · simp [hge] at h
  · simp only [hge, ↓reduceIte, bind, Option.bind] at h
    cases hone : X86.Decode.one (text.data.toList.drop offset) with
    | none => rw [hone] at h; cases h
    | some pair =>
      rw [hone] at h
      rcases pair with ⟨op, rest⟩
      dsimp only at h
      split at h
      · rename_i hlen
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
        exact ⟨by omega, hlen.1, hlen.2⟩
      · cases h

private theorem parser_bind_eq_some {α β : Type} {p : X86.Decode.Parser α}
    {f : α → X86.Decode.Parser β} {input : List UInt8} {b : β} {rest : List UInt8}
    (h : (p >>= f) input = some (b, rest)) :
    ∃ a mid, p input = some (a, mid) ∧ f a mid = some (b, rest) := by
  simp only [bind, StateT.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨a, mid⟩, hp, hf⟩
  exact ⟨a, mid, hp, hf⟩

private theorem operands_tail_op_eq {o : Op} {rexByte : Option X86.Decode.Rex}
    {fields : Option X86.RegOp × Option Arg} {input rest : List UInt8}
    {op : X86.Decode.Operation}
    (h : ((do
        let imm ← X86.Decode.immediate (X86.desc o).enc.imm
        let args ← X86.Decode.lift (X86.Decode.assemble o.form fields.1 fields.2 imm)
        if o.argsOk args && X86.Decode.byteRegistersOk (X86.desc o).enc rexByte.isSome fields.1 fields.2 then
          pure (X86.Decode.Operation.op o args)
        else X86.Decode.fail) : X86.Decode.Parser X86.Decode.Operation) input = some (op, rest)) :
    ∃ args, op = .op o args := by
  obtain ⟨imm, mid2, _, h2⟩ := parser_bind_eq_some h
  obtain ⟨args, mid3, _, h3⟩ := parser_bind_eq_some h2
  split at h3
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h3
    exact ⟨args, h3.1.symm⟩
  · cases h3

private theorem operands_op_eq {o : Op} {rexByte : Option X86.Decode.Rex} {opcode : UInt8}
    {preread : Option UInt8} {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.operands o rexByte opcode preread input = some (op, rest)) :
    ∃ args, op = .op o args := by
  unfold X86.Decode.operands at h
  cases hmod : (X86.desc o).enc.modrm <;> rw [hmod] at h <;> dsimp only at h
  · obtain ⟨fields, mid1, _, h1⟩ := parser_bind_eq_some h
    exact operands_tail_op_eq h1
  · cases preread <;> dsimp only at h <;>
    · obtain ⟨modrm, mid0, _, h0⟩ := parser_bind_eq_some h
      obtain ⟨fields, mid1, _, h1⟩ := parser_bind_eq_some h0
      exact operands_tail_op_eq h1
  · cases preread <;> dsimp only at h <;>
    · obtain ⟨modrm, mid0, _, h0⟩ := parser_bind_eq_some h
      obtain ⟨fields, mid1, _, h1⟩ := parser_bind_eq_some h0
      exact operands_tail_op_eq h1

private theorem vexOperands_tail_op_eq {o : Op} {vvvvCode : Nat}
    {fields : Option X86.RegOp × Option Arg} {input rest : List UInt8}
    {op : X86.Decode.Operation}
    (h : ((do
        let vvvv ← X86.Decode.vexVvvv o vvvvCode
        let imm ← X86.Decode.immediate (X86.desc o).enc.imm
        let args ← X86.Decode.lift (X86.Decode.assembleVex o.form fields.1 fields.2 vvvv imm)
        if o.argsOk args then pure (X86.Decode.Operation.op o args) else X86.Decode.fail) :
        X86.Decode.Parser X86.Decode.Operation) input = some (op, rest)) :
    ∃ args, op = .op o args := by
  obtain ⟨vvvv, mid2, _, h2⟩ := parser_bind_eq_some h
  obtain ⟨imm, mid3, _, h3⟩ := parser_bind_eq_some h2
  obtain ⟨args, mid4, _, h4⟩ := parser_bind_eq_some h3
  split at h4
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h4
    exact ⟨args, h4.1.symm⟩
  · cases h4

private theorem vexOperands_op_eq {o : Op} {rex : X86.Decode.Rex} {vvvvCode : Nat}
    {opcode : UInt8} {preread : Option UInt8} {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.vexOperands o rex vvvvCode opcode preread input = some (op, rest)) :
    ∃ args, op = .op o args := by
  unfold X86.Decode.vexOperands at h
  cases hmod : (X86.desc o).enc.modrm <;> rw [hmod] at h <;> dsimp only at h
  · obtain ⟨fields, mid1, _, h1⟩ := parser_bind_eq_some h
    exact vexOperands_tail_op_eq h1
  · cases preread <;> dsimp only at h <;>
    · obtain ⟨modrm, mid0, _, h0⟩ := parser_bind_eq_some h
      obtain ⟨fields, mid1, _, h1⟩ := parser_bind_eq_some h0
      exact vexOperands_tail_op_eq h1
  · cases preread <;> dsimp only at h <;>
    · obtain ⟨modrm, mid0, _, h0⟩ := parser_bind_eq_some h
      obtain ⟨fields, mid1, _, h1⟩ := parser_bind_eq_some h0
      exact vexOperands_tail_op_eq h1

private theorem body_isDirectControlOrData {lp : X86.LegacyPrefix}
    {rexByte : Option X86.Decode.Rex} {map : X86.OpMap} {opcode : UInt8}
    {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.body lp rexByte map opcode input = some (op, rest)) :
    decodedOpDirectUnprivileged op = true := by
  unfold X86.Decode.body at h
  cases hlu : X86.Table.lookup (X86.Table.key lp (X86.Decode.Rex.bits rexByte).w map opcode 8) with
  | some o =>
    rw [hlu] at h
    obtain ⟨args, rfl⟩ := operands_op_eq h
    exact table_lookup_isDirectControlOrData hlu
  | none =>
    rw [hlu] at h
    obtain ⟨modrm, mid1, _, h1⟩ := parser_bind_eq_some h
    obtain ⟨o, mid2, hlift, h2⟩ := parser_bind_eq_some h1
    unfold X86.Decode.lift at hlift
    cases hlu2 : X86.Table.lookup
        (X86.Table.key lp (X86.Decode.Rex.bits rexByte).w map opcode (X86.Decode.modReg modrm)) with
    | none => rw [hlu2] at hlift; cases hlift
    | some o' =>
      rw [hlu2] at hlift
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hlift
      rcases hlift with ⟨rfl, _⟩
      obtain ⟨args, rfl⟩ := operands_op_eq h2
      exact table_lookup_isDirectControlOrData hlu2

private theorem vexBody_isDirectControlOrData {lp : X86.LegacyPrefix}
    {rex : X86.Decode.Rex} {vvvvCode : Nat} {map : X86.OpMap} {opcode : UInt8}
    {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.vexBody lp rex vvvvCode map opcode input = some (op, rest)) :
    decodedOpDirectUnprivileged op = true := by
  unfold X86.Decode.vexBody at h
  cases hlu : X86.Table.lookup (X86.Table.key lp rex.w map opcode 8) with
  | some o =>
    rw [hlu] at h
    obtain ⟨args, rfl⟩ := vexOperands_op_eq h
    exact table_lookup_isDirectControlOrData hlu
  | none =>
    rw [hlu] at h
    obtain ⟨modrm, mid1, _, h1⟩ := parser_bind_eq_some h
    obtain ⟨o, mid2, hlift, h2⟩ := parser_bind_eq_some h1
    unfold X86.Decode.lift at hlift
    cases hlu2 : X86.Table.lookup (X86.Table.key lp rex.w map opcode (X86.Decode.modReg modrm)) with
    | none => rw [hlu2] at hlift; cases hlift
    | some o' =>
      rw [hlu2] at hlift
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hlift
      rcases hlift with ⟨rfl, _⟩
      obtain ⟨args, rfl⟩ := vexOperands_op_eq h2
      exact table_lookup_isDirectControlOrData hlu2

private theorem opcodeStage_isDirectControlOrData {lp : X86.LegacyPrefix}
    {rexByte : Option X86.Decode.Rex} {first : UInt8}
    {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.opcodeStage lp rexByte first input = some (op, rest)) :
    decodedOpDirectUnprivileged op = true := by
  unfold X86.Decode.opcodeStage at h
  split at h
  · obtain ⟨b1, mid1, _, h1⟩ := parser_bind_eq_some h
    split at h1
    · obtain ⟨opc, mid2, _, h2⟩ := parser_bind_eq_some h1
      exact body_isDirectControlOrData h2
    · split at h1
      · obtain ⟨opc, mid2, _, h2⟩ := parser_bind_eq_some h1
        exact body_isDirectControlOrData h2
      · exact body_isDirectControlOrData h1
  · exact body_isDirectControlOrData h

private theorem rexStage_isDirectControlOrData {lp : X86.LegacyPrefix} {first : UInt8}
    {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.rexStage lp first input = some (op, rest)) :
    decodedOpDirectUnprivileged op = true := by
  unfold X86.Decode.rexStage at h
  cases hrex : X86.Decode.rex? first with
  | none => rw [hrex] at h; exact opcodeStage_isDirectControlOrData h
  | some rex =>
    rw [hrex] at h
    obtain ⟨next, mid, _, h1⟩ := parser_bind_eq_some h
    exact opcodeStage_isDirectControlOrData h1

private theorem vexStage_isDirectControlOrData {input rest : List UInt8} {op : X86.Decode.Operation}
    (h : X86.Decode.vexStage input = some (op, rest)) :
    decodedOpDirectUnprivileged op = true := by
  unfold X86.Decode.vexStage at h
  obtain ⟨b1, mid1, _, h1⟩ := parser_bind_eq_some h
  obtain ⟨b2, mid2, _, h2⟩ := parser_bind_eq_some h1
  obtain ⟨map, mid3, _, h3⟩ := parser_bind_eq_some h2
  dsimp only at h3
  split at h3
  · cases h3
  · obtain ⟨opc, mid4, _, h4⟩ := parser_bind_eq_some h3
    exact vexBody_isDirectControlOrData h4

/-- **Dynamic D20 & Unprivileged Opcode Invariant**: every instruction decoded by
`X86.Decode.decodeAt` comes from `X86.Table.lookup` and therefore satisfies
`isDirectControlOrData` (non-privileged opcode, zero indirect `jmp`/`call`). -/
theorem decodeAt_isDirectControlOrData {text : ByteArray} {offset : Nat}
    {decoded : X86.Decode.Decoded}
    (h : X86.Decode.decodeAt text offset = some decoded) :
    decodedOpDirectUnprivileged decoded.operation = true := by
  unfold X86.Decode.decodeAt at h
  by_cases hge : offset ≥ text.size
  · simp [hge] at h
  · simp only [hge, ↓reduceIte, bind, Option.bind] at h
    cases hone : X86.Decode.one (text.data.toList.drop offset) with
    | none => rw [hone] at h; cases h
    | some pair =>
      rw [hone] at h
      rcases pair with ⟨op, rest⟩
      dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold X86.Decode.one at hone
        obtain ⟨first, mid1, _, h1⟩ := parser_bind_eq_some hone
        split at h1
        · obtain ⟨next, mid2, _, h2⟩ := parser_bind_eq_some h1
          exact rexStage_isDirectControlOrData h2
        · split at h1
          · obtain ⟨next, mid2, _, h2⟩ := parser_bind_eq_some h1
            exact rexStage_isDirectControlOrData h2
          · split at h1
            · obtain ⟨next, mid2, _, h2⟩ := parser_bind_eq_some h1
              exact rexStage_isDirectControlOrData h2
            · split at h1
              · exact vexStage_isDirectControlOrData h1
              · exact rexStage_isDirectControlOrData h1
      · cases h

/-! ## 3. Exact Per-Step Read & Write Footprint Confinement -/

theorem rangeAllowed_iff_accessWithin (perm : Word → Bool) (addr : Word) (n : Nat) :
    Memory.rangeAllowed perm addr n = true ↔ accessWithin perm ⟨addr, n⟩ := by
  induction n with
  | zero =>
    simp [Memory.rangeAllowed, accessWithin]
  | succ n ih =>
    simp only [Memory.rangeAllowed, Bool.and_eq_true, ih, accessWithin]
    constructor
    · rintro ⟨hprev, hlast⟩ i hi
      by_cases hlt : i < n
      · exact hprev i hlt
      · have heq : i = n := by omega
        subst heq; exact hlast
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall n (by omega)⟩

private theorem read?_accessWithin {m : Memory} {w : Width} {addr v : Word}
    (h : m.read? w addr = .ok v) :
    accessWithin m.readable ⟨addr, w.bytes⟩ := by
  unfold Memory.read? at h
  split at h
  · rename_i hall; exact (rangeAllowed_iff_accessWithin _ _ _).mp hall
  · cases h

private theorem read128?_accessWithin {m : Memory} {addr : Word} {v : X86.Vec128}
    (h : m.read128? addr = .ok v) :
    accessWithin m.readable ⟨addr, 16⟩ := by
  unfold Memory.read128? at h
  split at h
  · rename_i hall; exact (rangeAllowed_iff_accessWithin _ _ _).mp hall
  · cases h

private theorem write?_accessWithin {m m' : Memory} {w : Width} {addr v : Word}
    (h : m.write? w addr v = .ok m') :
    accessWithin m.writable ⟨addr, w.bytes⟩ := by
  unfold Memory.write? at h
  split at h
  · rename_i hall; exact (rangeAllowed_iff_accessWithin _ _ _).mp hall
  · cases h

private theorem write128?_accessWithin {m m' : Memory} {addr : Word} {v : X86.Vec128}
    (h : m.write128? addr v = .ok m') :
    accessWithin m.writable ⟨addr, 16⟩ := by
  unfold Memory.write128? at h
  split at h
  · rename_i hall; exact (rangeAllowed_iff_accessWithin _ _ _).mp hall
  · cases h

private theorem arg_load_confined {core : Core} {w : Width} {arg : Arg} {v : Word}
    (h : arg.load core w = .ok v) :
    ∀ acc ∈ arg.accessBytes core w.bytes, accessWithin core.memory.readable acc := by
  cases arg with
  | reg _ | xmm _ | imm _ => simp [Arg.accessBytes]
  | mem addr =>
    simp only [Arg.accessBytes, List.mem_singleton]
    rintro acc rfl
    exact read?_accessWithin h

private theorem readSlots_confined (core : Core) (slots : List Slot) (args : List Arg) :
    ∀ {vals : List Word}, X86.readSlots core slots args = .ok vals →
      ∀ acc ∈ slotWidthReads core slots args, accessWithin core.memory.readable acc := by
  induction slots generalizing args with
  | nil => intro vals _ acc hmem; cases args <;> simp [slotWidthReads] at hmem
  | cons slot slots ih =>
    intro vals h acc hmem
    cases args with
    | nil => simp [slotWidthReads] at hmem
    | cons arg args =>
      unfold X86.readSlots at h
      unfold slotWidthReads at hmem
      cases hrole : slot.role
      · rw [hrole] at h hmem
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hload : arg.load core slot.width with
        | error _ => rw [hload] at h; cases h
        | ok v =>
          rw [hload] at h
          cases hrest : X86.readSlots core slots args with
          | error _ => rw [hrest] at h; cases h
          | ok vs =>
            rcases List.mem_append.mp hmem with h1 | h2
            · exact arg_load_confined hload acc h1
            · exact ih args hrest acc h2
      · rw [hrole] at h hmem
        simp only [List.nil_append] at hmem
        exact ih args h acc hmem
      · rw [hrole] at h hmem
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hload : arg.load core slot.width with
        | error _ => rw [hload] at h; cases h
        | ok v =>
          rw [hload] at h
          cases hrest : X86.readSlots core slots args with
          | error _ => rw [hrest] at h; cases h
          | ok vs =>
            rcases List.mem_append.mp hmem with h1 | h2
            · exact arg_load_confined hload acc h1
            · exact ih args hrest acc h2
      · rw [hrole] at h hmem
        simp only [List.nil_append] at hmem
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hrest : X86.readSlots core slots args with
        | error _ => rw [hrest] at h; cases h
        | ok _ => exact ih args hrest acc hmem

private theorem arg_loadVec_confined {core : Core} {slot : Slot} {arg : Arg} {v : X86.RegVal}
    (h : arg.loadVec core slot = .ok v) :
    ∀ acc ∈ arg.accessBytes core (if slot.vec then 16 else slot.width.bytes),
      accessWithin core.memory.readable acc := by
  cases arg with
  | reg _ | xmm _ | imm _ => simp [Arg.accessBytes]
  | mem addr =>
    simp only [Arg.accessBytes, List.mem_singleton]
    rintro acc rfl
    simp only [Arg.loadVec] at h
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure] at h ⊢
    · cases hr : core.memory.read? slot.width (addr.eval core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => exact read?_accessWithin hr
    · cases hr : core.memory.read128? (addr.eval core) with
      | error _ => rw [hr] at h; cases h
      | ok _ => exact read128?_accessWithin hr

private theorem readVecSlots_confined (core : Core) (slots : List Slot) (args : List Arg) :
    ∀ {vals : List X86.RegVal}, X86.readVecSlots core slots args = .ok vals →
      ∀ acc ∈ slotVecReads core slots args, accessWithin core.memory.readable acc := by
  induction slots generalizing args with
  | nil => intro vals _ acc hmem; cases args <;> simp [slotVecReads] at hmem
  | cons slot slots ih =>
    intro vals h acc hmem
    cases args with
    | nil => simp [slotVecReads] at hmem
    | cons arg args =>
      unfold X86.readVecSlots at h
      unfold slotVecReads at hmem
      cases hrole : slot.role
      · rw [hrole] at h hmem
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hload : arg.loadVec core slot with
        | error _ => rw [hload] at h; cases h
        | ok v =>
          rw [hload] at h
          cases hrest : X86.readVecSlots core slots args with
          | error _ => rw [hrest] at h; cases h
          | ok vs =>
            rcases List.mem_append.mp hmem with h1 | h2
            · exact arg_loadVec_confined hload acc h1
            · exact ih args hrest acc h2
      · rw [hrole] at h hmem
        simp only [List.nil_append] at hmem
        exact ih args h acc hmem
      · rw [hrole] at h hmem
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hload : arg.loadVec core slot with
        | error _ => rw [hload] at h; cases h
        | ok v =>
          rw [hload] at h
          cases hrest : X86.readVecSlots core slots args with
          | error _ => rw [hrest] at h; cases h
          | ok vs =>
            rcases List.mem_append.mp hmem with h1 | h2
            · exact arg_loadVec_confined hload acc h1
            · exact ih args hrest acc h2
      · rw [hrole] at h hmem
        simp only [List.nil_append] at hmem
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hrest : X86.readVecSlots core slots args with
        | error _ => rw [hrest] at h; cases h
        | ok _ => exact ih args hrest acc hmem

private theorem op_inputs_confined {o : Op} {args : List Arg} {core : Core} {vals : List Word}
    (h : o.inputs args core = .ok vals) :
    ∀ acc ∈ slotWidthReads core (X86.desc o).slots args ++ o.pops core,
      accessWithin core.memory.readable acc := by
  unfold Op.inputs at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hrs : X86.readSlots core (X86.desc o).slots args with
  | error _ => rw [hrs] at h; cases h
  | ok vs =>
    rw [hrs] at h
    intro acc hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact readSlots_confined core _ args hrs acc h1
    · unfold Op.pops at h2
      cases hst : (X86.desc o).stack <;> rw [hst] at h h2
      · simp at h2
      · simp at h2
      · simp only [List.mem_singleton] at h2
        subst h2
        cases hr : core.memory.read64? (core.readReg .rsp) with
        | error _ => rw [hr] at h; cases h
        | ok _ => exact read?_accessWithin hr

private theorem arg_store_confined {before core after : Core} {w : Width} {v : Word} {arg : Arg}
    (h : arg.store before w v core = .ok after) :
    ∀ acc ∈ arg.accessBytes before w.bytes, accessWithin core.memory.writable acc := by
  cases arg with
  | reg _ | xmm _ | imm _ => simp [Arg.accessBytes]
  | mem addr =>
    simp only [Arg.accessBytes, List.mem_singleton]
    rintro acc rfl
    simp only [Arg.store, bind, Except.bind, pure, Except.pure] at h
    cases hw : core.memory.write? w (addr.eval before) v with
    | error _ => rw [hw] at h; cases h
    | ok _ => exact write?_accessWithin hw

private theorem writeSlots_confined (before : Core) (slots : List Slot) (args : List Arg)
    (results : List Word) :
    ∀ {core after : Core}, X86.writeSlots before core slots args results = .ok after →
      ∀ acc ∈ slotWidthWrites before slots args, accessWithin core.memory.writable acc := by
  induction slots generalizing args results with
  | nil => intro core after _ acc hmem; cases args <;> simp [slotWidthWrites] at hmem
  | cons slot slots ih =>
    intro core after h acc hmem
    cases args with
    | nil => simp [slotWidthWrites] at hmem
    | cons arg args =>
      unfold X86.writeSlots at h
      unfold slotWidthWrites at hmem
      cases hrole : slot.role <;> rw [hrole] at h hmem
      case read | address =>
        simp only [List.nil_append] at hmem
        exact ih args results h acc hmem
      all_goals
        simp only [bind, Except.bind] at h
        cases hst : arg.store before slot.width (results.headD 0) core with
        | error _ => rw [hst] at h; cases h
        | ok mid =>
          rw [hst] at h
          rcases List.mem_append.mp hmem with h1 | h2
          · exact arg_store_confined hst acc h1
          · have hfp := store_framePreserved hst
            have h2' := ih args results.tail h acc h2
            intro i hi
            have := h2' i hi
            rwa [hfp.writable] at this

private theorem arg_storeVec_confined {before core after : Core} {slot : Slot}
    {v : X86.RegVal} {arg : Arg}
    (h : arg.storeVec before slot v core = .ok after) :
    ∀ acc ∈ arg.accessBytes before (if slot.vec then 16 else slot.width.bytes),
      accessWithin core.memory.writable acc := by
  cases arg with
  | reg _ | xmm _ | imm _ => simp [Arg.accessBytes]
  | mem addr =>
    simp only [Arg.accessBytes, List.mem_singleton]
    rintro acc rfl
    simp only [Arg.storeVec] at h
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure] at h ⊢
    · cases hw : core.memory.write? slot.width (addr.eval before) v.asWord with
      | error _ => rw [hw] at h; cases h
      | ok _ => exact write?_accessWithin hw
    · cases hw : core.memory.write128? (addr.eval before) v.asVec with
      | error _ => rw [hw] at h; cases h
      | ok _ => exact write128?_accessWithin hw

private theorem writeVecSlots_confined (before : Core) (slots : List Slot) (args : List Arg)
    (results : List X86.RegVal) :
    ∀ {core after : Core}, X86.writeVecSlots before core slots args results = .ok after →
      ∀ acc ∈ slotVecWrites before slots args, accessWithin core.memory.writable acc := by
  induction slots generalizing args results with
  | nil => intro core after _ acc hmem; cases args <;> simp [slotVecWrites] at hmem
  | cons slot slots ih =>
    intro core after h acc hmem
    cases args with
    | nil => simp [slotVecWrites] at hmem
    | cons arg args =>
      unfold X86.writeVecSlots at h
      unfold slotVecWrites at hmem
      cases hrole : slot.role <;> rw [hrole] at h hmem
      case read | address =>
        simp only [List.nil_append] at hmem
        exact ih args results h acc hmem
      all_goals
        simp only [bind, Except.bind] at h
        cases hst : arg.storeVec before slot (results.headD (.vec 0)) core with
        | error _ => rw [hst] at h; cases h
        | ok mid =>
          rw [hst] at h
          rcases List.mem_append.mp hmem with h1 | h2
          · exact arg_storeVec_confined hst acc h1
          · have hfp := storeVec_framePreserved hst
            have h2' := ih args results.tail h acc h2
            intro i hi
            have := h2' i hi
            rwa [hfp.writable] at this

private theorem op_stage_confined {o : Op} {core staged : Core} {out : X86.SemOut}
    (h : o.stage core out = .ok staged) :
    ∀ acc ∈ o.pushes core, accessWithin core.memory.writable acc := by
  unfold Op.stage at h
  unfold Op.pushes
  cases hst : (X86.desc o).stack <;> rw [hst] at h
  · simp
  · simp only [List.mem_singleton]
    rintro acc rfl
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hw : core.memory.write64? (core.readReg .rsp - 8) (out.results.headD 0) with
    | error _ => rw [hw] at h; cases h
    | ok _ => exact write?_accessWithin hw
  · simp

private theorem op_run_accesses_confined {o : Op} {args : List Arg} {core after : Core}
    {observed : X86.ByteEval.Flags} {out : X86.SemOut}
    (h : o.run args core observed = .ok (after, out)) :
    (∀ acc ∈ (match (X86.desc o).vecSem with
      | some _ => slotVecReads core (X86.desc o).slots args
      | none => slotWidthReads core (X86.desc o).slots args ++ o.pops core),
      accessWithin core.memory.readable acc) ∧
    (∀ acc ∈ (match (X86.desc o).vecSem with
      | some _ => slotVecWrites core (X86.desc o).slots args
      | none => o.pushes core ++ slotWidthWrites core (X86.desc o).slots args),
      accessWithin core.memory.writable acc) := by
  unfold Op.run at h
  cases hvec : (X86.desc o).vecSem with
  | some f =>
    simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
    cases hinputs : X86.readVecSlots core (X86.desc o).slots args with
    | error _ => rw [hinputs] at h; cases h
    | ok inputs =>
      rw [hinputs] at h; dsimp only at h
      cases hwrite : X86.writeVecSlots core core (X86.desc o).slots args (f inputs) with
      | error _ => rw [hwrite] at h; cases h
      | ok final =>
        exact ⟨readVecSlots_confined core _ args hinputs,
               writeVecSlots_confined core _ args _ hwrite⟩
  | none =>
    simp only [hvec, bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
    cases hinputs : o.inputs args core with
    | error _ => rw [hinputs] at h; cases h
    | ok inputs =>
      rw [hinputs] at h; dsimp only at h
      cases hsem : (X86.desc o).sem ⟨inputs, observed⟩ with
      | error _ => rw [hsem] at h; cases h
      | ok result =>
        rw [hsem] at h; dsimp only at h
        cases hstage : o.stage core result with
        | error _ => rw [hstage] at h; cases h
        | ok staged =>
          rw [hstage] at h; dsimp only at h
          cases hwrite : X86.writeSlots core staged (X86.desc o).slots args result.results with
          | error _ => rw [hwrite] at h; cases h
          | ok final =>
            refine ⟨op_inputs_confined hinputs, ?_⟩
            intro acc hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact op_stage_confined hstage acc h1
            · have hfp := stage_framePreserved hstage
              have h2' := writeSlots_confined core _ args _ hwrite acc h2
              intro i hi
              have := h2' i hi
              rwa [hfp.writable] at this

private theorem classify_op_args (o : Op) (args : List Arg) :
    (∃ d, o.mn = .call ∧ args = [.imm d]) ∨
    (∃ d, o.mn = .jmp ∧ args = [.imm d]) ∨
    (∃ c d, o.mn = .jcc c ∧ args = [.imm d]) ∨
    (o.mn = .ret ∧ args = []) ∨
    ((∀ d, o.mn = .call → args ≠ [.imm d]) ∧
     (∀ d, o.mn = .jmp → args ≠ [.imm d]) ∧
     (∀ c d, o.mn = .jcc c → args ≠ [.imm d]) ∧
     (o.mn = .ret → args ≠ [])) := by
  by_cases h1 : ∃ d, o.mn = .call ∧ args = [.imm d]
  · exact Or.inl h1
  · by_cases h2 : ∃ d, o.mn = .jmp ∧ args = [.imm d]
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : ∃ c d, o.mn = .jcc c ∧ args = [.imm d]
      · exact Or.inr (Or.inr (Or.inl h3))
      · by_cases h4 : o.mn = .ret ∧ args = []
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)))
          · intro d hmn hargs; exact h1 ⟨d, hmn, hargs⟩
          · intro d hmn hargs; exact h2 ⟨d, hmn, hargs⟩
          · intro c d hmn hargs; exact h3 ⟨c, d, hmn, hargs⟩
          · intro hmn hargs; exact h4 ⟨hmn, hargs⟩

private theorem execute_eq_linear {o : Op} {args : List Arg} {len : Nat} (s : X86.ByteEval.State)
    (h1 : ∀ d, o.mn = .call → args ≠ [.imm d])
    (h2 : ∀ d, o.mn = .jmp → args ≠ [.imm d])
    (h3 : ∀ c d, o.mn = .jcc c → args ≠ [.imm d])
    (h4 : o.mn = .ret → args ≠ []) :
    X86.ByteEval.execute ⟨.op o args, len⟩ s =
      (do
        let (core, flags) ← (o.exec args s.core s.flags).mapError X86.ByteEval.Fault.ofExec
        return { core, rip := s.rip + UInt64.ofNat len, flags }) := by
  unfold X86.ByteEval.execute
  dsimp only
  cases hmn : o.mn
  case call =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h1 _ hmn)
  case jmp =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h2 _ hmn)
  case jcc c =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h3 c _ hmn)
  case ret =>
    cases args with
    | nil => exact absurd rfl (h4 hmn)
    | cons _ _ => rfl
  all_goals rfl

private theorem decodedReads_eq_linear {o : Op} {args : List Arg} {len : Nat} (core : Core)
    (h1 : ∀ d, o.mn = .call → args ≠ [.imm d])
    (h2 : ∀ d, o.mn = .jmp → args ≠ [.imm d])
    (h3 : ∀ c d, o.mn = .jcc c → args ≠ [.imm d])
    (h4 : o.mn = .ret → args ≠ []) :
    decodedReads ⟨.op o args, len⟩ core =
      match (X86.desc o).vecSem with
      | some _ => slotVecReads core (X86.desc o).slots args
      | none => slotWidthReads core (X86.desc o).slots args ++ o.pops core := by
  unfold decodedReads
  dsimp only
  cases hmn : o.mn
  case call =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h1 _ hmn)
  case jmp =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h2 _ hmn)
  case jcc c =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h3 c _ hmn)
  case ret =>
    cases args with
    | nil => exact absurd rfl (h4 hmn)
    | cons _ _ => rfl
  all_goals rfl

private theorem decodedWrites_eq_linear {o : Op} {args : List Arg} {len : Nat} (core : Core)
    (h1 : ∀ d, o.mn = .call → args ≠ [.imm d])
    (h2 : ∀ d, o.mn = .jmp → args ≠ [.imm d])
    (h3 : ∀ c d, o.mn = .jcc c → args ≠ [.imm d])
    (h4 : o.mn = .ret → args ≠ []) :
    decodedWrites ⟨.op o args, len⟩ core =
      match (X86.desc o).vecSem with
      | some _ => slotVecWrites core (X86.desc o).slots args
      | none => o.pushes core ++ slotWidthWrites core (X86.desc o).slots args := by
  unfold decodedWrites
  dsimp only
  cases hmn : o.mn
  case call =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h1 _ hmn)
  case jmp =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h2 _ hmn)
  case jcc c =>
    cases args with
    | nil => rfl
    | cons a as =>
      cases a <;> cases as <;> try rfl
      exact absurd rfl (h3 c _ hmn)
  case ret =>
    cases args with
    | nil => exact absurd rfl (h4 hmn)
    | cons _ _ => rfl
  all_goals rfl

/-- Every read and write access in `decodedReads`/`decodedWrites` of a successful
`X86.ByteEval.execute` step lies strictly within `state.core.memory.readable` /
`state.core.memory.writable`. -/
theorem byteEval_execute_accesses_confined {decoded : X86.Decode.Decoded}
    {state next : X86.ByteEval.State}
    (h : X86.ByteEval.execute decoded state = .ok next) :
    (∀ acc ∈ decodedReads decoded state.core, accessWithin state.core.memory.readable acc) ∧
    (∀ acc ∈ decodedWrites decoded state.core, accessWithin state.core.memory.writable acc) := by
  rcases decoded with ⟨⟨o, opArgs⟩, length⟩
  rcases classify_op_args o opArgs with
    ⟨d, hmn, rfl⟩ | ⟨d, hmn, rfl⟩ | ⟨c, d, hmn, rfl⟩ | ⟨hmn, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · -- .call
    simp only [X86.ByteEval.execute, decodedReads, decodedWrites, hmn,
      bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
    cases hw : state.core.memory.write64? (state.core.readReg .rsp - 8)
        (state.rip + UInt64.ofNat length) with
    | error _ => rw [hw] at h; cases h
    | ok mem' =>
      refine ⟨by simp, ?_⟩
      simp only [List.mem_singleton]
      rintro acc rfl
      exact write?_accessWithin hw
  · -- .jmp
    simp only [decodedReads, decodedWrites, hmn]
    exact ⟨by simp, by simp⟩
  · -- .jcc
    simp only [decodedReads, decodedWrites, hmn]
    exact ⟨by simp, by simp⟩
  · -- .ret
    simp only [X86.ByteEval.execute, decodedReads, decodedWrites, hmn,
      bind, Except.bind, pure, Except.pure, Except.mapError] at h ⊢
    cases hr : state.core.memory.read64? (state.core.readReg .rsp) with
    | error _ => rw [hr] at h; cases h
    | ok _ =>
      refine ⟨?_, by simp⟩
      simp only [List.mem_singleton]
      rintro acc rfl
      exact read?_accessWithin hr
  · -- linear op
    rw [execute_eq_linear state h1 h2 h3 h4] at h
    rw [decodedReads_eq_linear state.core h1 h2 h3 h4,
        decodedWrites_eq_linear state.core h1 h2 h3 h4]
    simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
    cases hexec : o.exec opArgs state.core state.flags with
    | error _ => rw [hexec] at h; cases h
    | ok pair =>
      obtain ⟨out, hrun⟩ := X86.Stream.exec_ok hexec
      exact op_run_accesses_confined hrun

/-! ## 4. Semantic Read Non-Interference for `X86.ByteEval` -/

private structure CoreAgreeOn (pred : Word → Bool) (c₁ c₂ : Core) : Prop where
  regs : c₁.registers = c₂.registers
  xmms : c₁.xmms = c₂.xmms
  mem  : MemAgreeOn pred c₁.memory c₂.memory

private theorem memAgreeOn_writeLittle {pred : Word → Bool} {m₁ m₂ : Memory}
    (h : MemAgreeOn pred m₁ m₂) (addr val : Word) (n : Nat) :
    MemAgreeOn pred (m₁.writeLittle addr val n) (m₂.writeLittle addr val n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih.readable, ih.writable, ?_⟩
    intro a ha
    simp only [Memory.writeLittle, Memory.writeByte]
    split
    · rfl
    · exact ih.bytes_eq a ha

private theorem memAgreeOn_read? {m₁ m₂ : Memory}
    (h : MemAgreeOn m₁.readable m₁ m₂) (w : Width) (addr : Word) :
    m₁.read? w addr = m₂.read? w addr := by
  unfold Memory.read?
  rw [← h.readable]
  split
  · rename_i hall
    congr 1
    apply X86.Memory.readLittle_congr
    intro i hi
    exact h.bytes_eq _ ((rangeAllowed_iff_accessWithin _ _ _).mp hall i hi)
  · rfl

private theorem memAgreeOn_read128? {m₁ m₂ : Memory}
    (h : MemAgreeOn m₁.readable m₁ m₂) (addr : Word) :
    m₁.read128? addr = m₂.read128? addr := by
  unfold Memory.read128?
  rw [← h.readable]
  split
  · rename_i hall
    have haw : ∀ i < 16, m₁.readable (addr + UInt64.ofNat i) = true :=
      (rangeAllowed_iff_accessWithin _ _ _).mp hall
    congr 1
    unfold Memory.read128 Memory.read64 Memory.read
    congr 1
    · apply X86.Memory.readLittle_congr
      intro i hi
      exact h.bytes_eq _ (haw i (by simp [Width.bytes] at hi; omega))
    · apply X86.Memory.readLittle_congr
      intro i hi
      have haddr : addr + 8 + UInt64.ofNat i = addr + UInt64.ofNat (8 + i) := by
        rw [UInt64.add_assoc]; congr 1
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        simp only [Width.bytes] at hi
        change (8 + i % UInt64.size) % UInt64.size = (8 + i) % UInt64.size
        simp only [UInt64.size]; omega
      rw [haddr]
      exact h.bytes_eq _ (haw (8 + i) (by simp [Width.bytes] at hi; omega))
  · rfl

private theorem memAgreeOn_write? {pred : Word → Bool} {m₁ m₂ : Memory}
    (h : MemAgreeOn pred m₁ m₂) (w : Width) (addr val : Word) :
    (∃ f, m₁.write? w addr val = .error f ∧ m₂.write? w addr val = .error f) ∨
    (∃ m₁' m₂', m₁.write? w addr val = .ok m₁' ∧ m₂.write? w addr val = .ok m₂' ∧
      MemAgreeOn pred m₁' m₂') := by
  unfold Memory.write?
  rw [← h.writable]
  split
  · exact Or.inr ⟨_, _, rfl, rfl, memAgreeOn_writeLittle h addr val w.bytes⟩
  · exact Or.inl ⟨_, rfl, rfl⟩

private theorem memAgreeOn_write128? {pred : Word → Bool} {m₁ m₂ : Memory}
    (h : MemAgreeOn pred m₁ m₂) (addr : Word) (val : X86.Vec128) :
    (∃ f, m₁.write128? addr val = .error f ∧ m₂.write128? addr val = .error f) ∨
    (∃ m₁' m₂', m₁.write128? addr val = .ok m₁' ∧ m₂.write128? addr val = .ok m₂' ∧
      MemAgreeOn pred m₁' m₂') := by
  unfold Memory.write128?
  rw [← h.writable]
  split
  · refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
    unfold Memory.write128 Memory.write64 Memory.write
    exact memAgreeOn_writeLittle (memAgreeOn_writeLittle h addr val.lo Width.w64.bytes)
      (addr + 8) val.hi Width.w64.bytes
  · exact Or.inl ⟨_, rfl, rfl⟩

private theorem memAddr_eval_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (addr : X86.MemAddr) :
    addr.eval c₁ = addr.eval c₂ := by
  simp [X86.MemAddr.eval, Core.readReg, hregs]

private theorem arg_load_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (w : Width) (arg : Arg) :
    arg.load c₁ w = arg.load c₂ w := by
  cases arg with
  | reg r => simp [Arg.load, Core.readReg, h.regs]
  | xmm _ => rfl
  | imm _ => rfl
  | mem addr =>
    simp only [Arg.load, memAddr_eval_congr h.regs addr]
    exact memAgreeOn_read? h.mem w (addr.eval c₂)

private theorem readSlots_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (slots : List Slot) (args : List Arg) :
    X86.readSlots c₁ slots args = X86.readSlots c₂ slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons slot slots ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      unfold X86.readSlots
      cases slot.role
      · simp only [arg_load_agreeOn h, ih args]
      · exact ih args
      · simp only [arg_load_agreeOn h, ih args]
      · have haddr : arg.address c₁ = arg.address c₂ := by
          cases arg <;> simp [Arg.address, Core.readReg, h.regs, memAddr_eval_congr h.regs]
        simp only [haddr, ih args]

private theorem arg_loadVec_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (slot : Slot) (arg : Arg) :
    arg.loadVec c₁ slot = arg.loadVec c₂ slot := by
  cases arg with
  | reg r => simp [Arg.loadVec, Core.readReg, h.regs]
  | xmm x => simp [Arg.loadVec, Core.readXmm, h.xmms]
  | imm _ => rfl
  | mem addr =>
    simp only [Arg.loadVec, memAddr_eval_congr h.regs addr]
    split
    · simp only [memAgreeOn_read128? h.mem]
    · simp only [memAgreeOn_read? h.mem]

private theorem readVecSlots_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (slots : List Slot) (args : List Arg) :
    X86.readVecSlots c₁ slots args = X86.readVecSlots c₂ slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons slot slots ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      unfold X86.readVecSlots
      cases slot.role
      · simp only [arg_loadVec_agreeOn h, ih args]
      · exact ih args
      · simp only [arg_loadVec_agreeOn h, ih args]
      · have haddr : arg.address c₁ = arg.address c₂ := by
          cases arg <;> simp [Arg.address, Core.readReg, h.regs, memAddr_eval_congr h.regs]
        simp only [haddr, ih args]

private theorem op_inputs_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (o : Op) (args : List Arg) :
    o.inputs args c₁ = o.inputs args c₂ := by
  unfold Op.inputs
  have hri : X86.readImplicits c₁ (X86.desc o).implicit =
      X86.readImplicits c₂ (X86.desc o).implicit := by
    simp [X86.readImplicits, Core.readReg, h.regs]
  have hrsp : c₁.readReg .rsp = c₂.readReg .rsp := by simp [Core.readReg, h.regs]
  rw [readSlots_agreeOn h, hri]
  cases (X86.desc o).stack
  · rfl
  · rfl
  · simp only [hrsp, Memory.read64?, memAgreeOn_read? h.mem]

private theorem core_writeReg_agreeOn {pred : Word → Bool} {c₁ c₂ : Core}
    (h : CoreAgreeOn pred c₁ c₂) (w : Width) (r : GPR) (v : Word) :
    CoreAgreeOn pred (c₁.writeReg w r v) (c₂.writeReg w r v) := by
  cases w <;> exact ⟨by simp [Core.writeReg, Core.setReg, Core.readReg, h.regs],
    by simp [Core.writeReg, Core.setReg, h.xmms],
    by simpa [Core.writeReg, Core.setReg] using h.mem⟩

private theorem arg_store_agreeOn {pred : Word → Bool} {b₁ b₂ c₁ c₂ : Core}
    (hb : b₁.registers = b₂.registers) (h : CoreAgreeOn pred c₁ c₂)
    (w : Width) (v : Word) (arg : Arg) :
    (∃ f, arg.store b₁ w v c₁ = .error f ∧ arg.store b₂ w v c₂ = .error f) ∨
    (∃ c₁' c₂', arg.store b₁ w v c₁ = .ok c₁' ∧ arg.store b₂ w v c₂ = .ok c₂' ∧
      CoreAgreeOn pred c₁' c₂') := by
  cases arg with
  | reg r => exact Or.inr ⟨_, _, rfl, rfl, core_writeReg_agreeOn h w r v⟩
  | xmm _ => exact Or.inr ⟨_, _, rfl, rfl, h⟩
  | imm _ => exact Or.inr ⟨_, _, rfl, rfl, h⟩
  | mem addr =>
    simp only [Arg.store, memAddr_eval_congr hb addr, bind, Except.bind, pure, Except.pure]
    rcases memAgreeOn_write? h.mem w (addr.eval b₂) v with ⟨f, h1, h2⟩ | ⟨m₁', m₂', h1, h2, hm⟩
    · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨{ c₁ with memory := m₁' }, { c₂ with memory := m₂' },
        by rw [h1], by rw [h2], ⟨h.regs, h.xmms, hm⟩⟩

private theorem writeSlots_agreeOn {pred : Word → Bool} {b₁ b₂ : Core}
    (hb : b₁.registers = b₂.registers) (slots : List Slot) (args : List Arg) (results : List Word) :
    ∀ {c₁ c₂ : Core}, CoreAgreeOn pred c₁ c₂ →
      (∃ f, X86.writeSlots b₁ c₁ slots args results = .error f ∧
            X86.writeSlots b₂ c₂ slots args results = .error f) ∨
      (∃ c₁' c₂', X86.writeSlots b₁ c₁ slots args results = .ok c₁' ∧
                  X86.writeSlots b₂ c₂ slots args results = .ok c₂' ∧
                  CoreAgreeOn pred c₁' c₂') := by
  induction slots generalizing args results with
  | nil =>
    intro c₁ c₂ h
    cases args <;> exact Or.inr ⟨c₁, c₂, rfl, rfl, h⟩
  | cons slot slots ih =>
    intro c₁ c₂ h
    cases args with
    | nil => exact Or.inr ⟨c₁, c₂, rfl, rfl, h⟩
    | cons arg args =>
      unfold X86.writeSlots
      cases slot.role
      · exact ih args results h
      · simp only [bind, Except.bind]
        rcases arg_store_agreeOn hb h slot.width (results.headD 0) arg with
          ⟨f, h1, h2⟩ | ⟨m₁, m₂, h1, h2, hm⟩
        · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
        · rw [h1, h2]; exact ih args results.tail hm
      · simp only [bind, Except.bind]
        rcases arg_store_agreeOn hb h slot.width (results.headD 0) arg with
          ⟨f, h1, h2⟩ | ⟨m₁, m₂, h1, h2, hm⟩
        · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
        · rw [h1, h2]; exact ih args results.tail hm
      · exact ih args results h

private theorem arg_storeVec_agreeOn {pred : Word → Bool} {b₁ b₂ c₁ c₂ : Core}
    (hb : b₁.registers = b₂.registers) (h : CoreAgreeOn pred c₁ c₂)
    (slot : Slot) (v : X86.RegVal) (arg : Arg) :
    (∃ f, arg.storeVec b₁ slot v c₁ = .error f ∧ arg.storeVec b₂ slot v c₂ = .error f) ∨
    (∃ c₁' c₂', arg.storeVec b₁ slot v c₁ = .ok c₁' ∧ arg.storeVec b₂ slot v c₂ = .ok c₂' ∧
      CoreAgreeOn pred c₁' c₂') := by
  cases arg with
  | xmm x =>
    exact Or.inr ⟨_, _, rfl, rfl, ⟨h.regs, by simp [Core.setXmm, h.xmms], h.mem⟩⟩
  | reg r => exact Or.inr ⟨_, _, rfl, rfl, core_writeReg_agreeOn h slot.width r v.asWord⟩
  | imm _ => exact Or.inr ⟨_, _, rfl, rfl, h⟩
  | mem addr =>
    simp only [Arg.storeVec, memAddr_eval_congr hb addr]
    split
    · simp only [bind, Except.bind, pure, Except.pure]
      rcases memAgreeOn_write128? h.mem (addr.eval b₂) v.asVec with
        ⟨f, h1, h2⟩ | ⟨m₁', m₂', h1, h2, hm⟩
      · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨{ c₁ with memory := m₁' }, { c₂ with memory := m₂' },
          by rw [h1], by rw [h2], ⟨h.regs, h.xmms, hm⟩⟩
    · simp only [bind, Except.bind, pure, Except.pure]
      rcases memAgreeOn_write? h.mem slot.width (addr.eval b₂) v.asWord with
        ⟨f, h1, h2⟩ | ⟨m₁', m₂', h1, h2, hm⟩
      · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨{ c₁ with memory := m₁' }, { c₂ with memory := m₂' },
          by rw [h1], by rw [h2], ⟨h.regs, h.xmms, hm⟩⟩

private theorem writeVecSlots_agreeOn {pred : Word → Bool} {b₁ b₂ : Core}
    (hb : b₁.registers = b₂.registers) (slots : List Slot) (args : List Arg)
    (results : List X86.RegVal) :
    ∀ {c₁ c₂ : Core}, CoreAgreeOn pred c₁ c₂ →
      (∃ f, X86.writeVecSlots b₁ c₁ slots args results = .error f ∧
            X86.writeVecSlots b₂ c₂ slots args results = .error f) ∨
      (∃ c₁' c₂', X86.writeVecSlots b₁ c₁ slots args results = .ok c₁' ∧
                  X86.writeVecSlots b₂ c₂ slots args results = .ok c₂' ∧
                  CoreAgreeOn pred c₁' c₂') := by
  induction slots generalizing args results with
  | nil =>
    intro c₁ c₂ h
    cases args <;> exact Or.inr ⟨c₁, c₂, rfl, rfl, h⟩
  | cons slot slots ih =>
    intro c₁ c₂ h
    cases args with
    | nil => exact Or.inr ⟨c₁, c₂, rfl, rfl, h⟩
    | cons arg args =>
      unfold X86.writeVecSlots
      cases slot.role
      · exact ih args results h
      · simp only [bind, Except.bind]
        rcases arg_storeVec_agreeOn hb h slot (results.headD (.vec 0)) arg with
          ⟨f, h1, h2⟩ | ⟨m₁, m₂, h1, h2, hm⟩
        · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
        · rw [h1, h2]; exact ih args results.tail hm
      · simp only [bind, Except.bind]
        rcases arg_storeVec_agreeOn hb h slot (results.headD (.vec 0)) arg with
          ⟨f, h1, h2⟩ | ⟨m₁, m₂, h1, h2, hm⟩
        · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
        · rw [h1, h2]; exact ih args results.tail hm
      · exact ih args results h

private theorem writeImplicits_agreeOn {pred : Word → Bool}
    (implicits : List Implicit) (results : List Word) :
    ∀ {c₁ c₂ : Core}, CoreAgreeOn pred c₁ c₂ →
      CoreAgreeOn pred (X86.writeImplicits c₁ implicits results)
        (X86.writeImplicits c₂ implicits results) := by
  induction implicits generalizing results with
  | nil =>
    intro c₁ c₂ h
    cases results <;> exact h
  | cons imp imps ih =>
    intro c₁ c₂ h
    unfold X86.writeImplicits
    split
    · exact ih results.tail (core_writeReg_agreeOn h imp.width imp.reg (results.headD 0))
    · exact ih results h

private theorem op_stage_agreeOn {pred : Word → Bool} {c₁ c₂ : Core}
    (h : CoreAgreeOn pred c₁ c₂) (o : Op) (out : X86.SemOut) :
    (∃ f, o.stage c₁ out = .error f ∧ o.stage c₂ out = .error f) ∨
    (∃ c₁' c₂', o.stage c₁ out = .ok c₁' ∧ o.stage c₂ out = .ok c₂' ∧
      CoreAgreeOn pred c₁' c₂') := by
  unfold Op.stage
  have hrsp : c₁.readReg .rsp = c₂.readReg .rsp := by simp [Core.readReg, h.regs]
  cases (X86.desc o).stack
  · exact Or.inr ⟨c₁, c₂, rfl, rfl, h⟩
  · simp only [bind, Except.bind, pure, Except.pure, hrsp]
    rcases memAgreeOn_write? h.mem .w64 (c₂.readReg .rsp - 8) (out.results.headD 0) with
      ⟨f, h1, h2⟩ | ⟨m₁', m₂', h1, h2, hm⟩
    · exact Or.inl ⟨f, by rw [Memory.write64?, h1], by rw [Memory.write64?, h2]⟩
    · exact Or.inr ⟨{ c₁.setReg .rsp (c₂.readReg .rsp - 8) with memory := m₁' },
        { c₂.setReg .rsp (c₂.readReg .rsp - 8) with memory := m₂' },
        by rw [Memory.write64?, h1], by rw [Memory.write64?, h2],
        ⟨by simp [Core.setReg, h.regs], h.xmms, hm⟩⟩
  · exact Or.inr ⟨_, _, rfl, rfl, ⟨by simp [Core.setReg, hrsp, h.regs], h.xmms, h.mem⟩⟩

private theorem op_run_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (o : Op) (args : List Arg)
    (obs : X86.ByteEval.Flags) :
    (∃ f, o.run args c₁ obs = .error f ∧ o.run args c₂ obs = .error f) ∨
    (∃ c₁' c₂' out, o.run args c₁ obs = .ok (c₁', out) ∧ o.run args c₂ obs = .ok (c₂', out) ∧
      CoreAgreeOn c₁.memory.readable c₁' c₂') := by
  unfold Op.run
  cases (X86.desc o).vecSem with
  | some f =>
    simp only [bind, Except.bind, pure, Except.pure]
    rw [readVecSlots_agreeOn h]
    cases hrv : X86.readVecSlots c₂ (X86.desc o).slots args with
    | error err => exact Or.inl ⟨.memory err, rfl, rfl⟩
    | ok inputs =>
      simp only [Except.mapError]
      rcases writeVecSlots_agreeOn h.regs (X86.desc o).slots args (f inputs) h with
        ⟨err, h1, h2⟩ | ⟨f₁, f₂, h1, h2, hf⟩
      · exact Or.inl ⟨.memory err, by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨f₁, f₂, { results := [] }, by rw [h1], by rw [h2], hf⟩
  | none =>
    simp only [bind, Except.bind, pure, Except.pure]
    rw [op_inputs_agreeOn h]
    cases hinp : o.inputs args c₂ with
    | error err => exact Or.inl ⟨.memory err, rfl, rfl⟩
    | ok inputs =>
      simp only [Except.mapError]
      cases hsem : (X86.desc o).sem ⟨inputs, obs⟩ with
      | error err => exact Or.inl ⟨.semantic err, rfl, rfl⟩
      | ok out =>
        dsimp only
        rcases op_stage_agreeOn h o out with ⟨err, h1, h2⟩ | ⟨st₁, st₂, h1, h2, hst⟩
        · exact Or.inl ⟨.memory err, by rw [h1], by rw [h2]⟩
        · rw [h1, h2]; dsimp only
          rcases writeSlots_agreeOn h.regs (X86.desc o).slots args out.results hst with
            ⟨err, hw1, hw2⟩ | ⟨fn₁, fn₂, hw1, hw2, hfn⟩
          · exact Or.inl ⟨.memory err, by rw [hw1], by rw [hw2]⟩
          · exact Or.inr ⟨_, _, out, by rw [hw1], by rw [hw2],
              writeImplicits_agreeOn (X86.desc o).implicit out.implicit hfn⟩

private theorem op_exec_agreeOn {c₁ c₂ : Core}
    (h : CoreAgreeOn c₁.memory.readable c₁ c₂) (o : Op) (args : List Arg)
    (flags : X86.ByteEval.Flags) :
    (∃ f, o.exec args c₁ flags = .error f ∧ o.exec args c₂ flags = .error f) ∨
    (∃ c₁' c₂' flags', o.exec args c₁ flags = .ok (c₁', flags') ∧
      o.exec args c₂ flags = .ok (c₂', flags') ∧
      CoreAgreeOn c₁.memory.readable c₁' c₂') := by
  unfold Op.exec
  simp only [bind, Except.bind, pure, Except.pure]
  rcases op_run_agreeOn h o args (flags.restrict (X86.desc o).flagsIn) with
    ⟨f, h1, h2⟩ | ⟨c₁', c₂', out, h1, h2, hc⟩
  · exact Or.inl ⟨f, by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨c₁', c₂', flags.merge (X86.desc o).flagsOut out.flags,
      by rw [h1], by rw [h2], hc⟩

/-- **Single-Step Read Non-Interference (`byteEval_execute_agreeOn`)**:
Two states agreeing on registers, XMMs, RIP, flags, permissions, and every byte
where `readable = true` either fail with the exact same `Fault` or transition
to states still agreeing on all architectural state and every `readable` byte. -/
theorem byteEval_execute_agreeOn {decoded : X86.Decode.Decoded}
    {s₁ s₂ : X86.ByteEval.State}
    (h : StateAgreeOn s₁.core.memory.readable s₁ s₂) :
    (∃ f, X86.ByteEval.execute decoded s₁ = .error f ∧
          X86.ByteEval.execute decoded s₂ = .error f) ∨
    (∃ n₁ n₂, X86.ByteEval.execute decoded s₁ = .ok n₁ ∧
              X86.ByteEval.execute decoded s₂ = .ok n₂ ∧
              StateAgreeOn s₁.core.memory.readable n₁ n₂) := by
  have hc : CoreAgreeOn s₁.core.memory.readable s₁.core s₂.core := ⟨h.regs, h.xmms, h.mem⟩
  have hrsp : s₁.core.readReg .rsp = s₂.core.readReg .rsp := by simp [Core.readReg, h.regs]
  rcases decoded with ⟨⟨o, opArgs⟩, length⟩
  rcases classify_op_args o opArgs with
    ⟨d, hmn, rfl⟩ | ⟨d, hmn, rfl⟩ | ⟨c, d, hmn, rfl⟩ | ⟨hmn, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · -- .call
    simp only [X86.ByteEval.execute, hmn, h.rip, h.flags, hrsp,
      bind, Except.bind, pure, Except.pure, Except.mapError]
    rcases memAgreeOn_write? h.mem .w64 (s₂.core.readReg .rsp - 8)
        (s₂.rip + UInt64.ofNat length) with ⟨f, hw1, hw2⟩ | ⟨m₁', m₂', hw1, hw2, hm⟩
    · exact Or.inl ⟨.memory f, by rw [Memory.write64?, hw1], by rw [Memory.write64?, hw2]⟩
    · exact Or.inr
        ⟨{ s₁ with
           core := { s₁.core.setReg .rsp (s₂.core.readReg .rsp - 8) with memory := m₁' }
           rip := s₂.rip + UInt64.ofNat length + d },
         { s₂ with
           core := { s₂.core.setReg .rsp (s₂.core.readReg .rsp - 8) with memory := m₂' }
           rip := s₂.rip + UInt64.ofNat length + d },
         by rw [Memory.write64?, hw1]; simp [h.flags],
         by rw [Memory.write64?, hw2],
         ⟨rfl, h.flags, by simp [Core.setReg, h.regs], h.xmms, hm⟩⟩
  · -- .jmp
    simp only [X86.ByteEval.execute, hmn, h.rip, h.flags, pure, Except.pure]
    exact Or.inr ⟨{ s₁ with rip := s₂.rip + UInt64.ofNat length + d },
      { s₂ with rip := s₂.rip + UInt64.ofNat length + d },
      by simp [h.flags], rfl, ⟨rfl, h.flags, h.regs, h.xmms, h.mem⟩⟩
  · -- .jcc
    simp only [X86.ByteEval.execute, hmn, h.rip, h.flags,
      bind, Except.bind, pure, Except.pure, Except.mapError]
    cases hsem : (X86.desc o).sem ⟨[d], s₂.flags.restrict (X86.desc o).flagsIn⟩ with
    | error err => exact Or.inl ⟨X86.ByteEval.Fault.ofExec (.semantic err), rfl, rfl⟩
    | ok out =>
      exact Or.inr
        ⟨{ s₁ with rip := if out.taken == some true then s₂.rip + UInt64.ofNat length + d else s₂.rip + UInt64.ofNat length },
         { s₂ with rip := if out.taken == some true then s₂.rip + UInt64.ofNat length + d else s₂.rip + UInt64.ofNat length },
         by simp [h.flags], rfl, ⟨rfl, h.flags, h.regs, h.xmms, h.mem⟩⟩
  · -- .ret
    simp only [X86.ByteEval.execute, hmn, h.flags, hrsp,
      bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [Memory.read64?, Memory.read64?, memAgreeOn_read? h.mem]
    cases s₂.core.memory.read? .w64 (s₂.core.readReg .rsp) with
    | error err => exact Or.inl ⟨.memory err, rfl, rfl⟩
    | ok target =>
      exact Or.inr
        ⟨{ s₁ with core := s₁.core.setReg .rsp (s₂.core.readReg .rsp + 8), rip := target },
         { s₂ with core := s₂.core.setReg .rsp (s₂.core.readReg .rsp + 8), rip := target },
         by simp [h.flags], rfl,
         ⟨rfl, h.flags, by simp [Core.setReg, h.regs], h.xmms, h.mem⟩⟩
  · -- linear op
    rw [execute_eq_linear s₁ h1 h2 h3 h4, execute_eq_linear s₂ h1 h2 h3 h4]
    simp only [h.rip, h.flags, bind, Except.bind, pure, Except.pure, Except.mapError]
    rcases op_exec_agreeOn hc o opArgs s₂.flags with
      ⟨f, he1, he2⟩ | ⟨c₁', c₂', fl', he1, he2, hc'⟩
    · exact Or.inl ⟨X86.ByteEval.Fault.ofExec f, by rw [he1], by rw [he2]⟩
    · exact Or.inr
        ⟨{ core := c₁', rip := s₂.rip + UInt64.ofNat length, flags := fl' },
         { core := c₂', rip := s₂.rip + UInt64.ofNat length, flags := fl' },
         by rw [he1], by rw [he2], ⟨rfl, rfl, hc'.regs, hc'.xmms, hc'.mem⟩⟩

private theorem slotWidthReads_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (slots : List Slot) (args : List Arg) :
    slotWidthReads c₁ slots args = slotWidthReads c₂ slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons slot slots ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      unfold slotWidthReads
      have hacc : ∀ n, arg.accessBytes c₁ n = arg.accessBytes c₂ n := by
        intro n; cases arg <;> simp [Arg.accessBytes, memAddr_eval_congr hregs]
      cases slot.role <;> simp [hacc, ih args]

private theorem slotWidthWrites_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (slots : List Slot) (args : List Arg) :
    slotWidthWrites c₁ slots args = slotWidthWrites c₂ slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons slot slots ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      unfold slotWidthWrites
      have hacc : ∀ n, arg.accessBytes c₁ n = arg.accessBytes c₂ n := by
        intro n; cases arg <;> simp [Arg.accessBytes, memAddr_eval_congr hregs]
      cases slot.role <;> simp [hacc, ih args]

private theorem slotVecReads_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (slots : List Slot) (args : List Arg) :
    slotVecReads c₁ slots args = slotVecReads c₂ slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons slot slots ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      unfold slotVecReads
      have hacc : ∀ n, arg.accessBytes c₁ n = arg.accessBytes c₂ n := by
        intro n; cases arg <;> simp [Arg.accessBytes, memAddr_eval_congr hregs]
      cases slot.role <;> simp [hacc, ih args]

private theorem slotVecWrites_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (slots : List Slot) (args : List Arg) :
    slotVecWrites c₁ slots args = slotVecWrites c₂ slots args := by
  induction slots generalizing args with
  | nil => cases args <;> rfl
  | cons slot slots ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      unfold slotVecWrites
      have hacc : ∀ n, arg.accessBytes c₁ n = arg.accessBytes c₂ n := by
        intro n; cases arg <;> simp [Arg.accessBytes, memAddr_eval_congr hregs]
      cases slot.role <;> simp [hacc, ih args]

private theorem decodedReads_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (decoded : X86.Decode.Decoded) :
    decodedReads decoded c₁ = decodedReads decoded c₂ := by
  rcases decoded with ⟨⟨o, args⟩, len⟩
  have hrsp : c₁.readReg .rsp = c₂.readReg .rsp := by simp [Core.readReg, hregs]
  have hpops : o.pops c₁ = o.pops c₂ := by unfold Op.pops; cases (X86.desc o).stack <;> simp [hrsp]
  rcases classify_op_args o args with
    ⟨d, hmn, rfl⟩ | ⟨d, hmn, rfl⟩ | ⟨c, d, hmn, rfl⟩ | ⟨hmn, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · simp [decodedReads, hmn]
  · simp [decodedReads, hmn]
  · simp [decodedReads, hmn]
  · simp [decodedReads, hmn, hrsp]
  · rw [decodedReads_eq_linear c₁ h1 h2 h3 h4, decodedReads_eq_linear c₂ h1 h2 h3 h4]
    cases (X86.desc o).vecSem
    · simp [slotWidthReads_congr hregs, hpops]
    · simp [slotVecReads_congr hregs]

private theorem decodedWrites_congr {c₁ c₂ : Core} (hregs : c₁.registers = c₂.registers)
    (decoded : X86.Decode.Decoded) :
    decodedWrites decoded c₁ = decodedWrites decoded c₂ := by
  rcases decoded with ⟨⟨o, args⟩, len⟩
  have hrsp : c₁.readReg .rsp = c₂.readReg .rsp := by simp [Core.readReg, hregs]
  have hpush : o.pushes c₁ = o.pushes c₂ := by
    unfold Op.pushes; cases (X86.desc o).stack <;> simp [hrsp]
  rcases classify_op_args o args with
    ⟨d, hmn, rfl⟩ | ⟨d, hmn, rfl⟩ | ⟨c, d, hmn, rfl⟩ | ⟨hmn, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · simp [decodedWrites, hmn, hrsp]
  · simp [decodedWrites, hmn]
  · simp [decodedWrites, hmn]
  · simp [decodedWrites, hmn]
  · rw [decodedWrites_eq_linear c₁ h1 h2 h3 h4, decodedWrites_eq_linear c₂ h1 h2 h3 h4]
    cases (X86.desc o).vecSem
    · simp [slotWidthWrites_congr hregs, hpush]
    · simp [slotVecWrites_congr hregs]

/-! ## 5. Fuel-Metered Confinement, Non-Interference & Deterministic Termination -/

/-- **Unconditional Fuel-Metered Read+Write Confinement**:
For any `UpperCanonicalOk R` (`text.size = R.textSize`) and any initial state
whose memory permissions are `(R.allowedRead, R.mapped)`, `runFuelBound`
satisfies strict `RwConfined R`, `FramePreserved`, zero out-of-region writes,
and exact fuel accounting across **every** outcome (`.ok`, `.fuel`, `.heap`,
`.stack`, `.cancelled`). -/
theorem runFuelBound_rw_confined {text : ByteArray} {R : SipRegion}
    (hR : UpperCanonicalOk R) (htext : text.size = R.textSize)
    (stop : Word) (cancelAt : Nat → Bool)
    (steps fuel stepIdx : Nat) (state : X86.ByteEval.State)
    (hpermR : state.core.memory.readable = R.allowedRead)
    (hpermW : state.core.memory.writable = R.mapped) :
    let res := runFuelBound text R stop cancelAt steps fuel stepIdx state
    RwConfined R res.trace ∧
    FramePreserved state.core.memory res.final.core.memory ∧
    (∀ addr, R.mapped addr = false → res.final.core.memory.bytes addr = state.core.memory.bytes addr) ∧
    res.stepsExecuted = stepIdx + res.trace.length ∧
    res.meteredEdges + res.fuelRemaining = fuel := by
  induction steps generalizing fuel stepIdx state with
  | zero =>
    simp only [runFuelBound, RwConfined, List.not_mem_nil, false_implies, implies_true,
      FramePreserved.refl, List.length_nil, Nat.add_zero, Nat.zero_add, true_and]
  | succ steps ih =>
    dsimp only [runFuelBound]
    by_cases hstop : (state.rip == stop) = true
    · simp only [hstop, ↓reduceIte, RwConfined, List.not_mem_nil, false_implies, implies_true,
        FramePreserved.refl, List.length_nil, Nat.add_zero, Nat.zero_add, true_and]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      by_cases hcancel : cancelAt stepIdx = true
      · simp only [hcancel, ↓reduceIte, RwConfined, List.not_mem_nil, false_implies, implies_true,
          FramePreserved.refl, List.length_nil, Nat.add_zero, Nat.zero_add, true_and]
      · simp only [hcancel, Bool.false_eq_true, ↓reduceIte]
        cases hdec : X86.Decode.decodeAt text (state.rip - R.driver.base).toNat with
        | none =>
          simp only [RwConfined, List.not_mem_nil, false_implies, implies_true,
            FramePreserved.refl, List.length_nil, Nat.add_zero, Nat.zero_add, true_and]
        | some decoded =>
          dsimp only
          cases hexec : X86.ByteEval.execute decoded state with
          | error f =>
            simp only [RwConfined, List.not_mem_nil, false_implies, implies_true,
              FramePreserved.refl, List.length_nil, Nat.add_zero, Nat.zero_add, true_and]
          | ok next =>
            dsimp only
            have hstep : X86.ByteEval.step text R.driver.base state = .ok next := by
              unfold X86.ByteEval.step; dsimp only; rw [hdec]; exact hexec
            have hbase64 : R.driver.base.toNat + text.size ≤ 2 ^ 64 := by
              rw [htext]; exact hR.textNoWrap
            have hripText : R.inText state.rip = true := by
              have h := step_rip_inText R.driver hbase64 hstep
              simpa [SipRegion.inText, htext] using h
            have hripUpper : isUpperCanonical state.rip = true :=
              ((upperCanonicalOk_high16_ones hR).1 state.rip
                (by simp [SipRegion.allowedRead, hripText])).1
            have hopSafe : decodedOpDirectUnprivileged decoded.operation = true :=
              decodeAt_isDirectControlOrData hdec
            have hacc := byteEval_execute_accesses_confined hexec
            have hfp : FramePreserved state.core.memory next.core.memory :=
              byteEval_execute_framePreserved hexec
            have hrecConf : StepRwConfined R
                ⟨state.rip, decoded, decodedReads decoded state.core,
                  decodedWrites decoded state.core, state.core.memory, next.core.memory⟩ :=
              { ripInText := hripText
                ripUpper := hripUpper
                opSafe := hopSafe
                readsConfined := by rw [← hpermR]; exact hacc.1
                writesConfined := by rw [← hpermW]; exact hacc.2
                frame := hfp
                permReadable := hpermR
                permWritable := hpermW }
            have hnextR : next.core.memory.readable = R.allowedRead := hfp.readable.trans hpermR
            have hnextW : next.core.memory.writable = R.mapped := hfp.writable.trans hpermW
            by_cases hnextStop : (next.rip == stop) = true
            · simp only [hnextStop, ↓reduceIte]
              refine ⟨fun r hr => by
                simp only [List.mem_singleton] at hr; subst hr; exact hrecConf,
                hfp, fun addr hunm => hfp.unwritable addr (hpermW ▸ hunm),
                by simp, by omega⟩
            · simp only [hnextStop, Bool.false_eq_true, ↓reduceIte]
              by_cases hmet : isMeteredEdge R.driver.base decoded state.rip next.rip = true
              · simp only [hmet, ↓reduceIte]
                cases fuel with
                | zero =>
                  simp only [RwConfined, List.not_mem_nil, false_implies, implies_true,
                    FramePreserved.refl, List.length_nil, Nat.add_zero, true_and]
                | succ fuel' =>
                  have hih := ih fuel' (stepIdx + 1) next hnextR hnextW
                  rcases hih with ⟨hrw, hfp2, _, hsteps, hfuel⟩
                  have hfpAll := hfp.trans hfp2
                  refine ⟨?_, hfpAll, fun addr hunm => hfpAll.unwritable addr (hpermW ▸ hunm),
                    by dsimp only; simp [hsteps]; omega, by dsimp only; omega⟩
                  intro r hr
                  rcases List.mem_cons.mp hr with rfl | hmem
                  · exact hrecConf
                  · exact hrw r hmem
              · simp only [hmet, Bool.false_eq_true, ↓reduceIte]
                have hih := ih fuel (stepIdx + 1) next hnextR hnextW
                rcases hih with ⟨hrw, hfp2, _, hsteps, hfuel⟩
                have hfpAll := hfp.trans hfp2
                refine ⟨?_, hfpAll, fun addr hunm => hfpAll.unwritable addr (hpermW ▸ hunm),
                  by simp [hsteps]; omega, hfuel⟩
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hmem
                · exact hrecConf
                · exact hrw r hmem

/-- **Exact Fuel-Metered Read Non-Interference**:
Running `runFuelBound` from two states `s₁, s₂` that agree on all architectural
registers, permissions `(R.allowedRead, _)`, and every byte inside `R.allowedRead`
(`R.mapped ∪ R.inText ∪ R.inRodata`) produces identical `outcome`, `fault`,
`stepsExecuted`, `meteredEdges`, `fuelRemaining`, observable trace, and final
`StateAgreeOn R.allowedRead` — proving zero cross-SIP secret leakage across every
outcome. -/
theorem runFuelBound_read_noninterference {text : ByteArray} {R : SipRegion}
    (stop : Word) (cancelAt : Nat → Bool)
    (steps fuel stepIdx : Nat) {s₁ s₂ : X86.ByteEval.State}
    (hpermR : s₁.core.memory.readable = R.allowedRead)
    (hagree : StateAgreeOn R.allowedRead s₁ s₂) :
    let r₁ := runFuelBound text R stop cancelAt steps fuel stepIdx s₁
    let r₂ := runFuelBound text R stop cancelAt steps fuel stepIdx s₂
    r₁.outcome = r₂.outcome ∧
    r₁.fault = r₂.fault ∧
    r₁.stepsExecuted = r₂.stepsExecuted ∧
    r₁.meteredEdges = r₂.meteredEdges ∧
    r₁.fuelRemaining = r₂.fuelRemaining ∧
    StateAgreeOn R.allowedRead r₁.final r₂.final ∧
    r₁.trace.map StepRecord.obs = r₂.trace.map StepRecord.obs := by
  induction steps generalizing fuel stepIdx s₁ s₂ with
  | zero =>
    simp only [runFuelBound, List.map_nil, true_and, hagree]
  | succ steps ih =>
    dsimp only [runFuelBound]
    rw [hagree.rip]
    by_cases hstop : (s₂.rip == stop) = true
    · simp only [hstop, ↓reduceIte, List.map_nil, true_and, hagree]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      by_cases hcancel : cancelAt stepIdx = true
      · simp only [hcancel, ↓reduceIte, List.map_nil, true_and, hagree]
      · simp only [hcancel, Bool.false_eq_true, ↓reduceIte]
        cases hdec : X86.Decode.decodeAt text (s₂.rip - R.driver.base).toNat with
        | none =>
          simp only [List.map_nil, true_and, hagree]
        | some decoded =>
          dsimp only
          have hagree' : StateAgreeOn s₁.core.memory.readable s₁ s₂ := hpermR ▸ hagree
          rcases byteEval_execute_agreeOn (decoded := decoded) hagree' with
            ⟨f, h1, h2⟩ | ⟨n₁, n₂, h1, h2, hn⟩
          · rw [h1, h2]
            simp only [List.map_nil, true_and, hagree]
          · rw [h1, h2]
            dsimp only
            have hn' : StateAgreeOn R.allowedRead n₁ n₂ := hpermR ▸ hn
            have hfp₁ := byteEval_execute_framePreserved h1
            have hnR : n₁.core.memory.readable = R.allowedRead := hfp₁.readable.trans hpermR
            have hobs :
                StepRecord.obs ⟨s₂.rip, decoded, decodedReads decoded s₁.core,
                  decodedWrites decoded s₁.core, s₁.core.memory, n₁.core.memory⟩ =
                StepRecord.obs ⟨s₂.rip, decoded, decodedReads decoded s₂.core,
                  decodedWrites decoded s₂.core, s₂.core.memory, n₂.core.memory⟩ := by
              simp only [StepRecord.obs, decodedReads_congr hagree.regs,
                decodedWrites_congr hagree.regs]
            rw [hn'.rip]
            by_cases hnextStop : (n₂.rip == stop) = true
            · simp only [hnextStop, ↓reduceIte, List.map_cons, List.map_nil, true_and]
              exact ⟨hn', by rw [hobs]⟩
            · simp only [hnextStop, Bool.false_eq_true, ↓reduceIte]
              by_cases hmet : isMeteredEdge R.driver.base decoded s₂.rip n₂.rip = true
              · simp only [hmet, ↓reduceIte]
                cases fuel with
                | zero =>
                  simp only [List.map_nil, true_and, hagree]
                | succ fuel' =>
                  have hih := ih fuel' (stepIdx + 1) hnR hn'
                  rcases hih with ⟨ho, hf, hs, hm, hfr, hfin, htr⟩
                  refine ⟨ho, hf, hs, by dsimp only; omega, hfr, hfin, ?_⟩
                  simp only [List.map_cons, hobs, htr]
              · simp only [hmet, Bool.false_eq_true, ↓reduceIte]
                have hih := ih fuel (stepIdx + 1) hnR hn'
                rcases hih with ⟨ho, hf, hs, hm, hfr, hfin, htr⟩
                refine ⟨ho, hf, hs, hm, hfr, hfin, ?_⟩
                simp only [List.map_cons, hobs, htr]

/-- Single standard-decoder byte step (`X86.Decode.decodeAt` + `X86.ByteEval.execute`),
matching the exact transition executed by `runFuelBound` (Ring-0 SIPs intentionally
exclude AVX-512/ZMM instructions). -/
def standardStep (text : ByteArray) (base : Word) (state : X86.ByteEval.State) :
    Except X86.ByteEval.Fault X86.ByteEval.State :=
  match X86.Decode.decodeAt text (state.rip - base).toNat with
  | none => .error (.decode state.rip)
  | some decoded => X86.ByteEval.execute decoded state

/-- Multi-step reachability under `standardStep` (`X86.Decode.decodeAt` +
`X86.ByteEval.execute`, matching `runFuelBound`; Ring-0 SIPs intentionally exclude
AVX-512/ZMM instructions). -/
inductive StepReachable (text : ByteArray) (base : Word) :
    X86.ByteEval.State → X86.ByteEval.State → Prop where
  | refl (s : X86.ByteEval.State) : StepReachable text base s s
  | step {s₁ s₂ s₃ : X86.ByteEval.State} :
      standardStep text base s₁ = .ok s₂ →
      StepReachable text base s₂ s₃ →
      StepReachable text base s₁ s₃

/-- A non-halting / infinite-loop Ring-0 SIP starting at `state₀`: every state
reachable via `standardStep` (`X86.Decode.decodeAt` + `X86.ByteEval.execute`,
matching `runFuelBound`; Ring-0 SIPs intentionally exclude AVX-512/ZMM instructions)
never reaches `stop` and always takes a valid standard-decoder step. -/
def NonHalting (text : ByteArray) (base stop : Word) (state₀ : X86.ByteEval.State) : Prop :=
  ∀ s, StepReachable text base state₀ s →
    s.rip ≠ stop ∧ ∃ s', standardStep text base s = .ok s'

private theorem nonHalting_step {text : ByteArray} {base stop : Word}
    {s₁ s₂ : X86.ByteEval.State}
    (hnh : NonHalting text base stop s₁)
    (hstep : standardStep text base s₁ = .ok s₂) :
    NonHalting text base stop s₂ :=
  fun s hreach => hnh s (StepReachable.step hstep hreach)

private theorem runFuelBound_nonHalting {text : ByteArray} {R : SipRegion}
    (stop : Word) (steps fuel stepIdx : Nat) (state : X86.ByteEval.State)
    (hnh : NonHalting text R.driver.base stop state)
    (hbound : fuel * (text.size + 1) + (text.size - (state.rip - R.driver.base).toNat) + 1 ≤ steps) :
    let res := runFuelBound text R stop (fun _ => false) steps fuel stepIdx state
    res.outcome = .fuel ∧
    res.fault = none ∧
    res.fuelRemaining = 0 ∧
    res.meteredEdges = fuel ∧
    res.stepsExecuted ≤ stepIdx + fuel * (text.size + 1) + (text.size - (state.rip - R.driver.base).toNat) := by
  induction steps generalizing fuel stepIdx state with
  | zero => omega
  | succ steps ih =>
    obtain ⟨hneStop, next', hstep'⟩ := hnh state (StepReachable.refl state)
    have hstopFalse : (state.rip == stop) = false := beq_false_of_ne hneStop
    dsimp only [runFuelBound]
    simp only [hstopFalse, Bool.false_eq_true, ↓reduceIte]
    unfold standardStep at hstep'
    cases hdec : X86.Decode.decodeAt text (state.rip - R.driver.base).toNat with
    | none => rw [hdec] at hstep'; cases hstep'
    | some decoded =>
      dsimp only
      rw [hdec] at hstep'; dsimp only at hstep'
      rw [hstep']
      dsimp only
      have hstep : standardStep text R.driver.base state = .ok next' := by
        unfold standardStep; rw [hdec]; exact hstep'
      have hnhNext : NonHalting text R.driver.base stop next' := nonHalting_step hnh hstep
      have hnextNeStop : next'.rip ≠ stop := (hnhNext next' (StepReachable.refl next')).1
      have hnextStopFalse : (next'.rip == stop) = false := beq_false_of_ne hnextNeStop
      simp only [hnextStopFalse, Bool.false_eq_true, ↓reduceIte]
      have hdecLt : (state.rip - R.driver.base).toNat < text.size := (decodeAt_bounds hdec).1
      by_cases hmet : isMeteredEdge R.driver.base decoded state.rip next'.rip = true
      · simp only [hmet, ↓reduceIte]
        cases fuel with
        | zero =>
          simp only [true_and]
          omega
        | succ fuel' =>
          dsimp only
          have hboundNext :
              fuel' * (text.size + 1) + (text.size - (next'.rip - R.driver.base).toNat) + 1 ≤ steps := by
            have hle : text.size - (next'.rip - R.driver.base).toNat ≤ text.size := Nat.sub_le _ _
            have hmul : (fuel' + 1) * (text.size + 1) = fuel' * (text.size + 1) + text.size + 1 := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          have hih := ih fuel' (stepIdx + 1) next' hnhNext hboundNext
          rcases hih with ⟨ho, hf, hfr, hme, hst⟩
          refine ⟨ho, hf, hfr, by omega, ?_⟩
          have hle : text.size - (next'.rip - R.driver.base).toNat ≤ text.size := Nat.sub_le _ _
          have hmul : (fuel' + 1) * (text.size + 1) = fuel' * (text.size + 1) + text.size + 1 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
      · simp only [hmet, Bool.false_eq_true, ↓reduceIte]
        have hgt : (state.rip - R.driver.base).toNat < (next'.rip - R.driver.base).toNat := by
          unfold isMeteredEdge at hmet
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmet
          omega
        have hdistLt : text.size - (next'.rip - R.driver.base).toNat + 1 ≤
            text.size - (state.rip - R.driver.base).toNat := by
          omega
        have hboundNext :
            fuel * (text.size + 1) + (text.size - (next'.rip - R.driver.base).toNat) + 1 ≤ steps := by
          omega
        have hih := ih fuel (stepIdx + 1) next' hnhNext hboundNext
        rcases hih with ⟨ho, hf, hfr, hme, hst⟩
        exact ⟨ho, hf, hfr, hme, by omega⟩

/-- **Deterministic Fuel-Metered Termination Theorem (`fuelMetered_terminates`)**:
Any non-halting / infinite-loop Ring-0 SIP (under `NonHalting`, quantified over the
standard-decoder step `standardStep` matching `runFuelBound`, as Ring-0 SIPs
intentionally exclude AVX-512/ZMM instructions) running under `UpperCanonicalOk R`
with permissions `(R.allowedRead, R.mapped)` terminates deterministically with
`outcome = .fuel` after spending the exact prologue/back-edge `fuelBudget`
(in at most `fuelBudget * (text.size + 1) + text.size` steps), while preserving
strict `RwConfined R`, `FramePreserved`, and zero out-of-region writes. -/
theorem fuelMetered_terminates {text : ByteArray} {R : SipRegion}
    (hR : UpperCanonicalOk R) (htext : text.size = R.textSize)
    (stop : Word) (fuelBudget : Nat) (state : X86.ByteEval.State)
    (hpermR : state.core.memory.readable = R.allowedRead)
    (hpermW : state.core.memory.writable = R.mapped)
    (hnh : NonHalting text R.driver.base stop state) :
    let res := runFuelMetered text R stop (fun _ => false) fuelBudget state
    res.outcome = .fuel ∧
    res.fault = none ∧
    res.fuelRemaining = 0 ∧
    res.meteredEdges = fuelBudget ∧
    res.stepsExecuted ≤ fuelBudget * (text.size + 1) + text.size ∧
    RwConfined R res.trace ∧
    FramePreserved state.core.memory res.final.core.memory ∧
    (∀ addr, R.mapped addr = false →
      res.final.core.memory.bytes addr = state.core.memory.bytes addr) := by
  have hbound :
      fuelBudget * (text.size + 1) + (text.size - (state.rip - R.driver.base).toNat) + 1 ≤
        maxFuelSteps text.size fuelBudget := by
    unfold maxFuelSteps
    have : text.size - (state.rip - R.driver.base).toNat ≤ text.size := Nat.sub_le _ _
    omega
  unfold runFuelMetered
  have hterm := runFuelBound_nonHalting (R := R) stop (maxFuelSteps text.size fuelBudget)
    fuelBudget 0 state hnh hbound
  have hconf := runFuelBound_rw_confined hR htext stop (fun _ => false)
    (maxFuelSteps text.size fuelBudget) fuelBudget 0 state hpermR hpermW
  rcases hterm with ⟨ho, hf, hfr, hme, hst⟩
  rcases hconf with ⟨hrw, hfp, hunm, _, _⟩
  have hsub : text.size - (state.rip - R.driver.base).toNat ≤ text.size := Nat.sub_le _ _
  exact ⟨ho, hf, hfr, hme, by omega, hrw, hfp, hunm⟩

/-! ## 6. Admitted Ring-0 Upper-Half SIP Read+Write Frame Theorem -/

/-- Single-pass `UpperHalfSip.verifyProgram` is logically equivalent to
the certificate being along the policy's standard route, `CompileClaim.verifyProgramRc`,
and `checkUpperCanonical` on the verified
`.text` size. -/
theorem verifyProgramUpperHalf_iff (u : UpperHalfSip) (P : Src.Program) :
    u.verifyProgram P = true ↔
      u.rc.route = u.claim.policy.stdRoute ∧
      CompileClaim.verifyProgramRc u.cfg P u.claim u.rc = true ∧
      (match u.toRing0Sip.verifiedTextSize? P with
       | some textSize => checkUpperCanonical (u.sipRegion textSize)
       | none => false) = true := by
  unfold UpperHalfSip.verifyProgram UpperHalfSip.toRing0Sip Ring0Sip.verifyProgramWithTextSize?
    CompilePolicy.stdRoute Ring0Sip.verifiedTextSize?
  cases hpol : u.claim.policy with
  | immortal =>
    simp only
    cases hrc : u.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp only [Recheck.RouteCert.route, reduceCtorEq, false_and, iff_false]
      rcases P.roots.head? with _ | ⟨_, _⟩ <;> cases u.claim.checkWellFormed <;> simp
    | plain cert =>
      simp only [Recheck.RouteCert.route, true_and]
      unfold CompileClaim.verifyProgramRc
      simp only [hpol]
      cases hwf : u.claim.checkWellFormed
      · simp
      · simp only [Bool.true_and, ite_true]
        cases hhead : P.roots.head? with
        | none => simp
        | some pair =>
          rcases pair with ⟨rootAddr, rootId⟩
          simp only
          by_cases htarget : (rootAddr == u.claim.target) = true
          · simp only [htarget, ite_true]
            cases hrun : Recheck.run u.cfg P cert with
            | error _ => simp
            | ok a =>
              simp only
              cases hahead : a.roots.head? with
              | none => simp
              | some root =>
                simp only
                cases hcond : (CompileClaim.checkImmortalRoot a.src root &&
                  (root.params == u.claim.abiArity) &&
                  (Ixon.Address.blake3Pure a.object == u.claim.elfHash) &&
                  Xv.Select.programAllowsIsa u.cfg.requireIsa a.backend.program) <;> simp
          · simp [htarget]
  | zeroRc =>
    simp only
    cases hrc : u.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp only [Recheck.RouteCert.route, reduceCtorEq, false_and, iff_false]
      rcases P.roots.head? with _ | ⟨_, _⟩ <;> cases u.claim.checkWellFormed <;> simp
    | plain cert =>
      simp only [Recheck.RouteCert.route, true_and]
      unfold CompileClaim.verifyProgramRc
      simp only [hpol]
      cases hwf : u.claim.checkWellFormed
      · simp
      · simp only [Bool.true_and, ite_true]
        cases hhead : P.roots.head? with
        | none => simp
        | some pair =>
          rcases pair with ⟨rootAddr, rootId⟩
          simp only
          by_cases htarget : (rootAddr == u.claim.target) = true
          · simp only [htarget, ite_true]
            cases hrun : Recheck.runWithContracts u.cfg P cert with
            | error _ => simp
            | ok a =>
              simp only
              cases hahead : a.roots.head? with
              | none => simp
              | some root =>
                simp only
                cases hcond : (CompileClaim.checkImmortalRoot a.src root &&
                  (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc) &&
                  (root.params == u.claim.abiArity) &&
                  (Ixon.Address.blake3Pure a.object == u.claim.elfHash) &&
                  Xv.Select.programAllowsIsa u.cfg.requireIsa a.backend.program) <;> simp
          · simp [htarget]
  | plainRc =>
    simp only
    cases hrc : u.rc with
    | plain _ | opt _ | rcOpt _ =>
      simp only [Recheck.RouteCert.route, reduceCtorEq, false_and, iff_false]
      rcases P.roots.head? with _ | ⟨_, _⟩ <;> cases u.claim.checkWellFormed <;> simp
    | rc cert =>
      simp only [Recheck.RouteCert.route, true_and]
      unfold CompileClaim.verifyProgramRc
      simp only [hpol]
      cases hwf : u.claim.checkWellFormed
      · simp
      · simp only [Bool.true_and, ite_true]
        cases hhead : P.roots.head? with
        | none => simp
        | some pair =>
          rcases pair with ⟨rootAddr, rootId⟩
          simp only
          by_cases htarget : (rootAddr == u.claim.target) = true
          · simp only [htarget, ite_true]
            cases hrun : Recheck.RcReplay.runUnified u.cfg P cert with
            | error _ => simp
            | ok a =>
              simp only
              cases hahead : a.roots.head? with
              | none => simp
              | some root =>
                simp only
                cases hcond : (CompileClaim.checkPlainRcRoot a.front.src root &&
                  (root.params == u.claim.abiArity) &&
                  (Ixon.Address.blake3Pure a.backend.object == u.claim.elfHash) &&
                  Xv.Select.programAllowsIsa u.cfg.requireIsa a.backend.program) <;> simp
          · simp [htarget]

/-- **Admitted Ring-0 Upper-Half SIP Read+Write Frame Theorem (`admittedRing0Sip_rw_frame`)**:
For any upper-half Ring-0 SIP passing `u.verifyProgram P = true` (under `.immortal`,
`.zeroRc`, or `.plainRc`), certificate replay yields its verified `program` and
`encoded` stream (`StreamCompact.Valid`) at `R := u.sipRegion encoded.text.size`
with:
1. **Canonical Linux upper-half layout (`UpperCanonicalOk R`)**: every address in
   `.text`, `.rodata`, `region`, `stack`, and `ret` lies in
   `[0xFFFF800000000000, 2^64)` with high-16-bit sign extension `0xFFFF`, zero
   `2^64` wraparound, and W^X separation of `.text`/`.rodata` from `R.mapped`.
2. **Unprivileged & D20 ISA invariants preserved**:
   `op_rows_no_privileged_opcode` and `op_rows_direct_control_and_unprivileged`.
3. **Strict Read AND Write Confinement across EVERY `Ring0FuelOutcome`**
   (`.ok`, `.fuel`, `.heap`, `.stack`, `.cancelled` — no `.ok` premise!):
   - `RwConfined R res₁.trace` (every fetch inside `R.inText`, every decoded op
     unprivileged & direct-control, every read inside `R.allowedRead`, every write
     strictly inside `R.mapped`),
   - **Zero out-of-region writes (kernel & peer SIP memory integrity)**: every byte
     outside `R.mapped` (including `.text`, `.rodata`, any disjoint
     `KernelRegionLayout`, and any disjoint peer SIP's `mapped`) is preserved
     bit-for-bit relative to initial `bytes₁`,
   - **Zero out-of-region reads (read non-interference / zero cross-SIP secret leakage)**:
     for any `bytes₂` agreeing with `bytes₁` on `R.allowedRead`, execution produces
     the exact same outcome, fault, step count, metered edges, fuel remaining,
     observable trace, final architectural state, and final bytes inside
     `R.allowedRead`. -/
theorem admittedRing0Sip_rw_frame {u : UpperHalfSip} {P : Src.Program}
    (hver : u.verifyProgram P = true) :
    ∃ (program : X86.Program) (encoded : X86.Encode.Output),
      let R := u.sipRegion encoded.text.size
      UpperCanonicalOk R ∧
      (∃ plan, X86.StreamCompact.Valid program plan encoded) ∧
      (X86.Op.rows.all (fun o => !(X86.desc o).enc.isPrivilegedOrSystemOpcode) = true) ∧
      (X86.Op.rows.all X86.Op.isDirectControlOrData = true) ∧
      (∀ (entry stop : Word) (cancelAt : Nat → Bool) (fuelBudget : Nat)
         (args : List Word) (bytes₁ bytes₂ : Word → UInt8),
         (∀ addr, R.allowedRead addr = true → bytes₁ addr = bytes₂ addr) →
         let res₁ := runFuelMetered encoded.text R stop cancelAt fuelBudget (R.initState entry args bytes₁)
         let res₂ := runFuelMetered encoded.text R stop cancelAt fuelBudget (R.initState entry args bytes₂)
         RwConfined R res₁.trace ∧
         FramePreserved (R.mem bytes₁) res₁.final.core.memory ∧
         (∀ addr, R.mapped addr = false → res₁.final.core.memory.bytes addr = bytes₁ addr) ∧
         (∀ addr, R.inText addr = true → res₁.final.core.memory.bytes addr = bytes₁ addr) ∧
         (∀ addr, R.inRodata addr = true → res₁.final.core.memory.bytes addr = bytes₁ addr) ∧
         (∀ (kpt : KernelRegionLayout), kpt.DisjointFromDriver R.driver →
           kpt.Preserved bytes₁ res₁.final.core.memory.bytes) ∧
         (∀ (D_peer : X86.Driver), DisjointDrivers R.driver D_peer →
           ∀ addr, D_peer.mapped addr = true → res₁.final.core.memory.bytes addr = bytes₁ addr) ∧
         res₁.outcome = res₂.outcome ∧
         res₁.fault = res₂.fault ∧
         res₁.stepsExecuted = res₂.stepsExecuted ∧
         res₁.meteredEdges = res₂.meteredEdges ∧
         res₁.fuelRemaining = res₂.fuelRemaining ∧
         StateAgreeOn R.allowedRead res₁.final res₂.final ∧
         res₁.trace.map StepRecord.obs = res₂.trace.map StepRecord.obs) := by
  obtain ⟨hroute, hclaimVer, hupCheck⟩ := (verifyProgramUpperHalf_iff u P).mp hver
  have hstreamAndOk :
      ∃ (program : X86.Program) (encoded : X86.Encode.Output),
        UpperCanonicalOk (u.sipRegion encoded.text.size) ∧
        (∃ plan, X86.StreamCompact.Valid program plan encoded) := by
    cases hpol : u.claim.policy with
    | immortal =>
      cases hcert : u.rc with
      | opt _ | rc _ | rcOpt _ =>
        simp [hcert, hpol, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
      | plain cert =>
        obtain ⟨a, _, _, _, _, _, _, hrun, _⟩ :=
          CompileClaim.verifyProgramRc_immortal_sound_std hpol (by rw [hcert] at hclaimVer; exact hclaimVer)
        simp only [UpperHalfSip.toRing0Sip, Ring0Sip.verifiedTextSize?, hpol, hcert, hrun] at hupCheck
        have hUp := (checkUpperCanonical_iff _).mp hupCheck
        obtain ⟨_, _, _, _, hemit, _⟩ := Recheck.run_parts hrun
        obtain ⟨_, hem⟩ := Backend.emit_parts hemit
        exact ⟨a.backend.checked.program, a.backend.encoded, hUp,
          ⟨a.backend.plan, hem.encoded ▸ hem.stream⟩⟩
    | zeroRc =>
      cases hcert : u.rc with
      | opt _ | rc _ | rcOpt _ =>
        simp [hcert, hpol, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
      | plain cert =>
        obtain ⟨a, _, _, _, _, _, _, hrunC, hrun, _⟩ :=
          CompileClaim.verifyProgramRc_zeroRc_sound_std hpol (by rw [hcert] at hclaimVer; exact hclaimVer)
        simp only [UpperHalfSip.toRing0Sip, Ring0Sip.verifiedTextSize?, hpol, hcert, hrunC] at hupCheck
        have hUp := (checkUpperCanonical_iff _).mp hupCheck
        obtain ⟨_, _, _, _, hemit, _⟩ := Recheck.run_parts hrun
        obtain ⟨_, hem⟩ := Backend.emit_parts hemit
        exact ⟨a.backend.checked.program, a.backend.encoded, hUp,
          ⟨a.backend.plan, hem.encoded ▸ hem.stream⟩⟩
    | plainRc =>
      cases hcert : u.rc with
      | plain _ | opt _ | rcOpt _ =>
        simp [hcert, hpol, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
      | rc cert =>
        obtain ⟨a, _, _, _, _, _, _, hrun, _⟩ :=
          CompileClaim.verifyProgramRc_plainRc_sound_std hpol (by rw [hcert] at hclaimVer; exact hclaimVer)
        simp only [UpperHalfSip.toRing0Sip, Ring0Sip.verifiedTextSize?, hpol, hcert, hrun] at hupCheck
        have hUp := (checkUpperCanonical_iff _).mp hupCheck
        obtain ⟨_, _, _, _, _, hemit, _⟩ := Recheck.RcReplay.runUnified_parts hrun
        obtain ⟨_, hem⟩ := Backend.emit_parts hemit
        exact ⟨a.backend.checked.program, a.backend.encoded, hUp,
          ⟨a.backend.plan, hem.encoded ▸ hem.stream⟩⟩
  obtain ⟨program, encoded, hUp, hstream⟩ := hstreamAndOk
  refine ⟨program, encoded, hUp, hstream,
    op_rows_no_privileged_opcode, op_rows_direct_control_and_unprivileged, ?_⟩
  intro entry stop cancelAt fuelBudget args bytes₁ bytes₂ hagree
  let R := u.sipRegion encoded.text.size
  have hconf := runFuelBound_rw_confined (text := encoded.text) (R := R) hUp rfl stop cancelAt
    (maxFuelSteps encoded.text.size fuelBudget) fuelBudget 0 (R.initState entry args bytes₁) rfl rfl
  rcases hconf with ⟨hrw, hfp, hunmMem, _, _⟩
  have hunm : ∀ addr, R.mapped addr = false →
      (runFuelMetered encoded.text R stop cancelAt fuelBudget
        (R.initState entry args bytes₁)).final.core.memory.bytes addr = bytes₁ addr := by
    intro addr hmap
    unfold runFuelMetered
    rw [hunmMem addr hmap]
    exact sipRegion_mem_unmapped_bytes hUp bytes₁ hmap
  have hwx := upperCanonicalOk_wx_disjoint hUp
  have hstateAgree : StateAgreeOn R.allowedRead
      (R.initState entry args bytes₁) (R.initState entry args bytes₂) :=
    ⟨rfl, rfl, rfl, rfl, sipRegion_mem_agreeOn R hagree⟩
  have hni := runFuelBound_read_noninterference (text := encoded.text) (R := R) stop cancelAt
    (maxFuelSteps encoded.text.size fuelBudget) fuelBudget 0 rfl hstateAgree
  rcases hni with ⟨ho, hf, hs, hm, hfr, hfin, htr⟩
  refine ⟨hrw, hfp, hunm,
    fun addr ht => hunm addr (hwx.1 addr ht),
    fun addr hr => hunm addr (hwx.2.1 addr hr),
    fun kpt hkpt => KernelRegionLayout.preserved_of_unmapped hkpt hunm,
    fun D_peer hdisj addr hpeer => hunm addr (hdisj.symm addr hpeer),
    ho, hf, hs, hm, hfr, hfin, htr⟩

end IxCC.Ring0
