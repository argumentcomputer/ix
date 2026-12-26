/-!
# Verified Hardware GPU Submission Packet Codecs (`IxOS.GpuHw`)

Pure `Init`-only, zero-dependency, hardware-accurate command-stream packet codecs and
machine-checked round-trip / packet-size proofs across three major GPU architectures:

1. **AMD GCN / RDNA / CDNA PM4 Type-3 Compute Command Packets** (`amdgpu` CS / MEC rings):
   - Type-3 header packing/unpacking (`packPm4Header` / `unpackPm4Header`, bits `[31:30] = 3`,
     `[29:16] = count - 1`, `[15:8] = opcode`, `[1] = computeShader`),
   - Structured compute builders: `emitPm4SetShReg` (`0x76`), `emitPm4DispatchDirect` (`0x15`,
     exact 5 words), and `emitPm4ReleaseMem` (`0x49`, exact 7 words),
   - Verified header round-trip (`unpackPm4Header_packPm4Header`), fail-closed non-Type-3
     rejection (`unpackPm4Header_rejects_non_type3`), and exact packet-length theorems.

2. **NVIDIA Turing / Ampere / Ada / Hopper Pushbuffer Methods & 64-Bit GPFIFO Entries**
   (`nova` / `nouveau` / GSP-RM hardware rings):
   - 32-bit DMA method header codec (`NvMethodHdr`, `packNvMethodHdr` / `unpackNvMethodHdr`:
     bits `[31:29] = mode`, `[28:16] = count`, `[15:13] = subch`, `[12:0] = methodWord`),
   - 64-bit GPFIFO entry codec (`NvGpfifoEntry`, `packNvGpfifoEntry` / `unpackNvGpfifoEntry`:
     bits `[39:2] = gpuVaAligned[39:2]`, `[40] = noPrefetch`, `[41] = sync`,
     `[62:42] = lengthWords`, `[63] = 0`),
   - Compute QMD launch emitter (`emitNvComputeQmdLaunch`: `SEND_PCAS_A` +
     `SEND_SIGNALING_PCAS2_B`, exact 4 words),
   - Verified round-trip theorems (`unpackNvMethodHdr_packNvMethodHdr`,
     `unpackNvGpfifoEntry_packNvGpfifoEntry`), 63-bit unboxed bound
     (`packNvGpfifoEntry_lt_2p63`), and launch length theorem (`emitNvComputeQmdLaunch_length`).

3. **VirtIO-GPU 3D / Venus Control & Submit Headers** (VirtIO 1.2 / Linux `virtio_gpu.h`,
   Stage 3 bare-metal / KVM Ring-0 VirtIO-GPU):
   - Exact 24-byte little-endian `struct virtio_gpu_ctrl_hdr` codec (`VirtioGpuCtrlHdr`,
     `encodeVirtioCtrlHdr` / `decodeVirtioCtrlHdr`),
   - Exact 28-byte little-endian `struct virtio_gpu_cmd_submit` header codec
     (`encodeVirtioSubmit3dHdr` / `decodeVirtioSubmit3dHdr`),
   - Verified size and lossless round-trip theorems (`encodeVirtioCtrlHdr_size`,
     `decodeVirtioCtrlHdr_encodeVirtioCtrlHdr`, `encodeVirtioSubmit3dHdr_size`,
     `decodeVirtioSubmit3dHdr_encodeVirtioSubmit3dHdr`).

All theorems depend strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`, `partial`, `unsafe`, `native_decide`, or `bv_decide`.
-/

set_option autoImplicit false

namespace IxOS.GpuHw

/-! ## Shared Bitwise Helper Lemmas -/

private theorem testBit_eq_false_of_lt_pow2 {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    n.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn hpow
  rw [Nat.div_eq_of_lt hlt]
  rfl

private theorem testBit_eq_false_of_dvd_4 {n i : Nat} (h4 : n % 4 = 0) (hi : i < 2) :
    n.testBit i = false := by
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl
  · simp only [Nat.testBit, Nat.shiftRight_zero]
    have : n % 2 = 0 := by omega
    simp [this]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have : (n / 2) % 2 = 0 := by omega
    simp [this]

private theorem testBit_1 (i : Nat) : (1 : Nat).testBit i = decide (i < 1) :=
  Nat.testBit_two_pow_sub_one 1 i

private theorem testBit_2 (i : Nat) : (2 : Nat).testBit i = decide (i = 1) := by
  cases i with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ k =>
      have hf : (2 : Nat).testBit (k + 2) = false :=
        testBit_eq_false_of_lt_pow2 (k := 2) (by omega) (by omega)
      simp [hf]

private theorem testBit_3 (i : Nat) : (3 : Nat).testBit i = decide (i < 2) :=
  Nat.testBit_two_pow_sub_one 2 i

private theorem testBit_0x7 (i : Nat) : (0x7 : Nat).testBit i = decide (i < 3) :=
  Nat.testBit_two_pow_sub_one 3 i

private theorem testBit_0xFF (i : Nat) : (0xFF : Nat).testBit i = decide (i < 8) :=
  Nat.testBit_two_pow_sub_one 8 i

private theorem testBit_0x1FFF (i : Nat) : (0x1FFF : Nat).testBit i = decide (i < 13) :=
  Nat.testBit_two_pow_sub_one 13 i

private theorem testBit_0x3FFF (i : Nat) : (0x3FFF : Nat).testBit i = decide (i < 14) :=
  Nat.testBit_two_pow_sub_one 14 i

private theorem testBit_0x1FFFFF (i : Nat) : (0x1FFFFF : Nat).testBit i = decide (i < 21) :=
  Nat.testBit_two_pow_sub_one 21 i

private theorem testBit_0x3FFFFFFFFF (i : Nat) : (0x3FFFFFFFFF : Nat).testBit i = decide (i < 38) :=
  Nat.testBit_two_pow_sub_one 38 i

/-! ## 1. AMD GCN / RDNA / CDNA PM4 Type-3 Compute Command Packets -/

/-- AMD PM4 Type-3 packet identifier (bits `[31:30]`). -/
def pm4PacketType3 : UInt32 := 3

/-- AMD PM4 `PACKET3_NOP` opcode (`0x10`). -/
def pm4OpNop : UInt8 := 0x10

/-- AMD PM4 `PACKET3_DISPATCH_DIRECT` opcode (`0x15`). -/
def pm4OpDispatchDirect : UInt8 := 0x15

/-- AMD PM4 `PACKET3_RELEASE_MEM` opcode (`0x49`). -/
def pm4OpReleaseMem : UInt8 := 0x49

/-- AMD PM4 `PACKET3_ACQUIRE_MEM` opcode (`0x58`). -/
def pm4OpAcquireMem : UInt8 := 0x58

/-- AMD PM4 `PACKET3_SET_SH_REG` opcode (`0x76`). -/
def pm4OpSetShReg : UInt8 := 0x76

/-- Decoded AMD PM4 Type-3 packet header. -/
structure Pm4Header where
  opcode        : UInt8
  bodyWords     : Nat
  computeShader : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Packs an AMD PM4 Type-3 command packet header into a 32-bit DWORD.

Hardware bit layout:
- bits `[31:30]` = `3` (`PACKET_TYPE3`)
- bits `[29:16]` = `(bodyWords - 1) &&& 0x3FFF` (14-bit body DWORD count minus 1; `0` if `bodyWords == 0`)
- bits `[15:8]`  = `opcode`
- bit  `[1]`     = `if computeShader then 1 else 0` (`SHADER_TYPE = COMPUTE`) -/
def packPm4Header (opcode : UInt8) (bodyWords : Nat) (computeShader : Bool := true) : UInt32 :=
  let countM1 : UInt32 := (UInt32.ofNat (bodyWords - 1)) &&& (0x3FFF : UInt32)
  let shaderBit : UInt32 := if computeShader then (2 : UInt32) else (0 : UInt32)
  (pm4PacketType3 <<< (30 : UInt32)) |||
  (countM1 <<< (16 : UInt32)) |||
  (opcode.toUInt32 <<< (8 : UInt32)) |||
  shaderBit

/-- Unpacks an AMD PM4 Type-3 command packet header, failing closed (`none`) if bits `[31:30] != 3`. -/
def unpackPm4Header (w : UInt32) : Option Pm4Header :=
  if (w >>> (30 : UInt32)) == pm4PacketType3 then
    let countM1 : Nat := ((w >>> (16 : UInt32)) &&& (0x3FFF : UInt32)).toNat
    let opcode : UInt8 := ((w >>> (8 : UInt32)) &&& (0xFF : UInt32)).toUInt8
    let computeShader : Bool := ((w >>> (1 : UInt32)) &&& (1 : UInt32)) == (1 : UInt32)
    some { opcode := opcode, bodyWords := countM1 + 1, computeShader := computeShader }
  else
    none

/-- Emits a `PACKET3_SET_SH_REG` (`0x76`) compute packet writing consecutive SH registers
starting at 16-bit SH-relative offset `regOffset`. Total packet length is `vals.length + 2`. -/
def emitPm4SetShReg (regOffset : UInt32) (vals : List UInt32) : List UInt32 :=
  packPm4Header pm4OpSetShReg (1 + vals.length) true ::
  (regOffset &&& (0xFFFF : UInt32)) ::
  vals

/-- Emits a 5-word `PACKET3_DISPATCH_DIRECT` (`0x15`) compute dispatch packet:
`[header, dimX, dimY, dimZ, dispatchInitiator]`. -/
def emitPm4DispatchDirect (dimX dimY dimZ dispatchInitiator : UInt32) : List UInt32 :=
  [ packPm4Header pm4OpDispatchDirect 4 true
  , dimX
  , dimY
  , dimZ
  , dispatchInitiator ]

/-- Emits a 7-word `PACKET3_RELEASE_MEM` (`0x49`) compute completion-fence packet:
`[header, event/data_sel, addrLo, addrHi, dataLo, dataHi, intCtxId]`.

Word 1 packs `eventType` (bits `[28:0]`) with `DATA_SEL = 2` (64-bit immediate fence write,
bits `[31:29]`). Word 6 carries `intCtxId = 0`. -/
def emitPm4ReleaseMem (eventType : UInt32) (dstAddr : UInt64) (fenceVal : UInt64) : List UInt32 :=
  let eventDataSel : UInt32 := eventType ||| ((2 : UInt32) <<< (29 : UInt32))
  let addrLo : UInt32 := dstAddr.toUInt32
  let addrHi : UInt32 := (dstAddr >>> (32 : UInt64)).toUInt32
  let dataLo : UInt32 := fenceVal.toUInt32
  let dataHi : UInt32 := (fenceVal >>> (32 : UInt64)).toUInt32
  let intCtxId : UInt32 := 0
  [ packPm4Header pm4OpReleaseMem 6 true
  , eventDataSel
  , addrLo
  , addrHi
  , dataLo
  , dataHi
  , intCtxId ]

/-! ### AMD PM4 Machine-Checked Theorems -/

theorem unpackPm4Header_rejects_non_type3 (w : UInt32)
    (h : (w >>> (30 : UInt32)) ≠ pm4PacketType3) :
    unpackPm4Header w = none := by
  unfold unpackPm4Header
  have hbeq : ((w >>> (30 : UInt32)) == pm4PacketType3) = false := beq_false_of_ne h
  simp [hbeq]

private theorem packPm4Header_testBit (opcode : UInt8) (bodyWords : Nat)
    (computeShader : Bool) (i : Nat) :
    (packPm4Header opcode bodyWords computeShader).toNat.testBit i =
      ((decide (i < 32) && decide (30 ≤ i) && decide (i - 30 < 2)) ||
       (decide (i < 32) && decide (16 ≤ i) &&
         ((UInt32.ofNat (bodyWords - 1)).toNat.testBit (i - 16) && decide (i - 16 < 14))) ||
       (decide (i < 32) && decide (8 ≤ i) && opcode.toNat.testBit (i - 8)) ||
       (if computeShader then decide (i = 1) else false)) := by
  unfold packPm4Header pm4PacketType3
  cases computeShader
  · simp only [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
      UInt8.toNat_toUInt32, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    change ((decide (i < 32) && (decide (i ≥ 30) && (3 : Nat).testBit (i - 30))) ||
            (decide (i < 32) && (decide (i ≥ 16) &&
              ((UInt32.ofNat (bodyWords - 1)).toNat.testBit (i - 16) &&
                (0x3FFF : Nat).testBit (i - 16)))) ||
            (decide (i < 32) && (decide (i ≥ 8) && opcode.toNat.testBit (i - 8))) ||
            (0 : Nat).testBit i) = _
    simp [testBit_3, testBit_0x3FFF, Bool.and_assoc]
  · simp only [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
      UInt8.toNat_toUInt32, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, ↓reduceIte]
    change ((decide (i < 32) && (decide (i ≥ 30) && (3 : Nat).testBit (i - 30))) ||
            (decide (i < 32) && (decide (i ≥ 16) &&
              ((UInt32.ofNat (bodyWords - 1)).toNat.testBit (i - 16) &&
                (0x3FFF : Nat).testBit (i - 16)))) ||
            (decide (i < 32) && (decide (i ≥ 8) && opcode.toNat.testBit (i - 8))) ||
            (2 : Nat).testBit i) = _
    simp [testBit_3, testBit_0x3FFF, testBit_2, Bool.and_assoc]

theorem unpackPm4Header_packPm4Header (opcode : UInt8) (bodyWords : Nat)
    (computeShader : Bool) (hbounds : 1 ≤ bodyWords ∧ bodyWords ≤ 16384) :
    unpackPm4Header (packPm4Header opcode bodyWords computeShader) =
    some { opcode := opcode, bodyWords := bodyWords, computeShader := computeShader } := by
  rcases hbounds with ⟨hlo, hhi⟩
  let w := packPm4Header opcode bodyWords computeShader
  have htype : (w >>> (30 : UInt32)) = pm4PacketType3 := by
    apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_shiftRight, Nat.testBit_shiftRight]
    change w.toNat.testBit (30 + i) = (3 : Nat).testBit i
    rw [packPm4Header_testBit, testBit_3]
    by_cases hlt : i < 2
    · cases computeShader <;> simp [hlt, show 30 + i < 32 by omega]
    · have hge : ¬ (30 + i < 32) := by omega
      have hne1 : 30 + i ≠ 1 := by omega
      cases computeShader <;> simp [hlt, hge, hne1]
  have hcount : ((w >>> (16 : UInt32)) &&& (0x3FFF : UInt32)).toNat = bodyWords - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
    change (w.toNat.testBit (16 + i) && (0x3FFF : Nat).testBit i) = (bodyWords - 1).testBit i
    rw [packPm4Header_testBit, testBit_0x3FFF]
    by_cases hlt : i < 14
    · have hlt32 : 16 + i < 32 := by omega
      have hno30 : ¬ (30 ≤ 16 + i) := by omega
      have h16le : 16 ≤ 16 + i := by omega
      have h8le : 8 ≤ 16 + i := by omega
      have hne1 : 16 + i ≠ 1 := by omega
      have hop : opcode.toNat.testBit (16 + i - 8) = false :=
        testBit_eq_false_of_lt_pow2 (k := 8) opcode.toBitVec.isLt (by omega)
      have hsub : 16 + i - 16 = i := by omega
      have hof : (UInt32.ofNat (bodyWords - 1)).toNat = bodyWords - 1 := by
        simp only [UInt32.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      cases computeShader <;>
        simp [hlt, hlt32, hno30, h16le, h8le, hne1, hop, hsub, hof]
    · have hrhs : (bodyWords - 1).testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 14) (by omega) (by omega)
      simp [hlt, hrhs]
  have hopcode : (((w >>> (8 : UInt32)) &&& (0xFF : UInt32)).toUInt8) = opcode := by
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
    change (decide (i < 8) && (w.toNat.testBit (8 + i) && (0xFF : Nat).testBit i)) =
      opcode.toNat.testBit i
    rw [packPm4Header_testBit, testBit_0xFF]
    by_cases hlt : i < 8
    · have hlt32 : 8 + i < 32 := by omega
      have hno30 : ¬ (30 ≤ 8 + i) := by omega
      have hno16 : ¬ (16 ≤ 8 + i) := by omega
      have h8le : 8 ≤ 8 + i := by omega
      have hne1 : 8 + i ≠ 1 := by omega
      have hsub : 8 + i - 8 = i := by omega
      cases computeShader <;>
        simp [hlt, hlt32, hno30, hno16, h8le, hne1, hsub]
    · have hrhs : opcode.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 8) opcode.toBitVec.isLt (by omega)
      simp [hlt, hrhs]
  have hcs : (((w >>> (1 : UInt32)) &&& (1 : UInt32)) == (1 : UInt32)) = computeShader := by
    have hval : ((w >>> (1 : UInt32)) &&& (1 : UInt32)) =
        if computeShader then (1 : UInt32) else (0 : UInt32) := by
      apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
      change (w.toNat.testBit (1 + i) && (1 : Nat).testBit i) =
        (if computeShader then (1 : UInt32) else (0 : UInt32)).toNat.testBit i
      rw [packPm4Header_testBit, testBit_1]
      by_cases h0 : i = 0
      · subst h0
        cases computeShader <;> simp
      · have hnlt : ¬ (i < 1) := by omega
        cases computeShader <;> simp [hnlt, testBit_1]
    rw [hval]
    cases computeShader <;> rfl
  show unpackPm4Header w = _
  unfold unpackPm4Header
  simp only [htype, beq_self_eq_true, ↓reduceIte, hcount, hopcode, hcs]
  congr 1; congr 1
  omega

theorem emitPm4SetShReg_length (regOffset : UInt32) (vals : List UInt32) :
    (emitPm4SetShReg regOffset vals).length = vals.length + 2 := by
  simp [emitPm4SetShReg]

theorem emitPm4DispatchDirect_length (x y z ini : UInt32) :
    (emitPm4DispatchDirect x y z ini).length = 5 := rfl

theorem emitPm4ReleaseMem_length (ev : UInt32) (addr val : UInt64) :
    (emitPm4ReleaseMem ev addr val).length = 7 := rfl

theorem emitPm4DispatchDirect_header (x y z ini : UInt32) :
    (emitPm4DispatchDirect x y z ini).head?.bind unpackPm4Header =
    some { opcode := pm4OpDispatchDirect, bodyWords := 4, computeShader := true } := by
  simpa [emitPm4DispatchDirect] using
    unpackPm4Header_packPm4Header pm4OpDispatchDirect 4 true (by omega)

theorem emitPm4ReleaseMem_header (ev : UInt32) (addr val : UInt64) :
    (emitPm4ReleaseMem ev addr val).head?.bind unpackPm4Header =
    some { opcode := pm4OpReleaseMem, bodyWords := 6, computeShader := true } := by
  simpa [emitPm4ReleaseMem] using
    unpackPm4Header_packPm4Header pm4OpReleaseMem 6 true (by omega)

/-! ## 2. NVIDIA Turing / Ampere / Ada / Hopper Pushbuffer Methods & 64-Bit GPFIFO Entries -/

/-- NVIDIA pushbuffer incrementing method mode (`NV_DMA_METHOD_INCREMENTING`, bits `[31:29] = 1`). -/
def nvIncMethod : UInt32 := 1

/-- NVIDIA pushbuffer non-incrementing method mode (`NV_DMA_METHOD_NON_INCREMENTING`, bits `[31:29] = 3`). -/
def nvNonIncMethod : UInt32 := 3

/-- NVIDIA compute engine subchannel index (`1`). -/
def nvSubchCompute : UInt32 := 1

/-- NVIDIA `AMPERE_COMPUTE_A` class ID (`0xC6C0`). -/
def nvClassAmpereCompute : UInt32 := 0xC6C0

/-- NVIDIA `HOPPER_COMPUTE_A` class ID (`0xCBC0`). -/
def nvClassHopperCompute : UInt32 := 0xCBC0

/-- NVIDIA `SET_OBJECT` method byte offset (`0x0000`). -/
def nvMethodSetObject : UInt32 := 0x0000

/-- NVIDIA `SEND_PCAS_A` method byte offset (`0x02B4`, takes QMD GPU VA `>> 8`). -/
def nvMethodSendPcasA : UInt32 := 0x02B4

/-- NVIDIA `SEND_SIGNALING_PCAS2_B` method byte offset (`0x02C0`, schedules compute QMD). -/
def nvMethodSendSignalingPcas2B : UInt32 := 0x02C0

/-- Decoded NVIDIA 32-bit pushbuffer DMA method header. -/
structure NvMethodHdr where
  mode       : UInt8
  subch      : UInt8
  methodWord : UInt16
  count      : UInt16
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Packs an NVIDIA 32-bit pushbuffer method header.

Exact hardware bit layout:
- bits `[31:29]` = `mode` (3 bits, `< 8`)
- bits `[28:16]` = `count` (13 bits, `< 8192`)
- bits `[15:13]` = `subch` (3 bits, `< 8`)
- bits `[12:0]`  = `methodWord` (`methodOffset >> 2`, 13 bits, `< 8192`) -/
def packNvMethodHdr (h : NvMethodHdr) : UInt32 :=
  ((h.mode.toUInt32 &&& (0x7 : UInt32)) <<< (29 : UInt32)) |||
  ((h.count.toUInt32 &&& (0x1FFF : UInt32)) <<< (16 : UInt32)) |||
  ((h.subch.toUInt32 &&& (0x7 : UInt32)) <<< (13 : UInt32)) |||
  (h.methodWord.toUInt32 &&& (0x1FFF : UInt32))

/-- Unpacks an NVIDIA 32-bit pushbuffer method header. -/
def unpackNvMethodHdr (w : UInt32) : NvMethodHdr :=
  { mode       := ((w >>> (29 : UInt32)) &&& (0x7 : UInt32)).toUInt8
  , subch      := ((w >>> (13 : UInt32)) &&& (0x7 : UInt32)).toUInt8
  , methodWord := (w &&& (0x1FFF : UInt32)).toUInt16
  , count      := ((w >>> (16 : UInt32)) &&& (0x1FFF : UInt32)).toUInt16 }

/-- Decoded NVIDIA 64-bit GPFIFO ring entry (`NV_C56F_GP_ENTRY0/1`). -/
structure NvGpfifoEntry where
  gpuVaAligned : UInt64
  lengthWords  : UInt32
  sync         : Bool
  noPrefetch   : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Packs an NVIDIA 64-bit GPFIFO entry.

Exact hardware bit layout:
- bits `[39:2]`  = GPU VA `[39:2]` (`4`-byte aligned 40-bit VA, masked `(va >>> 2) &&& 0x3FFFFFFFFF`)
- bit  `[40]`    = `noPrefetch`
- bit  `[41]`    = `sync` (GPFIFO fetch barrier)
- bits `[62:42]` = `lengthWords` (21-bit DWORD length, `< 2^21`)
- bit  `[63]`    = `0` (`LEVEL = MAIN`) -/
def packNvGpfifoEntry (e : NvGpfifoEntry) : UInt64 :=
  let vaField : UInt64 := ((e.gpuVaAligned >>> (2 : UInt64)) &&& (0x3FFFFFFFFF : UInt64)) <<< (2 : UInt64)
  let noPrefetchBit : UInt64 := if e.noPrefetch then ((1 : UInt64) <<< (40 : UInt64)) else (0 : UInt64)
  let syncBit : UInt64 := if e.sync then ((1 : UInt64) <<< (41 : UInt64)) else (0 : UInt64)
  let lenField : UInt64 := (e.lengthWords.toUInt64 &&& (0x1FFFFF : UInt64)) <<< (42 : UInt64)
  vaField ||| noPrefetchBit ||| syncBit ||| lenField

/-- Unpacks an NVIDIA 64-bit GPFIFO entry. -/
def unpackNvGpfifoEntry (w : UInt64) : NvGpfifoEntry :=
  { gpuVaAligned := ((w >>> (2 : UInt64)) &&& (0x3FFFFFFFFF : UInt64)) <<< (2 : UInt64)
  , lengthWords  := ((w >>> (42 : UInt64)) &&& (0x1FFFFF : UInt64)).toUInt32
  , sync         := ((w >>> (41 : UInt64)) &&& (1 : UInt64)) == (1 : UInt64)
  , noPrefetch   := ((w >>> (40 : UInt64)) &&& (1 : UInt64)) == (1 : UInt64) }

/-- Emits a 4-word NVIDIA Ampere/Ada/Hopper compute QMD launch pushbuffer sequence:
`SEND_PCAS_A(qmdGpuVa >> 8)` followed by `SEND_SIGNALING_PCAS2_B(scheduleFlags)`. -/
def emitNvComputeQmdLaunch (qmdGpuVa : UInt64) (scheduleFlags : UInt32) : List UInt32 :=
  let hdrPcasA := packNvMethodHdr
    { mode       := nvIncMethod.toUInt8
    , subch      := nvSubchCompute.toUInt8
    , methodWord := (nvMethodSendPcasA >>> (2 : UInt32)).toUInt16
    , count      := 1 }
  let hdrPcas2B := packNvMethodHdr
    { mode       := nvIncMethod.toUInt8
    , subch      := nvSubchCompute.toUInt8
    , methodWord := (nvMethodSendSignalingPcas2B >>> (2 : UInt32)).toUInt16
    , count      := 1 }
  [ hdrPcasA
  , (qmdGpuVa >>> (8 : UInt64)).toUInt32
  , hdrPcas2B
  , scheduleFlags ]

/-! ### NVIDIA Pushbuffer & GPFIFO Machine-Checked Theorems -/

private theorem packNvMethodHdr_testBit (h : NvMethodHdr) (i : Nat) :
    (packNvMethodHdr h).toNat.testBit i =
      ((decide (i < 32) && decide (29 ≤ i) &&
         (h.mode.toNat.testBit (i - 29) && decide (i - 29 < 3))) ||
       (decide (i < 32) && decide (16 ≤ i) &&
         (h.count.toNat.testBit (i - 16) && decide (i - 16 < 13))) ||
       (decide (i < 32) && decide (13 ≤ i) &&
         (h.subch.toNat.testBit (i - 13) && decide (i - 13 < 3))) ||
       (h.methodWord.toNat.testBit i && decide (i < 13))) := by
  unfold packNvMethodHdr
  simp only [UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, UInt16.toNat_toUInt32,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  change ((decide (i < 32) && (decide (i ≥ 29) &&
           (h.mode.toNat.testBit (i - 29) && (0x7 : Nat).testBit (i - 29)))) ||
          (decide (i < 32) && (decide (i ≥ 16) &&
           (h.count.toNat.testBit (i - 16) && (0x1FFF : Nat).testBit (i - 16)))) ||
          (decide (i < 32) && (decide (i ≥ 13) &&
           (h.subch.toNat.testBit (i - 13) && (0x7 : Nat).testBit (i - 13)))) ||
          (h.methodWord.toNat.testBit i && (0x1FFF : Nat).testBit i)) = _
  simp [testBit_0x7, testBit_0x1FFF, Bool.and_assoc]

theorem unpackNvMethodHdr_packNvMethodHdr (h : NvMethodHdr)
    (hmode : h.mode.toNat < 8) (hsubch : h.subch.toNat < 8)
    (hmethod : h.methodWord.toNat < 8192) (hcount : h.count.toNat < 8192) :
    unpackNvMethodHdr (packNvMethodHdr h) = h := by
  rcases h with ⟨mode, subch, methodWord, count⟩
  dsimp only at hmode hsubch hmethod hcount
  let w := packNvMethodHdr { mode := mode, subch := subch, methodWord := methodWord, count := count }
  show unpackNvMethodHdr w = _
  unfold unpackNvMethodHdr
  congr 1
  · -- mode (bits [31:29])
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
    change (decide (i < 8) && (w.toNat.testBit (29 + i) && (0x7 : Nat).testBit i)) =
      mode.toNat.testBit i
    rw [packNvMethodHdr_testBit, testBit_0x7]
    by_cases hlt : i < 3
    · simp [hlt, show i < 8 by omega, show 29 + i < 32 by omega,
        show 29 ≤ 29 + i by omega, show 29 + i - 29 = i by omega,
        show ¬ (29 + i - 16 < 13) by omega, show ¬ (29 + i - 13 < 3) by omega,
        show ¬ (29 + i < 13) by omega]
    · have hrhs : mode.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 3) hmode (by omega)
      simp [hlt, hrhs]
  · -- subch (bits [15:13])
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
    change (decide (i < 8) && (w.toNat.testBit (13 + i) && (0x7 : Nat).testBit i)) =
      subch.toNat.testBit i
    rw [packNvMethodHdr_testBit, testBit_0x7]
    by_cases hlt : i < 3
    · simp [hlt, show i < 8 by omega, show 13 + i < 32 by omega,
        show ¬ (29 ≤ 13 + i) by omega, show ¬ (16 ≤ 13 + i) by omega,
        show 13 ≤ 13 + i by omega, show 13 + i - 13 = i by omega,
        show ¬ (13 + i < 13) by omega]
    · have hrhs : subch.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 3) hsubch (by omega)
      simp [hlt, hrhs]
  · -- methodWord (bits [12:0])
    apply UInt16.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_and,
      Nat.testBit_mod_two_pow, Nat.testBit_and]
    change (decide (i < 16) && (w.toNat.testBit i && (0x1FFF : Nat).testBit i)) =
      methodWord.toNat.testBit i
    rw [packNvMethodHdr_testBit, testBit_0x1FFF]
    by_cases hlt : i < 13
    · simp [hlt, show i < 16 by omega,
        show ¬ (29 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (13 ≤ i) by omega]
    · have hrhs : methodWord.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 13) hmethod (by omega)
      simp [hlt, hrhs]
  · -- count (bits [28:16])
    apply UInt16.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
    change (decide (i < 16) && (w.toNat.testBit (16 + i) && (0x1FFF : Nat).testBit i)) =
      count.toNat.testBit i
    rw [packNvMethodHdr_testBit, testBit_0x1FFF]
    by_cases hlt : i < 13
    · simp [hlt, show i < 16 by omega, show 16 + i < 32 by omega,
        show ¬ (29 ≤ 16 + i) by omega, show 16 ≤ 16 + i by omega,
        show 16 + i - 16 = i by omega, show ¬ (16 + i - 13 < 3) by omega,
        show ¬ (16 + i < 13) by omega]
    · have hrhs : count.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 13) hcount (by omega)
      simp [hlt, hrhs]

private theorem packNvGpfifoEntry_testBit (e : NvGpfifoEntry) (i : Nat) :
    (packNvGpfifoEntry e).toNat.testBit i =
      ((decide (i < 64) && decide (2 ≤ i) &&
         (e.gpuVaAligned.toNat.testBit (2 + (i - 2)) && decide (i - 2 < 38))) ||
       (if e.noPrefetch then (decide (i < 64) && decide (40 ≤ i) && decide (i - 40 < 1)) else false) ||
       (if e.sync then (decide (i < 64) && decide (41 ≤ i) && decide (i - 41 < 1)) else false) ||
       (decide (i < 64) && decide (42 ≤ i) &&
         (e.lengthWords.toNat.testBit (i - 42) && decide (i - 42 < 21)))) := by
  unfold packNvGpfifoEntry
  cases e.noPrefetch <;> cases e.sync
  · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt32.toNat_toUInt64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    change ((decide (i < 64) && (decide (i ≥ 2) &&
              (e.gpuVaAligned.toNat.testBit (2 + (i - 2)) &&
                (0x3FFFFFFFFF : Nat).testBit (i - 2)))) ||
            (0 : Nat).testBit i || (0 : Nat).testBit i ||
            (decide (i < 64) && (decide (i ≥ 42) &&
              (e.lengthWords.toNat.testBit (i - 42) &&
                (0x1FFFFF : Nat).testBit (i - 42))))) = _
    simp [testBit_0x3FFFFFFFFF, testBit_0x1FFFFF, Bool.and_assoc]
  · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt32.toNat_toUInt64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ↓reduceIte]
    change ((decide (i < 64) && (decide (i ≥ 2) &&
              (e.gpuVaAligned.toNat.testBit (2 + (i - 2)) &&
                (0x3FFFFFFFFF : Nat).testBit (i - 2)))) ||
            (0 : Nat).testBit i ||
            (decide (i < 64) && (decide (i ≥ 41) && (1 : Nat).testBit (i - 41))) ||
            (decide (i < 64) && (decide (i ≥ 42) &&
              (e.lengthWords.toNat.testBit (i - 42) &&
                (0x1FFFFF : Nat).testBit (i - 42))))) = _
    simp [testBit_0x3FFFFFFFFF, testBit_0x1FFFFF, testBit_1, Bool.and_assoc]
  · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt32.toNat_toUInt64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ↓reduceIte]
    change ((decide (i < 64) && (decide (i ≥ 2) &&
              (e.gpuVaAligned.toNat.testBit (2 + (i - 2)) &&
                (0x3FFFFFFFFF : Nat).testBit (i - 2)))) ||
            (decide (i < 64) && (decide (i ≥ 40) && (1 : Nat).testBit (i - 40))) ||
            (0 : Nat).testBit i ||
            (decide (i < 64) && (decide (i ≥ 42) &&
              (e.lengthWords.toNat.testBit (i - 42) &&
                (0x1FFFFF : Nat).testBit (i - 42))))) = _
    simp [testBit_0x3FFFFFFFFF, testBit_0x1FFFFF, testBit_1, Bool.and_assoc]
  · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt32.toNat_toUInt64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ↓reduceIte]
    change ((decide (i < 64) && (decide (i ≥ 2) &&
              (e.gpuVaAligned.toNat.testBit (2 + (i - 2)) &&
                (0x3FFFFFFFFF : Nat).testBit (i - 2)))) ||
            (decide (i < 64) && (decide (i ≥ 40) && (1 : Nat).testBit (i - 40))) ||
            (decide (i < 64) && (decide (i ≥ 41) && (1 : Nat).testBit (i - 41))) ||
            (decide (i < 64) && (decide (i ≥ 42) &&
              (e.lengthWords.toNat.testBit (i - 42) &&
                (0x1FFFFF : Nat).testBit (i - 42))))) = _
    simp [testBit_0x3FFFFFFFFF, testBit_0x1FFFFF, testBit_1, Bool.and_assoc]

theorem unpackNvGpfifoEntry_packNvGpfifoEntry (e : NvGpfifoEntry)
    (halign : e.gpuVaAligned.toNat % 4 = 0)
    (hva : e.gpuVaAligned.toNat < 2 ^ 40)
    (hlen : e.lengthWords.toNat < 2 ^ 21) :
    unpackNvGpfifoEntry (packNvGpfifoEntry e) = e := by
  rcases e with ⟨va, len, sync, noPrefetch⟩
  dsimp only at halign hva hlen
  let e0 : NvGpfifoEntry :=
    { gpuVaAligned := va, lengthWords := len, sync := sync, noPrefetch := noPrefetch }
  let w := packNvGpfifoEntry e0
  show unpackNvGpfifoEntry w = e0
  unfold unpackNvGpfifoEntry
  congr 1
  · -- gpuVaAligned (bits [39:2])
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.toNat_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
    change (decide (i < 64) && (decide (i ≥ 2) &&
      (w.toNat.testBit (2 + (i - 2)) && (0x3FFFFFFFFF : Nat).testBit (i - 2)))) =
      va.toNat.testBit i
    rw [packNvGpfifoEntry_testBit, testBit_0x3FFFFFFFFF]
    by_cases hlow : i < 2
    · have hrhs : va.toNat.testBit i = false := testBit_eq_false_of_dvd_4 halign hlow
      simp [show ¬ (i ≥ 2) by omega, hrhs]
    · by_cases hmid : i < 40
      · have heq : 2 + (i - 2) = i := by omega
        cases noPrefetch <;> cases sync <;>
          simp [e0, heq, show i < 64 by omega, show i ≥ 2 by omega,
            show i - 2 < 38 by omega, show ¬ (40 ≤ i) by omega,
            show ¬ (41 ≤ i) by omega, show ¬ (42 ≤ i) by omega]
      · have hrhs : va.toNat.testBit i = false :=
          testBit_eq_false_of_lt_pow2 (k := 40) hva (by omega)
        simp [show ¬ (i - 2 < 38) by omega, hrhs]
  · -- lengthWords (bits [62:42])
    apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
    change (decide (i < 32) && (w.toNat.testBit (42 + i) && (0x1FFFFF : Nat).testBit i)) =
      len.toNat.testBit i
    rw [packNvGpfifoEntry_testBit, testBit_0x1FFFFF]
    by_cases hlt : i < 21
    · cases noPrefetch <;> cases sync <;>
        simp [e0, hlt, show i < 32 by omega, show 42 + i < 64 by omega,
          show 42 ≤ 42 + i by omega, show 42 + i - 42 = i by omega,
          show ¬ (42 + i - 2 < 38) by omega, show ¬ (42 + i - 40 < 1) by omega,
          show ¬ (42 + i - 41 < 1) by omega]
    · have hrhs : len.toNat.testBit i = false :=
        testBit_eq_false_of_lt_pow2 (k := 21) hlen (by omega)
      simp [hlt, hrhs]
  · -- sync (bit [41])
    have hval : ((w >>> (41 : UInt64)) &&& (1 : UInt64)) =
        if sync then (1 : UInt64) else (0 : UInt64) := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
      change (w.toNat.testBit (41 + i) && (1 : Nat).testBit i) =
        (if sync then (1 : UInt64) else (0 : UInt64)).toNat.testBit i
      rw [packNvGpfifoEntry_testBit, testBit_1]
      by_cases h0 : i = 0
      · subst h0
        cases noPrefetch <;> cases sync <;> simp [e0]
      · have hnlt : ¬ (i < 1) := by omega
        cases sync <;> simp [hnlt, testBit_1]
    rw [hval]
    cases sync <;> rfl
  · -- noPrefetch (bit [40])
    have hval : ((w >>> (40 : UInt64)) &&& (1 : UInt64)) =
        if noPrefetch then (1 : UInt64) else (0 : UInt64) := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
      change (w.toNat.testBit (40 + i) && (1 : Nat).testBit i) =
        (if noPrefetch then (1 : UInt64) else (0 : UInt64)).toNat.testBit i
      rw [packNvGpfifoEntry_testBit, testBit_1]
      by_cases h0 : i = 0
      · subst h0
        cases noPrefetch <;> cases sync <;> simp [e0]
      · have hnlt : ¬ (i < 1) := by omega
        cases noPrefetch <;> simp [hnlt, testBit_1]
    rw [hval]
    cases noPrefetch <;> rfl

theorem packNvGpfifoEntry_lt_2p63 (e : NvGpfifoEntry) :
    (packNvGpfifoEntry e).toNat < 2 ^ 63 := by
  have hbit63 : (packNvGpfifoEntry e).toNat.testBit 63 = false := by
    rw [packNvGpfifoEntry_testBit]
    cases e.noPrefetch <;> cases e.sync <;> simp
  have hlt64 : (packNvGpfifoEntry e).toNat < 2 ^ 64 := (packNvGpfifoEntry e).toBitVec.isLt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit63
  have hdiv : (packNvGpfifoEntry e).toNat / 2 ^ 63 < 2 := by omega
  have hneq1 : (packNvGpfifoEntry e).toNat / 2 ^ 63 ≠ 1 := by
    intro heq
    rw [heq] at hbit63
    contradiction
  omega

theorem emitNvComputeQmdLaunch_length (va : UInt64) (fl : UInt32) :
    (emitNvComputeQmdLaunch va fl).length = 4 := rfl

/-! ## 3. VirtIO-GPU 3D / Venus Control & Submit Headers -/

/-- `VIRTIO_GPU_CMD_RESOURCE_CREATE_BLOB` (`0x0108`). -/
def virtioGpuCmdResourceCreateBlob : UInt32 := 0x0108

/-- `VIRTIO_GPU_CMD_CTX_CREATE` (`0x0200`). -/
def virtioGpuCmdCtxCreate : UInt32 := 0x0200

/-- `VIRTIO_GPU_CMD_CTX_DESTROY` (`0x0201`). -/
def virtioGpuCmdCtxDestroy : UInt32 := 0x0201

/-- `VIRTIO_GPU_CMD_SUBMIT_3D` (`0x0207`). -/
def virtioGpuCmdSubmit3d : UInt32 := 0x0207

/-- `VIRTIO_GPU_FLAG_FENCE` (`1 << 0`). -/
def virtioGpuFlagFence : UInt32 := 1

/-- `VIRTIO_GPU_FLAG_INFO_RING_IDX` (`1 << 1`). -/
def virtioGpuFlagInfoRingIdx : UInt32 := 2

/-- Fixed byte length of `struct virtio_gpu_ctrl_hdr` (`24` bytes). -/
def virtioCtrlHdrSize : Nat := 24

/-- Fixed byte length of `struct virtio_gpu_cmd_submit` header (`28` bytes). -/
def virtioSubmit3dHdrSize : Nat := 28

/-- Hardware-exact 24-byte little-endian `struct virtio_gpu_ctrl_hdr` (VirtIO 1.2 §5.7.6.7).

Byte offsets (little-endian):
- `0..3`   `cmdType` (`__le32 type`)
- `4..7`   `flags` (`__le32 flags`)
- `8..15`  `fenceId` (`__le64 fence_id`)
- `16..19` `ctxId` (`__le32 ctx_id`)
- `20`     `ringIdx` (`__u8 ring_idx`)
- `21..23` `pad0, pad1, pad2` (`__u8 padding[3]`) -/
structure VirtioGpuCtrlHdr where
  cmdType : UInt32
  flags   : UInt32
  fenceId : UInt64
  ctxId   : UInt32
  ringIdx : UInt8
  pad0    : UInt8 := 0
  pad1    : UInt8 := 0
  pad2    : UInt8 := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

private def putU32LE (v : UInt32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

private def getU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat), rest)
  | _ => none

private def putU64LE (v : UInt64) : List UInt8 :=
  putU32LE (UInt32.ofNat (v.toNat % 4294967296)) ++
  putU32LE (UInt32.ofNat (v.toNat / 4294967296))

private def getU64LE (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match getU32LE bs with
  | none => none
  | some (lo, r1) =>
    match getU32LE r1 with
    | none => none
    | some (hi, r2) =>
      some (UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat), r2)

private def encodeVirtioCtrlHdrBytes (h : VirtioGpuCtrlHdr) : List UInt8 :=
  putU32LE h.cmdType ++
  putU32LE h.flags ++
  putU64LE h.fenceId ++
  putU32LE h.ctxId ++
  [h.ringIdx, h.pad0, h.pad1, h.pad2]

private def decodeVirtioCtrlHdrPrefix (bs : List UInt8) : Option (VirtioGpuCtrlHdr × List UInt8) :=
  match getU32LE bs with
  | none => none
  | some (cmdType, r1) =>
    match getU32LE r1 with
    | none => none
    | some (flags, r2) =>
      match getU64LE r2 with
      | none => none
      | some (fenceId, r3) =>
        match getU32LE r3 with
        | none => none
        | some (ctxId, r4) =>
          match r4 with
          | ringIdx :: pad0 :: pad1 :: pad2 :: rest =>
            some ({ cmdType := cmdType
                  , flags   := flags
                  , fenceId := fenceId
                  , ctxId   := ctxId
                  , ringIdx := ringIdx
                  , pad0    := pad0
                  , pad1    := pad1
                  , pad2    := pad2 }, rest)
          | _ => none

/-- Encodes a 24-byte little-endian `struct virtio_gpu_ctrl_hdr`. -/
def encodeVirtioCtrlHdr (h : VirtioGpuCtrlHdr) : ByteArray :=
  ByteArray.mk (encodeVirtioCtrlHdrBytes h).toArray

/-- Decodes an exact 24-byte little-endian `struct virtio_gpu_ctrl_hdr`, failing closed on any
size mismatch. -/
def decodeVirtioCtrlHdr (bs : ByteArray) : Option VirtioGpuCtrlHdr :=
  if bs.size == virtioCtrlHdrSize then
    match decodeVirtioCtrlHdrPrefix bs.data.toList with
    | some (hdr, []) => some hdr
    | _ => none
  else
    none

/-- Encodes a 28-byte little-endian `struct virtio_gpu_cmd_submit` header (`hdr` + `cmdBytes`)
preceding an in-band VirtIO-GPU 3D / Venus / SPIR-V command stream. -/
def encodeVirtioSubmit3dHdr (hdr : VirtioGpuCtrlHdr) (cmdBytes : UInt32) : ByteArray :=
  ByteArray.mk (encodeVirtioCtrlHdrBytes hdr ++ putU32LE cmdBytes).toArray

/-- Decodes an exact 28-byte little-endian `struct virtio_gpu_cmd_submit` header, returning
`(hdr, cmdBytes)` and failing closed on any size mismatch. -/
def decodeVirtioSubmit3dHdr (bs : ByteArray) : Option (VirtioGpuCtrlHdr × UInt32) :=
  if bs.size == virtioSubmit3dHdrSize then
    match decodeVirtioCtrlHdrPrefix bs.data.toList with
    | none => none
    | some (hdr, rest) =>
      match getU32LE rest with
      | some (cmdBytes, []) => some (hdr, cmdBytes)
      | _ => none
  else
    none

/-! ### VirtIO-GPU Machine-Checked Theorems -/

private theorem getU32LE_putU32LE (v : UInt32) (rest : List UInt8) :
    getU32LE (putU32LE v ++ rest) = some (v, rest) := by
  simp only [putU32LE, List.cons_append, List.nil_append, getU32LE]
  congr 1; congr 1
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  simp only [UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 65536 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 < 256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem getU64LE_putU64LE (v : UInt64) (rest : List UInt8) :
    getU64LE (putU64LE v ++ rest) = some (v, rest) := by
  unfold putU64LE getU64LE
  rw [List.append_assoc, getU32LE_putU32LE]
  dsimp only
  rw [getU32LE_putU32LE]
  dsimp only
  congr 1; congr 1
  apply UInt64.toNat_inj.mp
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  simp only [UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 4294967296 < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 4294967296 < 4294967296)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem decodeVirtioCtrlHdrPrefix_encode (h : VirtioGpuCtrlHdr) (rest : List UInt8) :
    decodeVirtioCtrlHdrPrefix (encodeVirtioCtrlHdrBytes h ++ rest) = some (h, rest) := by
  rcases h with ⟨cmdType, flags, fenceId, ctxId, ringIdx, pad0, pad1, pad2⟩
  unfold encodeVirtioCtrlHdrBytes decodeVirtioCtrlHdrPrefix
  simp only [List.append_assoc, getU32LE_putU32LE, getU64LE_putU64LE,
    List.cons_append, List.nil_append]

theorem encodeVirtioCtrlHdr_size (h : VirtioGpuCtrlHdr) :
    (encodeVirtioCtrlHdr h).size = 24 := by
  simp [encodeVirtioCtrlHdr, ByteArray.size, encodeVirtioCtrlHdrBytes, putU32LE, putU64LE]

theorem decodeVirtioCtrlHdr_rejects_wrong_size (bs : ByteArray) (h : bs.size ≠ 24) :
    decodeVirtioCtrlHdr bs = none := by
  unfold decodeVirtioCtrlHdr
  have hbeq : (bs.size == virtioCtrlHdrSize) = false := beq_false_of_ne h
  simp [hbeq]

theorem decodeVirtioCtrlHdr_encodeVirtioCtrlHdr (h : VirtioGpuCtrlHdr) :
    decodeVirtioCtrlHdr (encodeVirtioCtrlHdr h) = some h := by
  unfold decodeVirtioCtrlHdr
  rw [encodeVirtioCtrlHdr_size]
  simp only [virtioCtrlHdrSize, beq_self_eq_true, ↓reduceIte]
  have hdata : (encodeVirtioCtrlHdr h).data.toList = encodeVirtioCtrlHdrBytes h ++ [] := by
    simp [encodeVirtioCtrlHdr]
  rw [hdata, decodeVirtioCtrlHdrPrefix_encode]

theorem encodeVirtioSubmit3dHdr_size (h : VirtioGpuCtrlHdr) (n : UInt32) :
    (encodeVirtioSubmit3dHdr h n).size = 28 := by
  simp [encodeVirtioSubmit3dHdr, ByteArray.size, encodeVirtioCtrlHdrBytes, putU32LE, putU64LE]

theorem decodeVirtioSubmit3dHdr_encodeVirtioSubmit3dHdr (h : VirtioGpuCtrlHdr) (n : UInt32) :
    decodeVirtioSubmit3dHdr (encodeVirtioSubmit3dHdr h n) = some (h, n) := by
  unfold decodeVirtioSubmit3dHdr
  rw [encodeVirtioSubmit3dHdr_size]
  simp only [virtioSubmit3dHdrSize, beq_self_eq_true, ↓reduceIte]
  have hdata :
      (encodeVirtioSubmit3dHdr h n).data.toList =
      encodeVirtioCtrlHdrBytes h ++ (putU32LE n ++ []) := by
    simp [encodeVirtioSubmit3dHdr]
  rw [hdata, decodeVirtioCtrlHdrPrefix_encode]
  dsimp only
  rw [getU32LE_putU32LE]

end IxOS.GpuHw
