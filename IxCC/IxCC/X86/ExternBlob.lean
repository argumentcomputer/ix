import IxCC.X86.Table.Rows
import IxCC.Crypto.B2M16

/-!
# Generic Argument-Carrying FFI Blobs & `.ixffi` Wire Codec (`IxCC.X86.ExternBlob`)

Open, enum-free machine-code external-call descriptor and canonical wire codec
for Ix 0.6 Argument-Carrying FFI (`AccFfi`):

- **`ExternAbi`**: 21-byte System V AMD64 calling-convention, stack-depth, ISA
  feature mask, and constant-time contract — **byte-for-byte identical** to
  `IxCC.Argument.AccFfi.ExternAbi`.
- **`ExternBlob`**: arbitrary position-independent x86-64 leaf machine-code blob
  `(symbolName, codeBytes, retOffset, abi, codeHash64)` with zero closed kernel
  enumeration. Non-empty code bytes are represented structurally (`codeHead :: codeTail`)
  so `size_pos` holds unconditionally while `wellFormed` checks `size < 65536`,
  `retOffset < size`, `codeBytes[retOffset]? == some 0xC3`, `abi.wfBool`, modeled
  ISA feature bits, and 64-byte `codeHash64`.
- **`AccFfiClaim` (`[0xE8, 0x11, 0x00, 0x06]`) & `AccFfiArtifact` (`.ixffi`,
  `[0xE9, 0x17, 0x00, 0x06]`)**: standalone pure-Lean canonical codecs over
  `IxCC.Crypto.B2M16` (zero `Ix` imports, zero circularity) matching
  `IxCCArgument.AccFfi.{Claim,Codec}` byte-for-byte, with proved round-trip,
  canonicality, injectivity, and fail-closed rejection on bad hash/header/envelope.
- **`ExternTable`**: open registry of certified external blobs queried by
  `(specConstAddr?, declName?, isaFeatureMask)` at compile time.
-/

set_option autoImplicit false

namespace IxCC.X86

open IxCC.Crypto.B2M16

/-! ## Wire Constants & ISA Feature Masks (Byte-Identical to `IxCCArgument.AccFfi`) -/

/-- Four-byte magic + `IxVersion` header for `AccFfiClaim`: `[0xE8, 0x11, 0x00, 0x06]`. -/
def accFfiClaimMagicList : List UInt8 := [0xE8, 0x11, 0x00, 0x06]

/-- Four-byte magic + `IxVersion` header for `AccFfiClaim` as a `ByteArray`. -/
def accFfiClaimMagic : ByteArray := ⟨accFfiClaimMagicList.toArray⟩

/-- Four-byte magic + `IxVersion` header for `AccFfiArtifact` (`.ixffi`): `[0xE9, 0x17, 0x00, 0x06]`. -/
def accFfiArtifactMagicList : List UInt8 := [0xE9, 0x17, 0x00, 0x06]

/-- Four-byte magic + `IxVersion` header for `AccFfiArtifact` as a `ByteArray`. -/
def accFfiArtifactMagic : ByteArray := ⟨accFfiArtifactMagicList.toArray⟩

/-- Exclusive upper bound for 32-bit unsigned wire lengths. -/
def accFfiU32Limit : Nat := 2 ^ 32

/-- Exclusive upper bound for 64-bit unsigned wire lengths. -/
def accFfiU64Limit : Nat := 2 ^ 64

/-- Exclusive upper bound on inline `ExternBlob` machine-code size (64 KiB). -/
def externBlobMaxBytes : Nat := 65536

/-- Minimum byte length of a non-header-only Pure-`v7` STARK envelope (`> 141` B). -/
def v7StarkHeaderBytes : Nat := 141

/-- Bitmask for each modeled `X86.IsaTier` in a 64-bit feature set
(bit-for-bit identical to `(IxCC.Xv.Select.IsaTarget.tierBit t).toUInt64`). -/
def isaTierBit64 : IsaTier → UInt64
  | .base => 0
  | .ssse3 => 0x00000001
  | .sse42 => 0x00000002
  | .aesni => 0x00000004
  | .pclmulqdq => 0x00000008
  | .abm => 0x00000010
  | .bmi1 => 0x00000020
  | .bmi2 => 0x00000040
  | .adx => 0x00000080
  | .avx2 => 0x00000100
  | .avx512f => 0x00000200
  | .avx512cd => 0x00000400
  | .avx512bw => 0x00000800
  | .avx512dq => 0x00001000
  | .avx512vl => 0x00002000
  | .avx512vbmi => 0x00004000
  | .avx512vbmi2 => 0x00008000
  | .avx512bitalg => 0x00010000
  | .avx512vpopcntdq => 0x00020000
  | .avx512vnni => 0x00040000
  | .avx512ifma => 0x00080000
  | .gfni => 0x00100000
  | .vaes => 0x00200000
  | .vpclmulqdq => 0x00400000
  | .shani => 0x00800000

/-- True iff `mask` authorizes hardware ISA tier `t` (bit-identical to
`IxCC.Argument.AccFfi.isaTierAllowed`). -/
def isaTierAllowed (mask : UInt64) (t : IsaTier) : Bool :=
  (isaTierBit64 t &&& (~~~mask)) == 0

theorem isaTierAllowed_base (mask : UInt64) : isaTierAllowed mask .base = true := by
  simp [isaTierAllowed, isaTierBit64]

/-- Portable x86-64 baseline feature mask (`0`). -/
def isaMaskBase : UInt64 := 0

/-- BMI2 feature mask (`0x00000040`). -/
def isaMaskBmi2 : UInt64 := 0x00000040

/-- BMI2 + ADX feature mask (`0x000000C0`). -/
def isaMaskAdxBmi2 : UInt64 := 0x000000C0

/-- Modern desktop/cloud feature mask (`0x000001FF`, Broadwell+ / Zen 1+). -/
def isaMaskModern : UInt64 := 0x000001FF

/-- AVX-512 NTT kernel feature mask (`bmi2 | avx512f | avx512dq | avx512vl = 0x00003240`). -/
def isaMaskAvx512Ntt : UInt64 := 0x00003240

/-- Full modeled x86-64 + AVX-512 feature mask (`0x00FFFFFF`). -/
def isaMaskAvx512 : UInt64 := 0x00FFFFFF

/-- Valid non-empty ELF symbol name (UTF-8 without embedded NUL bytes, `< 2^32` bytes). -/
def validExternSymbolName (s : String) : Bool :=
  !s.isEmpty && !(s.toUTF8.data.toList.contains 0) && decide (s.toUTF8.size < accFfiU32Limit)

theorem validExternSymbolName_eq (s : String) :
    validExternSymbolName s =
      (!s.isEmpty && !(s.toUTF8.data.contains 0) && decide (s.toUTF8.size < accFfiU32Limit)) := by
  simp only [validExternSymbolName, Array.contains_toList]

/-! ## System V AMD64 External ABI Contract (`ExternAbi`) -/

/-- System V AMD64 calling-convention, stack, ISA, and constant-time contract
declared by an Argument-Carrying FFI (`AccFfi`) external machine-code blob. -/
structure ExternAbi where
  /-- Number of integer/pointer arguments passed in SysV GPRs (`0..6`: `rdi..r9`). -/
  regArity : UInt8
  /-- Bitmask of SysV argument GPRs consumed (`bit 0 = rdi .. bit 5 = r9`, `< 64`). -/
  argRegMask : UInt8
  /-- Optional number of 8-byte stack parameter words passed via `outArgs` with `r9 := rsp`. -/
  stackParamWords : UInt8 := 0
  /-- Number of return registers (`0` = void, `1` = `rax`, `2` = `rax:rdx`). -/
  retRegs : UInt8 := 1
  /-- Upper bound on stack frame bytes allocated below entry `rsp` (multiple of 8). -/
  maxStackBytes : UInt64
  /-- Required hardware ISA feature bits (`isaTierBit64`). -/
  isaFeatureMask : UInt64
  /-- Whether constant-time execution (`X86.Ct`) is required/certified for this blob. -/
  ctRequired : Bool := false
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited, Hashable

namespace ExternAbi

/-- Popcount of the low 6 SysV argument GPR bits (`bit 0 = rdi .. bit 5 = r9`). -/
def popcount6 (mask : UInt8) : Nat :=
  let m := mask.toNat
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) + ((m / 32) % 2)

/-- Upper bound on supported 8-byte stack parameter words (`≤ 16`, i.e., `≤ 128 B`). -/
def maxStackParamWords : Nat := 16

/-- Canonical wire well-formedness predicate for `ExternAbi` (matching
`IxCC.Argument.AccFfi.ExternAbi.wf` field-for-field). -/
def wf (abi : ExternAbi) : Prop :=
  abi.regArity.toNat ≤ 6 ∧
  abi.argRegMask.toNat < 64 ∧
  abi.argRegMask.toNat < 2 ^ abi.regArity.toNat ∧
  popcount6 abi.argRegMask = abi.regArity.toNat ∧
  abi.stackParamWords.toNat ≤ maxStackParamWords ∧
  abi.retRegs.toNat ≤ 2 ∧
  abi.maxStackBytes.toNat % 8 = 0

/-- Decidable check corresponding to `ExternAbi.wf`. -/
def wfBool (abi : ExternAbi) : Bool :=
  decide (abi.regArity.toNat ≤ 6) &&
  decide (abi.argRegMask.toNat < 64) &&
  decide (abi.argRegMask.toNat < 2 ^ abi.regArity.toNat) &&
  (popcount6 abi.argRegMask == abi.regArity.toNat) &&
  decide (abi.stackParamWords.toNat ≤ maxStackParamWords) &&
  decide (abi.retRegs.toNat ≤ 2) &&
  (abi.maxStackBytes.toNat % 8 == 0)

theorem wfBool_eq_true_iff (abi : ExternAbi) :
    abi.wfBool = true ↔ abi.wf := by
  unfold wfBool wf
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Whether `Stacking.Emit` emits `mov r9, rsp` immediately before `call` to pass
the outgoing stack parameter block (`outArg 0 .. stackParamWords - 1`) in `r9`. -/
def usesParPtr (abi : ExternAbi) : Bool :=
  abi.stackParamWords != 0

/-- Whether the blob uses the 6-register (`48`-byte) callee-saved push/pop prologue. -/
def usesPush6 (abi : ExternAbi) : Bool :=
  abi.maxStackBytes == 48

/-- Number of internal-ABI arguments passed to `Xv.Inst.externCall`:
when `stackParamWords = 0`, `regArity`; when `stackParamWords > 0`, the 7 register
slots (`rdi..r10`, with `r9 := rsp`) plus `stackParamWords` outgoing stack slots. -/
def arity (abi : ExternAbi) : Nat :=
  if abi.stackParamWords == 0 then abi.regArity.toNat
  else 7 + abi.stackParamWords.toNat

/-- Number of return values bound in `rax` / `rax:rdx`. -/
def results (abi : ExternAbi) : Nat :=
  abi.retRegs.toNat

/-- Low 24 modeled ISA feature bits (`0x00FFFFFF`), aligned with `IsaTarget.featureMask`. -/
def modeledFeatureMask32 (abi : ExternAbi) : UInt32 :=
  abi.isaFeatureMask.toUInt32 &&& 0x00FFFFFF

/-- Default SysV `argRegMask` for `k ≤ 6` register arguments (`(1 <<< k) - 1`). -/
def defaultArgRegMask (regArity : UInt8) : UInt8 :=
  UInt8.ofNat ((1 <<< min regArity.toNat 6) - 1)

end ExternAbi

/-! ## Generic Open External Machine-Code Blob (`ExternBlob`) -/

/-- Open, generic certified x86-64 machine-code leaf blob executed by
`X86.Terminator.externBlob` and invoked via `Xv.Inst.externCall`.

Non-empty machine code is stored structurally as `(codeHead, codeTail)` so
`0 < b.size` holds unconditionally without requiring a closed kernel enum. -/
structure ExternBlob where
  /-- Exported ELF / diagnostic symbol name (non-empty NUL-free UTF-8). -/
  symbolName : String
  /-- First machine-code byte (`codeBytes[0]`). -/
  codeHead : UInt8
  /-- Remaining machine-code bytes (`codeBytes[1..]`). -/
  codeTail : List UInt8
  /-- Byte offset of the sole final `ret` (`0xC3`) instruction inside `codeBytes`. -/
  retOffset : Nat
  /-- SysV calling-convention, stack bound, ISA mask, and constant-time contract. -/
  abi : ExternAbi
  /-- 64-byte `B2M16(codeBytes)` content digest. -/
  codeHash64 : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited, Hashable

namespace ExternBlob

/-- Complete machine-code byte list of `b` (always non-empty). -/
def bytesList (b : ExternBlob) : List UInt8 :=
  b.codeHead :: b.codeTail

/-- Complete machine-code `ByteArray` of `b`. -/
def bytes (b : ExternBlob) : ByteArray :=
  ⟨b.bytesList.toArray⟩

/-- Byte length of `b.bytesList` (always `≥ 1`). -/
def size (b : ExternBlob) : Nat :=
  b.bytesList.length

/-- Diagnostic / symbol name of `b`. -/
def name (b : ExternBlob) : String :=
  b.symbolName

/-- Internal-ABI argument count of `b`. -/
def arity (b : ExternBlob) : Nat :=
  b.abi.arity

/-- Return register count of `b` (`≤ 2` when `b.wellFormed`). -/
def results (b : ExternBlob) : Nat :=
  b.abi.results

/-- Whether `Stacking.Emit` emits `mov r9, rsp` immediately before `call`. -/
def usesParPtr (b : ExternBlob) : Bool :=
  b.abi.usesParPtr

/-- Whether `b` uses the 48-byte (`push6`) callee-saved prologue. -/
def usesPush6 (b : ExternBlob) : Bool :=
  b.abi.usesPush6

/-- Low 24 modeled ISA feature bits (`IsaTarget.featureMask` encoding). -/
def featureMask (b : ExternBlob) : UInt32 :=
  b.abi.modeledFeatureMask32

/-- Deterministic numeric bucket tag for `X86.BlockSharing`. -/
def tag (b : ExternBlob) : Nat :=
  b.size + 31 * b.retOffset + 97 * (b.codeHash64.headD 0).toNat + 257 * b.codeHead.toNat

/-- Construct an `ExternBlob` whose `codeHash64` is definitionally `B2M16(codeHead :: codeTail)`,
allowing `wellFormed` (including `hashMatches`) to be proved in `O(1)` without kernel reduction of
`BLAKE2b` while still enforcing exact runtime `B2M16` hash verification on every arbitrary blob. -/
def mkHashed (symbolName : String) (codeHead : UInt8) (codeTail : List UInt8)
    (retOffset : Nat) (abi : ExternAbi) : ExternBlob :=
  let bs : ByteArray := ⟨(codeHead :: codeTail).toArray⟩
  { symbolName, codeHead, codeTail, retOffset, abi,
    codeHash64 := (AddressV1.b2m16Pure bs).hash.data.toList }

/-- Construct an `ExternBlob` from a non-empty `List UInt8`, computing its canonical
64-byte `B2M16` digest if `codeHash64? = none`. -/
def ofBytesList? (symbolName : String) (code : List UInt8) (retOffset : Nat)
    (abi : ExternAbi) (codeHash64? : Option (List UInt8) := none) : Option ExternBlob :=
  match code with
  | [] => none
  | h :: t =>
      let hash64 := match codeHash64? with
        | some hs => hs
        | none => (AddressV1.b2m16Pure ⟨(h :: t).toArray⟩).hash.data.toList
      some { symbolName, codeHead := h, codeTail := t, retOffset, abi, codeHash64 := hash64 }

/-- Construct an `ExternBlob` from a non-empty `ByteArray`. -/
def ofByteArray? (symbolName : String) (code : ByteArray) (retOffset : Nat)
    (abi : ExternAbi) (codeHash64? : Option ByteArray := none) : Option ExternBlob :=
  ofBytesList? symbolName code.data.toList retOffset abi (codeHash64?.map fun h => h.data.toList)

/-- Check that `b.codeHash64` equals `B2M16(b.bytes)` byte-for-byte. -/
def hashMatches (b : ExternBlob) : Bool :=
  (rootFast b.bytes).toByteList == b.codeHash64

/-- The rechecker reads the original bytes by offset and compares all
64 digest bytes in list form. Its decision agrees with the address API
for every blob, including malformed or wrongly sized expected hashes. -/
theorem hashMatches_eq (b : ExternBlob) :
    b.hashMatches = ((AddressV1.b2m16Pure b.bytes).hash.data.toList == b.codeHash64) := by
  rw [hashMatches, Digest64.toByteList_eq, ← root_eq_fast]
  rfl

/-- Exact byte-for-byte match on `(codeBytes, retOffset, abi, codeHash64)` (ignoring
unauthenticated display `symbolName`). -/
def matchesCodeAndAbi (a b : ExternBlob) : Bool :=
  a.codeHead == b.codeHead &&
  a.codeTail == b.codeTail &&
  a.retOffset == b.retOffset &&
  a.abi == b.abi &&
  a.codeHash64 == b.codeHash64

/-- Structural well-formedness gate enforced by `X86.Terminator.wellFormed` and
`Xv.Validate.Check`: bounded size (`1 .. 65535`), valid `retOffset` pointing to `0xC3`,
well-formed `ExternAbi` with modeled ISA bits only (`≤ 0x00FFFFFF`), valid symbol name,
and 64-byte `codeHash64` matching `B2M16(b.bytes)`. -/
def wellFormed (b : ExternBlob) : Bool :=
  decide (b.size < externBlobMaxBytes) &&
  decide (b.retOffset < b.size) &&
  (b.bytesList[b.retOffset]? == some 0xC3) &&
  b.abi.wfBool &&
  ((b.abi.isaFeatureMask &&& (~~~isaMaskAvx512)) == 0) &&
  (b.codeHash64.length == 64) &&
  validExternSymbolName b.symbolName &&
  b.hashMatches

theorem size_pos (b : ExternBlob) : 0 < b.size := by
  simp [size, bytesList]

theorem bytes_size (b : ExternBlob) : b.bytes.size = b.size := by
  simp [bytes, size, ByteArray.size]

theorem size_lt_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.size < externBlobMaxBytes := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

theorem retOffset_lt_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.retOffset < b.size := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

theorem retByte_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.bytesList[b.retOffset]? = some 0xC3 := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

theorem abi_wf_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.abi.wf := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true] at h
  exact (ExternAbi.wfBool_eq_true_iff b.abi).mp h.1.1.1.1.2

theorem results_le_two_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.results ≤ 2 :=
  (abi_wf_of_wf h).2.2.2.2.2.1

theorem isaMask_modeled_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    (b.abi.isaFeatureMask &&& (~~~isaMaskAvx512)) = 0 := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem codeHash64_length_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.codeHash64.length = 64 := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem hashMatches_of_wf {b : ExternBlob} (h : b.wellFormed = true) :
    b.hashMatches = true := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem mkHashed_hashMatches (sym : String) (h : UInt8) (t : List UInt8)
    (retOff : Nat) (abi : ExternAbi) :
    (mkHashed sym h t retOff abi).hashMatches = true := by
  rw [hashMatches_eq]
  unfold bytes bytesList mkHashed
  dsimp only
  exact beq_self_eq_true _

theorem mkHashed_codeHash64_length (sym : String) (h : UInt8) (t : List UInt8)
    (retOff : Nat) (abi : ExternAbi) :
    (mkHashed sym h t retOff abi).codeHash64.length = 64 := by
  have hsz : (AddressV1.b2m16Pure ⟨(h :: t).toArray⟩).hash.size = 64 :=
    AddressV1.b2m16Pure_size _
  unfold mkHashed
  dsimp only
  generalize AddressV1.b2m16Pure ⟨(h :: t).toArray⟩ = dig at hsz ⊢
  rw [Array.length_toList]
  exact hsz

/-- Prove `wellFormed = true` (including `codeHash64.length = 64` and `hashMatches = true`) for a
`mkHashed` blob by checking only the structural fields without kernel-reducing `BLAKE2b`. -/
theorem mkHashed_wellFormed_of_parts (sym : String) (h : UInt8) (t : List UInt8)
    (retOff : Nat) (abi : ExternAbi)
    (hrest :
      (decide ((h :: t).length < externBlobMaxBytes) &&
       decide (retOff < (h :: t).length) &&
       ((h :: t)[retOff]? == some 0xC3) &&
       abi.wfBool &&
       ((abi.isaFeatureMask &&& (~~~isaMaskAvx512)) == 0) &&
       validExternSymbolName sym) = true) :
    (mkHashed sym h t retOff abi).wellFormed = true := by
  unfold wellFormed
  rw [mkHashed_hashMatches, mkHashed_codeHash64_length]
  unfold size bytesList mkHashed
  dsimp only
  simp only [Bool.and_eq_true, beq_self_eq_true, and_true] at hrest ⊢
  exact ⟨⟨⟨⟨⟨hrest.1.1.1.1.1, hrest.1.1.1.1.2⟩, hrest.1.1.1.2⟩, hrest.1.1.2⟩, hrest.1.2⟩, hrest.2⟩

theorem wellFormed_false_of_not_hashMatches {b : ExternBlob} (h : b.hashMatches = false) :
    b.wellFormed = false := by
  unfold wellFormed
  simp [h]

end ExternBlob

/-! ## Standalone Canonical `.ixffi` Wire Codec (Byte-Identical to `IxCCArgument.AccFfi`) -/

/-- Canonical Argument-Carrying FFI claim (`[0xE8, 0x11, 0x00, 0x06]`), matching
`IxCC.Argument.AccFfi.AccFfiClaim` field-for-field and byte-for-byte with zero `Ix` imports. -/
structure AccFfiClaim where
  /-- 64-byte `B2M16` Ixon content address of the pure Lean specification `f`. -/
  specConstAddr : ByteArray
  /-- Exported ELF64 symbol name (non-empty NUL-free UTF-8). -/
  symbolName : String
  /-- 64-byte `B2M16` hash of `codeBytes`. -/
  codeHash64 : ByteArray
  /-- Byte offset of the sole final `ret` (`0xC3`) instruction in `codeBytes`. -/
  retOffset : Nat
  /-- SysV x86-64 ABI, stack bound, ISA mask, and constant-time contract. -/
  abi : ExternAbi
  /-- 64-byte specification digest (`ClaimContext.spec`). -/
  specDigest : ByteArray
  /-- 64-byte role-binding digest (`ClaimContext.binding`). -/
  roleBinding : ByteArray
  /-- 64-byte Ixon content address of the proved refinement theorem. -/
  refinementTheoremAddr : ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- Canonical wire well-formedness predicate for `AccFfiClaim`. -/
def AccFfiClaim.wf (c : AccFfiClaim) : Prop :=
  c.specConstAddr.size = 64 ∧
  validExternSymbolName c.symbolName = true ∧
  c.codeHash64.size = 64 ∧
  c.retOffset < accFfiU64Limit ∧
  c.abi.wf ∧
  c.specDigest.size = 64 ∧
  c.roleBinding.size = 64 ∧
  c.refinementTheoremAddr.size = 64

/-- Decidable check corresponding to `AccFfiClaim.wf`. -/
def AccFfiClaim.wfBool (c : AccFfiClaim) : Bool :=
  (c.specConstAddr.size == 64) &&
  validExternSymbolName c.symbolName &&
  (c.codeHash64.size == 64) &&
  decide (c.retOffset < accFfiU64Limit) &&
  c.abi.wfBool &&
  (c.specDigest.size == 64) &&
  (c.roleBinding.size == 64) &&
  (c.refinementTheoremAddr.size == 64)

theorem AccFfiClaim.wfBool_eq_true_iff (c : AccFfiClaim) :
    c.wfBool = true ↔ c.wf := by
  unfold wfBool wf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ExternAbi.wfBool_eq_true_iff, and_assoc]

/-- Self-contained Argument-Carrying FFI artifact (`.ixffi`, `[0xE9, 0x17, 0x00, 0x06]`). -/
structure AccFfiArtifact where
  claim : AccFfiClaim
  codeBytes : ByteArray
  starkEnvelope : ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- Canonical wire well-formedness predicate for `AccFfiArtifact`. -/
def AccFfiArtifact.wf (a : AccFfiArtifact) : Prop :=
  a.claim.wf ∧
  a.codeBytes.size < accFfiU64Limit ∧
  a.starkEnvelope.size < accFfiU64Limit

/-- Structural wire pre-check ONLY: true iff `env` carries a non-header-only Pure-`v7`
(`F9 00` transparent or `F9 02` ZK) tag and `size > 141` B.
**SECURITY:** This does NOT cryptographically verify the Pure-`v7` STARK proof or VK pin;
standalone `IxCC` MUST reject unverified external `.ixffi` blobs on grounded routes and
direct callers to `IxCCArgument.AccFfi.verifyAccFfiProduction`. -/
def isNonEmptyV7StarkEnvelope (env : ByteArray) : Bool :=
  env.size > v7StarkHeaderBytes &&
  env[0]? == some 0xF9 &&
  (env[1]? == some 0x00 || env[1]? == some 0x02)

/-! ### Low-Level Exact List-Byte Primitives (Identical to `IxCCArgument.AccFfi.Codec`) -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

def encNatLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: encNatLE k (n / 256)

def decNatLE : Nat → List UInt8 → Except String (Nat × List UInt8)
  | 0, bs => .ok (0, bs)
  | _ + 1, [] => .error "acc-ffi codec: truncated integer"
  | k + 1, b :: rest => do
      let (hi, tail) ← decNatLE k rest
      .ok (b.toNat + 256 * hi, tail)

theorem decNatLE_encNatLE : ∀ (k n : Nat) (suf : List UInt8),
    n < 256 ^ k → decNatLE k (encNatLE k n ++ suf) = .ok (n, suf)
  | 0, n, suf, hlt => by
      have hn : n = 0 := by simp at hlt; omega
      subst hn; rfl
  | k + 1, n, suf, hlt => by
      simp only [encNatLE, List.cons_append, decNatLE, bind, Except.bind]
      have hdiv : n / 256 < 256 ^ k := by rw [Nat.pow_succ'] at hlt; omega
      rw [decNatLE_encNatLE k (n / 256) suf hdiv]
      simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
      have hmod : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
        simp [Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 256))]
      rw [hmod]; omega

theorem decNatLE_canonical : ∀ (k : Nat) {bs tail : List UInt8} {n : Nat},
    decNatLE k bs = .ok (n, tail) →
    n < 256 ^ k ∧ bs = encNatLE k n ++ tail
  | 0, bs, tail, n, h => by
      simp only [decNatLE, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by decide, rfl⟩
  | _ + 1, [], _, _, h => by simp [decNatLE] at h
  | k + 1, b :: rest, tail, n, h => by
      unfold decNatLE at h
      obtain ⟨⟨hi, t'⟩, hd, h⟩ := except_bind_ok h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hhi, hrest⟩ := decNatLE_canonical k hd
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hlt : b.toNat + 256 * hi < 256 ^ (k + 1) := by rw [Nat.pow_succ']; omega
      refine ⟨hlt, ?_⟩
      simp only [encNatLE, List.cons_append]
      have hmod : UInt8.ofNat ((b.toNat + 256 * hi) % 256) = b := by
        have h1 : (b.toNat + 256 * hi) % 256 = b.toNat := by omega
        rw [h1, UInt8.ofNat_toNat]
      have hdiv : (b.toNat + 256 * hi) / 256 = hi := by omega
      rw [hmod, hdiv, hrest]

private def encU8 (b : UInt8) : List UInt8 := [b]

private def decU8 : List UInt8 → Except String (UInt8 × List UInt8)
  | [] => .error "acc-ffi codec: unexpected end of input"
  | b :: rest => .ok (b, rest)

private theorem decU8_canonical {bs tail : List UInt8} {b : UInt8}
    (h : decU8 bs = .ok (b, tail)) : bs = b :: tail := by
  cases bs with
  | nil => simp [decU8] at h
  | cons x xs =>
      simp only [decU8, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl

private def encBool (b : Bool) : List UInt8 := [if b then 0x01 else 0x00]

private def decBool : List UInt8 → Except String (Bool × List UInt8)
  | 0x00 :: rest => .ok (false, rest)
  | 0x01 :: rest => .ok (true, rest)
  | [] => .error "acc-ffi codec: truncated bool"
  | _ :: _ => .error "acc-ffi codec: invalid bool tag"

private theorem decBool_encBool (b : Bool) (suf : List UInt8) :
    decBool (encBool b ++ suf) = .ok (b, suf) := by
  cases b <;> rfl

private theorem decBool_canonical {bs tail : List UInt8} {b : Bool}
    (h : decBool bs = .ok (b, tail)) : bs = encBool b ++ tail := by
  cases bs with
  | nil => simp [decBool] at h
  | cons x xs =>
      unfold decBool at h
      split at h
      · rename_i tail' heq
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact heq
      · rename_i tail' heq
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact heq
      · cases h
      · cases h

private def encU64 (v : UInt64) : List UInt8 := encNatLE 8 v.toNat

private def decU64 (bs : List UInt8) : Except String (UInt64 × List UInt8) := do
  let (n, rest) ← decNatLE 8 bs
  .ok (UInt64.ofNat n, rest)

private theorem decU64_encU64 (v : UInt64) (suf : List UInt8) :
    decU64 (encU64 v ++ suf) = .ok (v, suf) := by
  unfold decU64 encU64
  have hlt : v.toNat < 256 ^ 8 := by
    have := v.toNat_lt_size; simp only [UInt64.size] at this; omega
  simp only [bind, Except.bind, decNatLE_encNatLE 8 v.toNat suf hlt, UInt64.ofNat_toNat]

private theorem decU64_canonical {bs tail : List UInt8} {v : UInt64}
    (h : decU64 bs = .ok (v, tail)) : bs = encU64 v ++ tail := by
  unfold decU64 at h
  obtain ⟨⟨n, t'⟩, hd, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hlt, hbs⟩ := decNatLE_canonical 8 hd
  have htn : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  simp only [encU64, htn]
  exact hbs

private def decExactBytes (n : Nat) (bs : List UInt8) : Except String (ByteArray × List UInt8) :=
  if bs.length < n then
    .error "acc-ffi codec: truncated byte slice"
  else
    .ok (⟨(bs.take n).toArray⟩, bs.drop n)

private theorem decExactBytes_append (a : ByteArray) (suf : List UInt8) :
    decExactBytes a.size (a.data.toList ++ suf) = .ok (a, suf) := by
  unfold decExactBytes
  have ha : a.data.toList.length = a.size := by rw [Array.length_toList]; rfl
  have hlen : (a.data.toList ++ suf).length = a.size + suf.length := by
    rw [List.length_append, ha]
  have hnotlt : ¬ (a.data.toList ++ suf).length < a.size := by omega
  have htake : (a.data.toList ++ suf).take a.size = a.data.toList := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (a.data.toList ++ suf).drop a.size = suf := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  simp only [hnotlt, ↓reduceIte, htake, hdrop]

private theorem decExactBytes64_append {a : ByteArray} (hsz : a.size = 64) (suf : List UInt8) :
    decExactBytes 64 (a.data.toList ++ suf) = .ok (a, suf) := by
  rw [← hsz]; exact decExactBytes_append a suf

private theorem decExactBytes_canonical {n : Nat} {bs tail : List UInt8} {a : ByteArray}
    (h : decExactBytes n bs = .ok (a, tail)) :
    a.size = n ∧ bs = a.data.toList ++ tail := by
  unfold decExactBytes at h
  split at h
  · cases h
  · rename_i hge
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : (bs.take n).length = n := by rw [List.length_take]; omega
    refine ⟨by change (bs.take n).toArray.size = n; rw [List.size_toArray]; exact hlen, ?_⟩
    simp [List.take_append_drop]

private def decMagic (pfx : List UInt8) (bs : List UInt8) : Except String (List UInt8) :=
  if bs.length < pfx.length then
    .error "acc-ffi codec: truncated magic header"
  else if bs.take pfx.length != pfx then
    .error "acc-ffi codec: invalid magic header"
  else
    .ok (bs.drop pfx.length)

private theorem decMagic_append (pfx suf : List UInt8) :
    decMagic pfx (pfx ++ suf) = .ok suf := by
  unfold decMagic
  simp

private theorem decMagic_canonical {pfx bs tail : List UInt8}
    (h : decMagic pfx bs = .ok tail) : bs = pfx ++ tail := by
  unfold decMagic at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i _ hne
      simp only [Except.ok.injEq] at h
      subst h
      have heq : bs.take pfx.length = pfx := by
        cases hbeq : (bs.take pfx.length == pfx) with
        | false => simp [bne, hbeq] at hne
        | true => exact beq_iff_eq.mp hbeq
      have hdrop : bs = bs.take pfx.length ++ bs.drop pfx.length := (List.take_append_drop pfx.length bs).symm
      rw [heq] at hdrop
      exact hdrop

def encSymbolName (s : String) : List UInt8 :=
  encNatLE 4 s.toUTF8.size ++ s.toUTF8.data.toList

def decSymbolName (bs : List UInt8) : Except String (String × List UInt8) := do
  let (len, rest1) ← decNatLE 4 bs
  let (raw, rest2) ← decExactBytes len rest1
  match String.fromUTF8? raw with
  | none => .error "acc-ffi codec: invalid UTF-8 symbolName"
  | some s =>
      if s.toUTF8 != raw then
        .error "acc-ffi codec: non-canonical UTF-8 symbolName"
      else if !validExternSymbolName s then
        .error "acc-ffi codec: empty or NUL-containing symbolName"
      else
        .ok (s, rest2)

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  change String.fromUTF8? s.toByteArray = some s
  simp [String.fromUTF8?, s.isValidUTF8]

private theorem decSymbolName_encSymbolName (s : String) (hval : validExternSymbolName s = true)
    (suf : List UInt8) :
    decSymbolName (encSymbolName s ++ suf) = .ok (s, suf) := by
  have hlt : s.toUTF8.size < 256 ^ 4 := by
    unfold validExternSymbolName at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    exact hval.2
  unfold decSymbolName encSymbolName
  rw [List.append_assoc]
  simp only [bind, Except.bind, decNatLE_encNatLE 4 s.toUTF8.size _ hlt,
    decExactBytes_append, fromUTF8?_toUTF8, bne_self_eq_false, hval,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem decSymbolName_canonical {bs tail : List UInt8} {s : String}
    (h : decSymbolName bs = .ok (s, tail)) :
    validExternSymbolName s = true ∧ bs = encSymbolName s ++ tail := by
  unfold decSymbolName at h
  obtain ⟨⟨len, r1⟩, hlen, h⟩ := except_bind_ok h
  obtain ⟨⟨raw, r2⟩, hraw, h⟩ := except_bind_ok h
  dsimp only at h
  cases hstr : String.fromUTF8? raw with
  | none => rw [hstr] at h; cases h
  | some s' =>
      rw [hstr] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hcan
        split at h
        · cases h
        · rename_i hval
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨hse, hre⟩ := h
          subst hse; subst hre
          have hrawEq : s'.toUTF8 = raw := by
            cases hb : (s'.toUTF8 == raw) with
            | true => exact beq_iff_eq.mp hb
            | false =>
                exfalso
                apply hcan
                change (!(s'.toUTF8 == raw)) = true
                rw [hb]; rfl
          have hval' : validExternSymbolName s' = true := by
            cases hv : validExternSymbolName s'
            · simp [hv] at hval
            · rfl
          obtain ⟨_, hbs⟩ := decNatLE_canonical 4 hlen
          obtain ⟨hsz, hr1⟩ := decExactBytes_canonical hraw
          refine ⟨hval', ?_⟩
          rw [hbs, hr1, ← hsz, ← hrawEq]
          simp [encSymbolName, List.append_assoc]

def encLenBytes64 (data : ByteArray) : List UInt8 :=
  encNatLE 8 data.size ++ data.data.toList

def decLenBytes64 (bs : List UInt8) : Except String (ByteArray × List UInt8) := do
  let (len, r1) ← decNatLE 8 bs
  decExactBytes len r1

private theorem decLenBytes64_encLenBytes64 (data : ByteArray) (hlt : data.size < accFfiU64Limit)
    (suf : List UInt8) :
    decLenBytes64 (encLenBytes64 data ++ suf) = .ok (data, suf) := by
  unfold decLenBytes64 encLenBytes64
  rw [List.append_assoc]
  have hlt' : data.size < 256 ^ 8 := by unfold accFfiU64Limit at hlt; omega
  simp only [bind, Except.bind, decNatLE_encNatLE 8 data.size _ hlt', decExactBytes_append]

private theorem decLenBytes64_canonical {bs tail : List UInt8} {data : ByteArray}
    (h : decLenBytes64 bs = .ok (data, tail)) :
    data.size < accFfiU64Limit ∧ bs = encLenBytes64 data ++ tail := by
  unfold decLenBytes64 at h
  obtain ⟨⟨len, r1⟩, hlen, h⟩ := except_bind_ok h
  obtain ⟨hlt, hbs⟩ := decNatLE_canonical 8 hlen
  obtain ⟨hsz, hr1⟩ := decExactBytes_canonical h
  refine ⟨by unfold accFfiU64Limit; omega, ?_⟩
  rw [hbs, hr1, ← hsz]
  simp [encLenBytes64, List.append_assoc]

/-- Canonical 21-byte encoding of `ExternAbi`. -/
def encAbiList (abi : ExternAbi) : List UInt8 :=
  encU8 abi.regArity ++
  encU8 abi.argRegMask ++
  encU8 abi.stackParamWords ++
  encU8 abi.retRegs ++
  encU64 abi.maxStackBytes ++
  encU64 abi.isaFeatureMask ++
  encBool abi.ctRequired

/-- Fail-closed decoder for `ExternAbi` enforcing `ExternAbi.wf`. -/
def decAbiList (bs : List UInt8) : Except String (ExternAbi × List UInt8) := do
  let (regArity, r1) ← decU8 bs
  let (argRegMask, r2) ← decU8 r1
  let (stackParamWords, r3) ← decU8 r2
  let (retRegs, r4) ← decU8 r3
  let (maxStackBytes, r5) ← decU64 r4
  let (isaFeatureMask, r6) ← decU64 r5
  let (ctRequired, r7) ← decBool r6
  let abi : ExternAbi := {
    regArity, argRegMask, stackParamWords, retRegs, maxStackBytes, isaFeatureMask, ctRequired
  }
  if !abi.wfBool then
    .error "acc-ffi codec: malformed ExternAbi"
  else
    .ok (abi, r7)

theorem decAbiList_encAbiList (abi : ExternAbi) (hwf : abi.wf) (suf : List UInt8) :
    decAbiList (encAbiList abi ++ suf) = .ok (abi, suf) := by
  have hwfB : abi.wfBool = true := (ExternAbi.wfBool_eq_true_iff abi).mpr hwf
  unfold decAbiList encAbiList
  simp only [encU8, List.append_assoc, List.cons_append, List.nil_append,
    decU8, bind, Except.bind, decU64_encU64, decBool_encBool, hwfB,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem decAbiList_canonical {bs tail : List UInt8} {abi : ExternAbi}
    (h : decAbiList bs = .ok (abi, tail)) :
    abi.wf ∧ bs = encAbiList abi ++ tail := by
  unfold decAbiList at h
  obtain ⟨⟨b0, r1⟩, h1, h⟩ := except_bind_ok h
  obtain ⟨⟨b1, r2⟩, h2, h⟩ := except_bind_ok h
  obtain ⟨⟨b2, r3⟩, h3, h⟩ := except_bind_ok h
  obtain ⟨⟨b3, r4⟩, h4, h⟩ := except_bind_ok h
  obtain ⟨⟨u0, r5⟩, h5, h⟩ := except_bind_ok h
  obtain ⟨⟨u1, r6⟩, h6, h⟩ := except_bind_ok h
  obtain ⟨⟨ct, r7⟩, h7, h⟩ := except_bind_ok h
  dsimp only at h
  split at h
  · cases h
  · rename_i hwfN
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    let ab : ExternAbi := {
      regArity := b0, argRegMask := b1, stackParamWords := b2,
      retRegs := b3, maxStackBytes := u0, isaFeatureMask := u1, ctRequired := ct
    }
    have hwfB : ab.wfBool = true := by
      cases hb : ab.wfBool
      · simp [ab, hb] at hwfN
      · rfl
    have hr1 := decU8_canonical h1
    have hr2 := decU8_canonical h2
    have hr3 := decU8_canonical h3
    have hr4 := decU8_canonical h4
    have hr5 := decU64_canonical h5
    have hr6 := decU64_canonical h6
    have hr7 := decBool_canonical h7
    refine ⟨(ExternAbi.wfBool_eq_true_iff ab).mp hwfB, ?_⟩
    rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
    simp [encAbiList, encU8, List.append_assoc]

/-- Canonical byte-list encoding of `AccFfiClaim` beginning with `[0xE8, 0x11, 0x00, 0x06]`. -/
def encClaimList (c : AccFfiClaim) : List UInt8 :=
  accFfiClaimMagicList ++
  c.specConstAddr.data.toList ++
  encSymbolName c.symbolName ++
  c.codeHash64.data.toList ++
  encNatLE 8 c.retOffset ++
  encAbiList c.abi ++
  c.specDigest.data.toList ++
  c.roleBinding.data.toList ++
  c.refinementTheoremAddr.data.toList

/-- Canonical `ByteArray` encoding of `AccFfiClaim`. -/
def encodeAccFfiClaim (c : AccFfiClaim) : ByteArray :=
  ⟨(encClaimList c).toArray⟩

/-- Canonical 64-byte `B2M16` commitment digest of `AccFfiClaim`, byte-identical to
`IxCC.Argument.AccFfi.AccFfiClaim.digest64`. -/
def AccFfiClaim.digest64 (c : AccFfiClaim) : ByteArray :=
  (AddressV1.b2m16Pure (encodeAccFfiClaim c)).hash

theorem AccFfiClaim.digest64_size (c : AccFfiClaim) : c.digest64.size = 64 :=
  AddressV1.b2m16Pure_size (encodeAccFfiClaim c)

/-- Fail-closed prefix decoder for `AccFfiClaim`. -/
def decClaimPrefix (bs : List UInt8) : Except String (AccFfiClaim × List UInt8) := do
  let r0 ← decMagic accFfiClaimMagicList bs
  let (specConstAddr, r1) ← decExactBytes 64 r0
  let (symbolName, r2) ← decSymbolName r1
  let (codeHash64, r3) ← decExactBytes 64 r2
  let (retOffset, r4) ← decNatLE 8 r3
  let (abi, r5) ← decAbiList r4
  let (specDigest, r6) ← decExactBytes 64 r5
  let (roleBinding, r7) ← decExactBytes 64 r6
  let (refinementTheoremAddr, r8) ← decExactBytes 64 r7
  .ok ({ specConstAddr, symbolName, codeHash64, retOffset, abi,
         specDigest, roleBinding, refinementTheoremAddr }, r8)

/-- Fail-closed exact decoder for `AccFfiClaim`. -/
def decodeAccFfiClaim (bytes : ByteArray) : Except String AccFfiClaim := do
  let (c, rest) ← decClaimPrefix bytes.data.toList
  if !rest.isEmpty then
    .error "acc-ffi codec: trailing bytes after AccFfiClaim"
  else
    .ok c

theorem decClaimPrefix_encClaimList (c : AccFfiClaim) (hwf : c.wf) (suf : List UInt8) :
    decClaimPrefix (encClaimList c ++ suf) = .ok (c, suf) := by
  obtain ⟨hspec, hsym, hcode, hret, habi, hsd, hrb, href⟩ := hwf
  have hret' : c.retOffset < 256 ^ 8 := by unfold accFfiU64Limit at hret; omega
  unfold decClaimPrefix encClaimList
  simp only [List.append_assoc, bind, Except.bind, decMagic_append]
  rw [decExactBytes64_append hspec]; dsimp only
  rw [decSymbolName_encSymbolName _ hsym]; dsimp only
  rw [decExactBytes64_append hcode]; dsimp only
  rw [decNatLE_encNatLE 8 c.retOffset _ hret']; dsimp only
  rw [decAbiList_encAbiList _ habi]; dsimp only
  rw [decExactBytes64_append hsd]; dsimp only
  rw [decExactBytes64_append hrb]; dsimp only
  rw [decExactBytes64_append href]

theorem decodeAccFfiClaim_encodeAccFfiClaim (c : AccFfiClaim) (hwf : c.wf) :
    decodeAccFfiClaim (encodeAccFfiClaim c) = .ok c := by
  unfold decodeAccFfiClaim encodeAccFfiClaim
  have h := decClaimPrefix_encClaimList c hwf []
  rw [List.append_nil] at h
  have hlist : (⟨(encClaimList c).toArray⟩ : ByteArray).data.toList = encClaimList c := rfl
  rw [hlist]
  simp only [bind, Except.bind, h]
  rfl

theorem decClaimPrefix_canonical {bs tail : List UInt8} {c : AccFfiClaim}
    (h : decClaimPrefix bs = .ok (c, tail)) :
    c.wf ∧ bs = encClaimList c ++ tail := by
  unfold decClaimPrefix at h
  obtain ⟨r0, hm, h⟩ := except_bind_ok h
  obtain ⟨⟨specConstAddr, r1⟩, h1, h⟩ := except_bind_ok h
  obtain ⟨⟨symbolName, r2⟩, h2, h⟩ := except_bind_ok h
  obtain ⟨⟨codeHash64, r3⟩, h3, h⟩ := except_bind_ok h
  obtain ⟨⟨retOffset, r4⟩, h4, h⟩ := except_bind_ok h
  obtain ⟨⟨abi, r5⟩, h5, h⟩ := except_bind_ok h
  obtain ⟨⟨specDigest, r6⟩, h6, h⟩ := except_bind_ok h
  obtain ⟨⟨roleBinding, r7⟩, h7, h⟩ := except_bind_ok h
  obtain ⟨⟨refinementTheoremAddr, r8⟩, h8, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hr0 := decMagic_canonical hm
  obtain ⟨hs1, hr1⟩ := decExactBytes_canonical h1
  obtain ⟨hs2, hr2⟩ := decSymbolName_canonical h2
  obtain ⟨hs3, hr3⟩ := decExactBytes_canonical h3
  obtain ⟨hs4, hr4⟩ := decNatLE_canonical 8 h4
  obtain ⟨hs5, hr5⟩ := decAbiList_canonical h5
  obtain ⟨hs6, hr6⟩ := decExactBytes_canonical h6
  obtain ⟨hs7, hr7⟩ := decExactBytes_canonical h7
  obtain ⟨hs8, hr8⟩ := decExactBytes_canonical h8
  refine ⟨⟨hs1, hs2, hs3, by unfold accFfiU64Limit; omega, hs5, hs6, hs7, hs8⟩, ?_⟩
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  simp [encClaimList, List.append_assoc]

theorem decodeAccFfiClaim_eq {bytes : ByteArray} {c : AccFfiClaim}
    (h : decodeAccFfiClaim bytes = .ok c) :
    c.wf ∧ encodeAccFfiClaim c = bytes := by
  unfold decodeAccFfiClaim at h
  obtain ⟨⟨c', rest⟩, hp, h⟩ := except_bind_ok h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    simp only [Except.ok.injEq] at h
    subst h
    have hnil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hne
    subst hnil
    obtain ⟨hwf, hbs⟩ := decClaimPrefix_canonical hp
    rw [List.append_nil] at hbs
    refine ⟨hwf, ?_⟩
    unfold encodeAccFfiClaim
    cases bytes with
    | mk data => congr 1; rw [← hbs]

/-- Canonical byte-list encoding of `AccFfiArtifact` (`.ixffi`) beginning with `[0xE9, 0x17, 0x00, 0x06]`. -/
def encArtifactList (a : AccFfiArtifact) : List UInt8 :=
  accFfiArtifactMagicList ++
  encClaimList a.claim ++
  encLenBytes64 a.codeBytes ++
  encLenBytes64 a.starkEnvelope

/-- Canonical `ByteArray` encoding of `AccFfiArtifact` (`.ixffi`). -/
def encodeAccFfiArtifact (a : AccFfiArtifact) : ByteArray :=
  ⟨(encArtifactList a).toArray⟩

/-- Fail-closed prefix decoder for `AccFfiArtifact`. -/
def decArtifactPrefix (bs : List UInt8) : Except String (AccFfiArtifact × List UInt8) := do
  let r0 ← decMagic accFfiArtifactMagicList bs
  let (claim, r1) ← decClaimPrefix r0
  let (codeBytes, r2) ← decLenBytes64 r1
  let (starkEnvelope, r3) ← decLenBytes64 r2
  .ok ({ claim, codeBytes, starkEnvelope }, r3)

/-- Fail-closed exact decoder for `.ixffi` (`AccFfiArtifact`) files. -/
def decodeAccFfiArtifact (bytes : ByteArray) : Except String AccFfiArtifact := do
  let (a, rest) ← decArtifactPrefix bytes.data.toList
  if !rest.isEmpty then
    .error "acc-ffi codec: trailing bytes after AccFfiArtifact"
  else
    .ok a

theorem decodeAccFfiArtifact_encodeAccFfiArtifact (a : AccFfiArtifact) (hwf : a.wf) :
    decodeAccFfiArtifact (encodeAccFfiArtifact a) = .ok a := by
  obtain ⟨hc, hcode, henv⟩ := hwf
  unfold decodeAccFfiArtifact encodeAccFfiArtifact
  have hlist : (⟨(encArtifactList a).toArray⟩ : ByteArray).data.toList = encArtifactList a := rfl
  rw [hlist]
  have hpre : decArtifactPrefix (encArtifactList a) = .ok (a, []) := by
    unfold decArtifactPrefix encArtifactList
    simp only [List.append_assoc, bind, Except.bind, decMagic_append]
    rw [decClaimPrefix_encClaimList _ hc]; dsimp only
    rw [decLenBytes64_encLenBytes64 _ hcode]; dsimp only
    have hse := decLenBytes64_encLenBytes64 a.starkEnvelope henv []
    rw [List.append_nil] at hse
    rw [hse]
  simp only [bind, Except.bind, hpre]
  rfl

theorem decodeAccFfiArtifact_eq {bytes : ByteArray} {a : AccFfiArtifact}
    (h : decodeAccFfiArtifact bytes = .ok a) :
    a.wf ∧ encodeAccFfiArtifact a = bytes := by
  unfold decodeAccFfiArtifact at h
  obtain ⟨⟨a', rest⟩, hpre, h⟩ := except_bind_ok h
  unfold decArtifactPrefix at hpre
  obtain ⟨r0, hm, hpre⟩ := except_bind_ok hpre
  obtain ⟨⟨cl, r1⟩, hc, hpre⟩ := except_bind_ok hpre
  obtain ⟨⟨cb, r2⟩, hb, hpre⟩ := except_bind_ok hpre
  obtain ⟨⟨se, r3⟩, hs, hpre⟩ := except_bind_ok hpre
  simp only [Except.ok.injEq, Prod.mk.injEq] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    simp only [Except.ok.injEq] at h
    subst h
    have hnil : r3 = [] := by
      cases r3 with
      | nil => rfl
      | cons _ _ => simp at hne
    subst hnil
    have hr0 := decMagic_canonical hm
    obtain ⟨hwc, hr1⟩ := decClaimPrefix_canonical hc
    obtain ⟨hcb, hr2⟩ := decLenBytes64_canonical hb
    obtain ⟨hse, hr3⟩ := decLenBytes64_canonical hs
    refine ⟨⟨hwc, hcb, hse⟩, ?_⟩
    unfold encodeAccFfiArtifact encArtifactList
    cases bytes with
    | mk data =>
      congr 1
      have hlist : data.toList =
          accFfiArtifactMagicList ++ encClaimList cl ++ encLenBytes64 cb ++ encLenBytes64 se := by
        rw [hr0, hr1, hr2, hr3, List.append_nil]
        simp [List.append_assoc]
      rw [← hlist]

/-- Structural wire-to-`ExternBlob` validation of a decoded `.ixffi` `AccFfiArtifact`,
verifying `claim.wfBool`, `B2M16(codeBytes) == claim.codeHash64`, non-header-only Pure-`v7`
envelope framing (`F9 00`/`F9 02`, `> 141` B), and `ExternBlob.wellFormed`.
**SECURITY:** Does NOT verify the cryptographic Pure-`v7` STARK proof or VK pin; callers
admitting grounded externs MUST either match a Lean-proved built-in `CertBlobs` entry or
verify via `IxCCArgument.AccFfi.verifyAccFfiProduction`. -/
def AccFfiArtifact.toExternBlob (a : AccFfiArtifact) : Except String ExternBlob := do
  unless a.claim.wfBool do
    throw "acc-ffi: malformed AccFfiClaim"
  unless isNonEmptyV7StarkEnvelope a.starkEnvelope do
    throw "acc-ffi: starkEnvelope is missing, header-only (<=141B), or not a Pure-v7 F9 00/F9 02 envelope"
  let digest := (AddressV1.b2m16Pure a.codeBytes).hash
  unless digest == a.claim.codeHash64 do
    throw "acc-ffi: codeBytes B2M16 digest does not match claim.codeHash64"
  let some blob := ExternBlob.ofByteArray? a.claim.symbolName a.codeBytes a.claim.retOffset
      a.claim.abi (some a.claim.codeHash64)
    | throw "acc-ffi: empty codeBytes"
  unless blob.wellFormed do
    throw "acc-ffi: ExternBlob failed structural well-formedness check (size, retOffset 0xC3, ABI, or ISA bits)"
  pure blob

/-! ## Open Certified External-Call Table (`ExternTable`) -/

/-- One certified external-call binding supplied to `IxCC` via `--extern-ffi` or the
built-in certified `IxMP` kernel table. -/
structure ExternEntry where
  /-- Verified machine-code leaf blob. -/
  blob : ExternBlob
  /-- Optional 64-byte `B2M16` Ixon content address of the pure Lean spec `f`. -/
  specConstAddr : Option ByteArray := none
  /-- Optional Lean declaration names bound to this entry (e.g. from `@[extern_certified]`). -/
  declNames : List String := []
  /-- Lowering convention tag (`"direct"` or an explicit checked wrapper adapter name). -/
  adapterTag : String := "direct"
  deriving BEq, DecidableEq, Inhabited

/-- Open table of certified external machine-code entries supplied to the compiler. -/
structure ExternTable where
  entries : Array ExternEntry := #[]
  deriving BEq, DecidableEq, Inhabited

namespace ExternTable

def empty : ExternTable := ⟨#[]⟩

def isEmpty (t : ExternTable) : Bool := t.entries.isEmpty

/-- True iff `hi` strictly dominates `lo` as an ISA feature bitmask (`lo ⊂ hi`:
every feature bit in `lo` is present in `hi`, and `lo ≠ hi`). -/
def isaMaskStrictlyDominates (hi lo : UInt64) : Bool :=
  (lo &&& hi) == lo && lo != hi

/-- True iff two `ExternEntry` bindings conflict on the same `isaFeatureMask`
(duplicate `specConstAddr`, overlapping `declNames`, or identical keyless `symbolName`). -/
def keysConflict (a b : ExternEntry) : Bool :=
  if a.blob.abi.isaFeatureMask != b.blob.abi.isaFeatureMask then false
  else
    let sameAddr := match a.specConstAddr, b.specConstAddr with
      | some x, some y => x == y
      | _, _ => false
    let sharedDecl := a.declNames.any fun nm => b.declNames.contains nm
    let sameKeyless := a.specConstAddr.isNone && b.specConstAddr.isNone &&
      a.declNames.isEmpty && b.declNames.isEmpty &&
      a.blob.symbolName == b.blob.symbolName
    sameAddr || sharedDecl || sameKeyless

private def noConflictWith (e : ExternEntry) : List ExternEntry → Bool
  | [] => true
  | x :: xs => !keysConflict e x && noConflictWith e xs

private def noDuplicateKeysList : List ExternEntry → Bool
  | [] => true
  | x :: xs => noConflictWith x xs && noDuplicateKeysList xs

/-- True iff no two distinct entries in `t` share a conflicting lookup key on the same
ISA feature mask. -/
def noDuplicateKeys (t : ExternTable) : Bool :=
  noDuplicateKeysList t.entries.toList

/-- Insert `e` into `t`, rejecting duplicate keys fail-closed (`P2-10`). -/
def insert (t : ExternTable) (e : ExternEntry) : Except String ExternTable :=
  if t.entries.any (keysConflict · e) then
    .error s!"acc-ffi: duplicate ExternTable key for '{e.blob.symbolName}'"
  else
    .ok ⟨t.entries.push e⟩

/-- Fail-closed checked insertion alias (`rejects duplicate keys`). -/
def push (t : ExternTable) (e : ExternEntry) : Except String ExternTable :=
  t.insert e

/-- Append `t2` onto `t1`, skipping exact identical entries already present in `t1`
and rejecting conflicting duplicate keys fail-closed. -/
def appendChecked (t1 t2 : ExternTable) : Except String ExternTable := do
  let mut acc := t1
  for e in t2.entries do
    if !acc.entries.contains e then
      acc ← acc.insert e
  pure acc

/-- Pure non-failing append that drops any conflicting duplicate key from `t2`
(keeping `t1`'s binding so duplicate keys cannot enter an `ExternTable`). -/
def append (t1 t2 : ExternTable) : ExternTable := Id.run do
  let mut acc := t1
  for e in t2.entries do
    if !acc.entries.any (keysConflict · e) then
      acc := ⟨acc.entries.push e⟩
  return acc

/-- Filter `t` strictly to entries pinned by a 64-byte `B2M16` `specConstAddr` and strip
unauthenticated `declNames`, ensuring grounded Mode `0x03`/`0x04` routes can NEVER match
on unauthenticated `env.metadata` names (`P0-1`). -/
def groundedOnly (t : ExternTable) : ExternTable :=
  ⟨(t.entries.filter fun e =>
    match e.specConstAddr with
    | some a => a.size == 64
    | none => false).map fun e => { e with declNames := [] }⟩

/-- Extract the underlying `Array ExternBlob` indexed by `Xv.Inst.externCall id`. -/
def blobs (t : ExternTable) : Array ExternBlob :=
  t.entries.map (·.blob)

/-- Look up the highest-specificity entry matching `addr?` (64-byte `specConstAddr`) or
`declName?` (explicit `e.declNames` ONLY — NEVER unauthenticated `e.blob.symbolName`) whose
`isaFeatureMask` is admitted by `allowedMask`. Uses strict bitmask subset dominance
`(prev &&& cur) == prev && prev != cur` and fails closed (`none`) if `t` contains
duplicate keys (`P2-10`). -/
def lookup? (t : ExternTable) (allowedMask : UInt64)
    (addr? : Option ByteArray) (declName? : Option String) : Option (Nat × ExternEntry) := Id.run do
  if !t.noDuplicateKeys then
    return none
  let mut best : Option (Nat × ExternEntry) := none
  for i in [0:t.entries.size] do
    let e := t.entries[i]!
    let isaOk := (e.blob.abi.isaFeatureMask &&& (~~~allowedMask)) == 0
    if isaOk && e.blob.wellFormed then
      let addrMatch := match addr?, e.specConstAddr with
        | some a, some b => a.size == 64 && b.size == 64 && a == b
        | _, _ => false
      let nameMatch := match declName? with
        | some nm => e.declNames.contains nm
        | none => false
      if addrMatch || nameMatch then
        match best with
        | none => best := some (i, e)
        | some (_, prev) =>
            let prevMask := prev.blob.abi.isaFeatureMask
            let curMask := e.blob.abi.isaFeatureMask
            if (prevMask &&& curMask) == prevMask && prevMask != curMask then
              best := some (i, e)
  return best

end ExternTable

end IxCC.X86
