import Ix.Address.Pure
import Ix.TagRegistry
import IxCC.Crypto.B2M16
import IxCC.Xv.Select.IsaTarget
import Ix.Cert.V7.Envelope

set_option autoImplicit false

/-!
# Argument-Carrying FFI (`AccFfi`): Claim, Artifact & Policy Types

Defines the canonical types, wire magic tags, ISA feature masks, and runtime
admission policy for zero-TCB-expansion Argument-Carrying FFI (`.ixffi`) in Ix 0.6:

- `AccFfiClaim` wire tag: **`[0xE8, 0x11, 0x00, 0x06]`** (registered as
  `Ix.TagRegistry.ObjectTag.accFfiClaim` with `carriesIxVersion = true`, strictly
  disjoint from all other `Ix.TagRegistry` slots `E8 00..10`, `E8 20..25`,
  `E9 00..16`, `F9 00..05`).
- `AccFfiArtifact` (`.ixffi`) wire tag: **`[0xE9, 0x17, 0x00, 0x06]`** (registered
  as `Ix.TagRegistry.ObjectTag.accFfiArtifact`) carrying
  `(claim, codeBytes, starkEnvelope)` where `starkEnvelope` is a Pure-`v7`
  `F9 00` (`v7-128`) or `F9 02` (`v7-128-zk`) STARK envelope.
- `Address` is Ix 0.6's universal 64-byte `B2M16` (`BLAKE2b-512` 16 KiB Merkle)
  content address (`IxCK/Address/Core.lean`, `Address.byteSize = 64`).
- `AccFfiPolicy` enforces allowed ISA feature bits, stack depth budget,
  constant-time requirement (`requireCt`), and zero-knowledge mode (`requireZk`),
  with a proved `Bool ↔ Prop` soundness bridge.
-/

namespace IxCC.Argument.AccFfi

/-! ## Wire Constants (Registered in `Ix.TagRegistry`) -/

/-- Two-byte `TagN(4)` prefix for `AccFfiClaim` (`E8 11`). -/
def accFfiClaimTag : List UInt8 := [0xE8, 0x11]

/-- Four-byte magic + `IxVersion` header for `AccFfiClaim`: `[0xE8, 0x11, 0x00, 0x06]`. -/
def accFfiClaimMagicList : List UInt8 := [0xE8, 0x11, 0x00, 0x06]

/-- Four-byte magic + `IxVersion` header for `AccFfiClaim` as a `ByteArray`. -/
def accFfiClaimMagic : ByteArray := ByteArray.mk accFfiClaimMagicList.toArray

/-- Two-byte `TagN(4)` prefix for `AccFfiArtifact` (`.ixffi`, `E9 17`). -/
def accFfiArtifactTag : List UInt8 := [0xE9, 0x17]

/-- Four-byte magic + `IxVersion` header for `AccFfiArtifact` (`.ixffi`): `[0xE9, 0x17, 0x00, 0x06]`. -/
def accFfiArtifactMagicList : List UInt8 := [0xE9, 0x17, 0x00, 0x06]

/-- Four-byte magic + `IxVersion` header for `AccFfiArtifact` as a `ByteArray`. -/
def accFfiArtifactMagic : ByteArray := ByteArray.mk accFfiArtifactMagicList.toArray

/-- Exclusive upper bound for 32-bit unsigned wire lengths. -/
def u32Limit : Nat := 2 ^ 32

/-- Exclusive upper bound for 64-bit unsigned wire lengths. -/
def u64Limit : Nat := 2 ^ 64

/-! ## Hardware ISA Feature Masks (Aligned with `IxCC.Xv.Select.IsaTarget.tierBit`) -/

/-- 64-bit hardware feature bit corresponding to an `IxCC.X86.IsaTier`.
`.base` requires zero extra feature bits (`0`). -/
def isaTierBit64 (t : IxCC.X86.IsaTier) : UInt64 :=
  (IxCC.Xv.Select.IsaTarget.tierBit t).toUInt64

/-- Whether a hardware feature mask `mask` admits `t : IxCC.X86.IsaTier`. -/
def isaTierAllowed (mask : UInt64) (t : IxCC.X86.IsaTier) : Bool :=
  (isaTierBit64 t &&& (~~~mask)) == 0

/-- Portable x86-64 baseline feature mask (`0`, no extensions beyond x86-64-v1 + SSE2). -/
def isaMaskBase : UInt64 := 0

/-- BMI2 + ADX feature mask (`mulx`, `adcx`, `adox`) used by certified scalar `IxMP` kernels. -/
def isaMaskAdxBmi2 : UInt64 :=
  isaTierBit64 .bmi2 ||| isaTierBit64 .adx

/-- Modern x86-64 desktop/cloud feature mask (Broadwell+ / Zen 1+: SSSE3 through AVX2). -/
def isaMaskModern : UInt64 :=
  isaTierBit64 .ssse3 ||| isaTierBit64 .sse42 ||| isaTierBit64 .aesni |||
  isaTierBit64 .pclmulqdq ||| isaTierBit64 .abm ||| isaTierBit64 .bmi1 |||
  isaTierBit64 .bmi2 ||| isaTierBit64 .adx ||| isaTierBit64 .avx2

/-- Full modeled x86-64 + AVX-512 server/prover feature mask. -/
def isaMaskAvx512 : UInt64 :=
  isaMaskModern |||
  isaTierBit64 .avx512f ||| isaTierBit64 .avx512cd ||| isaTierBit64 .avx512bw |||
  isaTierBit64 .avx512dq ||| isaTierBit64 .avx512vl ||| isaTierBit64 .avx512vbmi |||
  isaTierBit64 .avx512vbmi2 ||| isaTierBit64 .avx512bitalg ||| isaTierBit64 .avx512vpopcntdq |||
  isaTierBit64 .avx512vnni ||| isaTierBit64 .avx512ifma |||
  isaTierBit64 .gfni ||| isaTierBit64 .vaes ||| isaTierBit64 .vpclmulqdq ||| isaTierBit64 .shani

theorem isaTierAllowed_base (mask : UInt64) : isaTierAllowed mask .base = true := by
  simp [isaTierAllowed, isaTierBit64, IxCC.Xv.Select.IsaTarget.tierBit]

/-! ## System V AMD64 External ABI Contract (`ExternAbi`) -/

/-- System V AMD64 calling-convention, stack, ISA, and constant-time contract
declared by an Argument-Carrying FFI (`AccFfi`) external machine-code blob. -/
structure ExternAbi where
  /-- Number of integer/pointer arguments passed in SysV GPRs (`0..6`: `rdi..r9`). -/
  regArity : UInt8
  /-- Bitmask of SysV argument GPRs consumed (`bit 0 = rdi .. bit 5 = r9`, `< 64`). -/
  argRegMask : UInt8
  /-- Optional number of 8-byte stack parameter words passed above the return address. -/
  stackParamWords : UInt8 := 0
  /-- Number of return registers (`0` = void, `1` = `rax`, `2` = `rax:rdx`). -/
  retRegs : UInt8 := 1
  /-- Upper bound on stack frame bytes allocated below entry `rsp` (multiple of 8). -/
  maxStackBytes : UInt64
  /-- Required hardware ISA feature bits (`isaTierBit64`). -/
  isaFeatureMask : UInt64
  /-- Whether constant-time execution (`X86.Ct`) is required/certified for this blob. -/
  ctRequired : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Popcount of the low 6 SysV argument GPR bits (`bit 0 = rdi .. bit 5 = r9`). -/
def popcount6 (mask : UInt8) : Nat :=
  let m := mask.toNat
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) + ((m / 32) % 2)

/-- Upper bound on supported 8-byte stack parameter words (`≤ 16`, i.e., `≤ 128 B`). -/
def maxStackParamWords : Nat := 16

/-- Canonical wire well-formedness predicate for `ExternAbi`.
Enforces SysV AMD64 GPR arity (`≤ 6`), exact `argRegMask` consistency with `regArity`
(no bits outside `0..regArity-1` and `popcount6 argRegMask = regArity`), bounded
`stackParamWords ≤ 16`, valid `retRegs ≤ 2`, and 8-byte aligned `maxStackBytes`. -/
def ExternAbi.wf (abi : ExternAbi) : Prop :=
  abi.regArity.toNat ≤ 6 ∧
  abi.argRegMask.toNat < 64 ∧
  abi.argRegMask.toNat < 2 ^ abi.regArity.toNat ∧
  popcount6 abi.argRegMask = abi.regArity.toNat ∧
  abi.stackParamWords.toNat ≤ maxStackParamWords ∧
  abi.retRegs.toNat ≤ 2 ∧
  abi.maxStackBytes.toNat % 8 = 0

/-- Decidable check corresponding to `ExternAbi.wf`. -/
def ExternAbi.wfBool (abi : ExternAbi) : Bool :=
  decide (abi.regArity.toNat ≤ 6) &&
  decide (abi.argRegMask.toNat < 64) &&
  decide (abi.argRegMask.toNat < 2 ^ abi.regArity.toNat) &&
  (popcount6 abi.argRegMask == abi.regArity.toNat) &&
  decide (abi.stackParamWords.toNat ≤ maxStackParamWords) &&
  decide (abi.retRegs.toNat ≤ 2) &&
  (abi.maxStackBytes.toNat % 8 == 0)

theorem externAbi_wfBool_eq_true_iff (abi : ExternAbi) :
    abi.wfBool = true ↔ abi.wf := by
  unfold ExternAbi.wfBool ExternAbi.wf
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-! ## `AccFfiClaim` (`E8 11 00 06`) and `AccFfiArtifact` (`.ixffi`, `E9 17 00 06`) -/

/-- Canonical Argument-Carrying FFI claim (`[0xE8, 0x11, 0x00, 0x06]`) binding a pure
Lean specification constant `specConstAddr`, an exported symbol name, exact machine-code
`B2M16` digest `codeHash64`, sole return offset `retOffset`, SysV `ExternAbi`, Ix
`specDigest` / `roleBinding`, and the Ixon address of the proved refinement theorem. -/
structure AccFfiClaim where
  /-- Ixon content address (`64 B` `B2M16`) of the pure Lean specification `f`. -/
  specConstAddr : Address
  /-- Exported ELF64 symbol name (non-empty valid UTF-8 without NUL bytes). -/
  symbolName : String
  /-- `64 B` `B2M16` hash of `codeBytes`. -/
  codeHash64 : ByteArray
  /-- Byte offset of the sole final `ret` (`0xC3`) instruction in `codeBytes`. -/
  retOffset : Nat
  /-- SysV x86-64 ABI, stack bound, ISA mask, and constant-time contract. -/
  abi : ExternAbi
  /-- Specification digest (`64 B` `B2M16` `ClaimContext.spec`). -/
  specDigest : Address
  /-- Role-binding digest (`64 B` `B2M16` `ClaimContext.binding`). -/
  roleBinding : Address
  /-- Ixon content address (`64 B` `B2M16`) of the proved refinement theorem. -/
  refinementTheoremAddr : Address
  deriving BEq, DecidableEq, Inhabited

/-- Valid non-empty ELF symbol name (UTF-8 without embedded NUL bytes, `< 2^32` bytes). -/
def validSymbolName (s : String) : Bool :=
  !s.isEmpty && !(s.toUTF8.data.contains 0) && decide (s.toUTF8.size < u32Limit)

/-- Canonical 64-byte `B2M16` commitment of an external machine-code blob `codeBytes`. -/
def codeHash64Of (codeBytes : ByteArray) : ByteArray :=
  (IxCC.Crypto.B2M16.AddressV1.b2m16Pure codeBytes).hash

theorem codeHash64Of_size (codeBytes : ByteArray) : (codeHash64Of codeBytes).size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size codeBytes

/-- Canonical wire well-formedness predicate for `AccFfiClaim`. -/
def AccFfiClaim.wf (c : AccFfiClaim) : Prop :=
  c.specConstAddr.hash.size = 64 ∧
  validSymbolName c.symbolName = true ∧
  c.codeHash64.size = 64 ∧
  c.retOffset < u64Limit ∧
  c.abi.wf ∧
  c.specDigest.hash.size = 64 ∧
  c.roleBinding.hash.size = 64 ∧
  c.refinementTheoremAddr.hash.size = 64

/-- Decidable check corresponding to `AccFfiClaim.wf`. -/
def AccFfiClaim.wfBool (c : AccFfiClaim) : Bool :=
  (c.specConstAddr.hash.size == 64) &&
  validSymbolName c.symbolName &&
  (c.codeHash64.size == 64) &&
  decide (c.retOffset < u64Limit) &&
  c.abi.wfBool &&
  (c.specDigest.hash.size == 64) &&
  (c.roleBinding.hash.size == 64) &&
  (c.refinementTheoremAddr.hash.size == 64)

theorem accFfiClaim_wfBool_eq_true_iff (c : AccFfiClaim) :
    c.wfBool = true ↔ c.wf := by
  unfold AccFfiClaim.wfBool AccFfiClaim.wf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, externAbi_wfBool_eq_true_iff, and_assoc]

/-- Self-contained Argument-Carrying FFI artifact (`.ixffi`, `[0xE9, 0x17, 0x00, 0x06]`)
carrying the canonical `AccFfiClaim`, raw x86-64 machine code `codeBytes`, and a
Pure-`v7` `F9 00` (`v7-128`) or `F9 02` (`v7-128-zk`) STARK envelope. -/
structure AccFfiArtifact where
  claim : AccFfiClaim
  codeBytes : ByteArray
  starkEnvelope : ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- Canonical wire well-formedness predicate for `AccFfiArtifact`. -/
def AccFfiArtifact.wf (a : AccFfiArtifact) : Prop :=
  a.claim.wf ∧
  a.codeBytes.size < u64Limit ∧
  a.starkEnvelope.size < u64Limit

/-- True iff `env` begins with the `F9 02` (`v7-128-zk`) tag bytes. -/
def isZkEnvelopeBytes (env : ByteArray) : Bool :=
  env[0]? == some 0xF9 && env[1]? == some 0x02

/-! ## Runtime Admission Policy (`AccFfiPolicy`) -/

/-- Host/linker admission policy enforced on every accepted `.ixffi` artifact. -/
structure AccFfiPolicy where
  /-- Permitted ISA feature bits (`claim.abi.isaFeatureMask` must be a subset). -/
  allowedIsaMask : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Upper bound on permitted stack usage in bytes (`claim.abi.maxStackBytes ≤ maxStackBytes`). -/
  maxStackBytes : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Require `claim.abi.ctRequired = true`. -/
  requireCt : Bool := false
  /-- Require a `v7-128-zk` (`F9 02`) hiding STARK envelope (`zk = true`). -/
  requireZk : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Decidable policy check over `(claim, isZk)` where `isZk` is the verified `V7Header.zk` bit. -/
def AccFfiPolicy.allowsWithMode (pol : AccFfiPolicy) (c : AccFfiClaim) (isZk : Bool) : Bool :=
  (c.abi.isaFeatureMask &&& (~~~pol.allowedIsaMask)) == 0 &&
  decide (c.abi.maxStackBytes ≤ pol.maxStackBytes) &&
  (!pol.requireCt || c.abi.ctRequired) &&
  (!pol.requireZk || isZk)

/-- Propositional meaning of `AccFfiPolicy.allowsWithMode`. -/
def AccFfiPolicy.SatisfiedWithMode (pol : AccFfiPolicy) (c : AccFfiClaim) (isZk : Bool) : Prop :=
  (c.abi.isaFeatureMask &&& (~~~pol.allowedIsaMask)) = 0 ∧
  c.abi.maxStackBytes ≤ pol.maxStackBytes ∧
  (pol.requireCt = true → c.abi.ctRequired = true) ∧
  (pol.requireZk = true → isZk = true)

theorem accFfiPolicy_allowsWithMode_eq_true_iff (pol : AccFfiPolicy) (c : AccFfiClaim) (isZk : Bool) :
    pol.allowsWithMode c isZk = true ↔ pol.SatisfiedWithMode c isZk := by
  unfold AccFfiPolicy.allowsWithMode AccFfiPolicy.SatisfiedWithMode
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hisa, hstk⟩, hct⟩, hzk⟩
    refine ⟨hisa, hstk, ?_, ?_⟩
    · intro h; rcases hct with hf | ht
      · simp [h] at hf
      · exact ht
    · intro h; rcases hzk with hf | ht
      · simp [h] at hf
      · exact ht
  · rintro ⟨hisa, hstk, hct, hzk⟩
    refine ⟨⟨⟨hisa, hstk⟩, ?_⟩, ?_⟩
    · cases hr : pol.requireCt
      · exact Or.inl rfl
      · exact Or.inr (hct hr)
    · cases hr : pol.requireZk
      · exact Or.inl rfl
      · exact Or.inr (hzk hr)

/-- Decidable policy check directly over an `AccFfiArtifact` (using its `F9 02` envelope tag). -/
def AccFfiPolicy.allows (pol : AccFfiPolicy) (a : AccFfiArtifact) : Bool :=
  pol.allowsWithMode a.claim (isZkEnvelopeBytes a.starkEnvelope)

/-- Propositional meaning of `AccFfiPolicy.allows`. -/
def AccFfiPolicy.Satisfied (pol : AccFfiPolicy) (a : AccFfiArtifact) : Prop :=
  pol.SatisfiedWithMode a.claim (isZkEnvelopeBytes a.starkEnvelope)

theorem accFfiPolicy_allows_eq_true_iff (pol : AccFfiPolicy) (a : AccFfiArtifact) :
    pol.allows a = true ↔ pol.Satisfied a :=
  accFfiPolicy_allowsWithMode_eq_true_iff pol a.claim (isZkEnvelopeBytes a.starkEnvelope)

/-- Claim-only policy predicate (checks ISA, stack bound, and `requireCt` independently of ZK mode). -/
def AccFfiPolicy.allowsClaim (pol : AccFfiPolicy) (c : AccFfiClaim) : Bool :=
  (c.abi.isaFeatureMask &&& (~~~pol.allowedIsaMask)) == 0 &&
  decide (c.abi.maxStackBytes ≤ pol.maxStackBytes) &&
  (!pol.requireCt || c.abi.ctRequired)

/-- Propositional meaning of `AccFfiPolicy.allowsClaim`. -/
def AccFfiPolicy.ClaimSatisfied (pol : AccFfiPolicy) (c : AccFfiClaim) : Prop :=
  (c.abi.isaFeatureMask &&& (~~~pol.allowedIsaMask)) = 0 ∧
  c.abi.maxStackBytes ≤ pol.maxStackBytes ∧
  (pol.requireCt = true → c.abi.ctRequired = true)

theorem accFfiPolicy_allowsClaim_eq_true_iff (pol : AccFfiPolicy) (c : AccFfiClaim) :
    pol.allowsClaim c = true ↔ pol.ClaimSatisfied c := by
  unfold AccFfiPolicy.allowsClaim AccFfiPolicy.ClaimSatisfied
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hisa, hstk⟩, hct⟩
    refine ⟨hisa, hstk, ?_⟩
    intro h; rcases hct with hf | ht
    · simp [h] at hf
    · exact ht
  · rintro ⟨hisa, hstk, hct⟩
    refine ⟨⟨hisa, hstk⟩, ?_⟩
    cases hr : pol.requireCt
    · exact Or.inl rfl
    · exact Or.inr (hct hr)

end IxCC.Argument.AccFfi
