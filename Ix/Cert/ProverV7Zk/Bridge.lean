import Ix.TagRegistry
import Ix.Crypto.Blake2b512
import Ix.Cert.MultiStark.OuterZkSound

/-!
# Certified `F9 02` (`v7-128-zk`) Tag-Binding & Arithmetic HVZK Floor (`Ix.Cert.ProverV7Zk.Bridge`)

Binds the canonical `F9 02 [0x00, 0x06]` header to
`Ix.TagRegistry.ObjectTag.certifriV7_128Zk` (`SecurityLevel.qrom128HashOnly`), proves the
arithmetic 512-bit salt union-bound floor (`nRo * unopened * 2^320 ≤ 2^512`), and bundles
those lemmas with the existing `v6` `OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7`
theorem.

**Scope**
- This module covers header framing, the salt-space arithmetic and the historical
  v6 compact verifier. It does not execute `IxMP.Prover.V7Zk` or establish the
  release theorem for R30, which remains `.partialProof` in `Ix/Ledger/AcceptPaths.lean`.
- Finite-counting ROM HVZK coupled to `ZkSaltCsprng` lives in `IxCC/IxMP/Prover/Proof/Hvzk.lean`,
  and `IxCC.Backend.compile` + `X86.Ct.checkInvariantsE` + certified static ELF64 execution
  live in `IxCC/IxCCTests/Prover/BenchAndCt.lean`.
- Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/`bv_decide`.
-/

set_option autoImplicit false

namespace Ix.Cert.ProverV7Zk.Bridge

open Ix.TagRegistry
open Ix.Cert.MultiStark.OuterCompact
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ZkKeyChecksSound VerifyBytesZkSingleImported VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer Cryptix.CertiFRI.Exec.Stark

/-- Canonical `F9 02 [0x00, 0x06]` header for `ObjectTag.certifriV7_128Zk`. -/
def f902Header : ByteArray :=
  ByteArray.mk #[0xF9, 0x02, Ix.IxVersion.current.major, Ix.IxVersion.current.minor]

/-- Return `true` iff `wire` begins with the 4-byte framing header `[0xF9, 0x02, 0x00, 0x06]`.
Header framing check only — NOT a cryptographic proof verifier. -/
def isCertifiedF902Header (wire : ByteArray) : Bool :=
  wire.size ≥ 4 &&
    wire[0]! == 0xF9 &&
    wire[1]! == 0x02 &&
    wire[2]! == Ix.IxVersion.current.major &&
    wire[3]! == Ix.IxVersion.current.minor

/-- Exact salt width in bytes (`64 B = 512` bits) for `v7-128-zk` leaf commitments. -/
def zkSaltBytes : Nat := 64

/-- Exact salt space cardinality (`2^512`). -/
def zkSaltSpace : Nat := 2 ^ (zkSaltBytes * 8)

/-- `F9 02` tag encodes to `[0xF9, 0x02]` with derived security level `qrom128HashOnly`. -/
theorem f902_tag_binding :
    ObjectTag.certifriV7_128Zk.wireBytes = [0xF9, 0x02] ∧
    ObjectTag.certifriV7_128Zk.securityLevel? = some .qrom128HashOnly := by
  decide

/-- `isCertifiedF902Header` accepts `f902Header`. -/
theorem isCertifiedF902Header_exact :
    isCertifiedF902Header f902Header = true := by
  decide

private theorem combine_exponents {a b c d : Nat} (h : a + b + c = d) :
    ((2 : Nat) ^ a * 2 ^ b) * 2 ^ c = 2 ^ d := by
  rw [← Nat.pow_add, ← Nat.pow_add, h]

/-- Arithmetic 512-bit salt union-bound floor (mirror of
`IxMP.Prover.Proof.Hvzk.hvzk_security_floor_320_bits`): for `nRo ≤ 2^128` and
`unopened ≤ 2^64`, `nRo * unopened * 2^320 ≤ 2^512`. -/
theorem hvzk_security_floor_320_bits {nRo unopened : Nat}
    (hq : nRo ≤ 2 ^ 128) (hu : unopened ≤ 2 ^ 64) :
    nRo * unopened * 2 ^ 320 ≤ zkSaltSpace := by
  have h1 : nRo * unopened ≤ 2 ^ 128 * 2 ^ 64 := Nat.mul_le_mul hq hu
  have h2 : nRo * unopened * 2 ^ 320 ≤ (2 ^ 128 * 2 ^ 64) * 2 ^ 320 :=
    Nat.mul_le_mul_right (2 ^ 320) h1
  have hpow : (2 ^ 128 * 2 ^ 64) * 2 ^ 320 = zkSaltSpace := by
    unfold zkSaltSpace
    exact combine_exponents (by decide)
  exact hpow ▸ h2

/-- Bundles the existing `v6` `OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` theorem
with `f902_tag_binding` and the arithmetic `hvzk_security_floor_320_bits` inequality.
The R30 deployment and prover obligations remain separate. -/
theorem f902_tag_and_outerCompact_v6_bundle {profile : String}
    {key claims proof : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {nRo unopened : Nat}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile key = true)
    (hdec : decodeZkKey key = some k)
    (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hq : nRo ≤ 2 ^ 128) (hu : unopened ≤ 2 ^ 64) :
    (∃ P, outerProfile true profile = some P ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T) ∧
    (ObjectTag.certifriV7_128Zk.wireBytes = [0xF9, 0x02] ∧
      ObjectTag.certifriV7_128Zk.securityLevel? = some .qrom128HashOnly) ∧
    (nRo * unopened * 2 ^ 320 ≤ zkSaltSpace) :=
  ⟨outerVerify_zk_sound_pinnedVk_bits_123_7 h hk hdec hsys hT hRoot,
    f902_tag_binding,
    hvzk_security_floor_320_bits hq hu⟩

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.ProverV7Zk.Bridge.f902_tag_and_outerCompact_v6_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f902_tag_and_outerCompact_v6_bundle

/-- info: 'Ix.Cert.ProverV7Zk.Bridge.hvzk_security_floor_320_bits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms hvzk_security_floor_320_bits

end Ix.Cert.ProverV7Zk.Bridge
