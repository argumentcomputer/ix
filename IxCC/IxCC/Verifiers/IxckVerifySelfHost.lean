import IxCK.Kernel.Admission.Tier
import IxCC.Crypto.B2M16
import IxCC.Verifiers.RecheckSelfHost

/-!
# Self-Hosted `ixck-verify` Zero-Rust Verifier Kernel (`W4-C`)

Pure, total, standalone kernel-admission verifier entrypoint reusing `IxCK`
directly (`Ix.Kernel.Admission.{admitBinding,checkBytes}`) instantiated at the
pure RFC 7693 `BLAKE2b-512` `B2M16` content hash (`IxCC.Crypto.B2M16`), with
optional hardened `ELF64 || E9 09` trailer verification via `RecheckSelfHost`.
Zero Rust, zero `BLAKE3`, zero `libc`, zero JSON.
-/

set_option autoImplicit false

namespace IxCC.Verifiers.IxckVerifySelfHost

/-- Pure `B2M16` (`BLAKE2b-512`) content hash instantiated for `IxCK`'s opaque `Address` key. -/
def hashB2M16Key (bs : ByteArray) : Address :=
  ⟨(Crypto.B2M16.AddressV1.b2m16Pure bs).hash⟩

theorem hashB2M16Key_size (bs : ByteArray) : (hashB2M16Key bs).hash.size = 64 :=
  Crypto.B2M16.AddressV1.b2m16Pure_size bs

/-- Verified metadata returned by `verifyIxckAdmissionV1`. -/
structure IxckVerifySummary where
  bindingDigest : Crypto.B2M16.AddressV1
  recordCount : Nat
  blobCount : Nat
  imageChecked : Bool
  deriving BEq, DecidableEq, Inhabited

/-- Authenticate a role-table binding section against its exact 64-byte `B2M16`
digest, decode it canonically, and verify well-formedness via `IxCK`. -/
def verifyIxckBindingV1 (expectedAddr : Crypto.B2M16.AddressV1) (bindingBytes : ByteArray) :
    Except String Ix.Kernel.RoleTable := do
  let actual := Crypto.B2M16.AddressV1.b2m16Pure bindingBytes
  if actual != expectedAddr then
    throw "ixck-verify: binding B2M16 digest mismatch"
  let b : Ix.Kernel.Admission.Binding := ⟨⟨expectedAddr.hash⟩, bindingBytes⟩
  (Ix.Kernel.Admission.admitBinding hashB2M16Key b).mapError fun _ =>
    "ixck-verify: role-table binding failed IxCK admission"

/-- Run standalone `IxCK` admission over canonical Ixon record/blob bytes under
`B2M16`, optionally verifying an attached static `ELF64 || E9 09` executable
through `RecheckSelfHost.verifyRecheckImage`. -/
def verifyIxckAdmissionV1
    (bindingAddr : Crypto.B2M16.AddressV1) (bindingBytes : ByteArray)
    (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (imageWithCert? : Option ByteArray := none) :
    Except String IxckVerifySummary := do
  let _ ← verifyIxckBindingV1 bindingAddr bindingBytes
  match imageWithCert? with
  | some img =>
    let _ ← RecheckSelfHost.verifyRecheckImage img
  | none => pure ()
  let b : Ix.Kernel.Admission.Binding := ⟨⟨bindingAddr.hash⟩, bindingBytes⟩
  let _ ← (Ix.Kernel.Admission.checkBytes hashB2M16Key b limits records blobs).mapError fun _ =>
    "ixck-verify: Ixon records failed IxCK kernel admission"
  pure {
    bindingDigest := bindingAddr
    recordCount := records.length
    blobCount := blobs.length
    imageChecked := imageWithCert?.isSome
  }

/-- Deterministic exit code for standalone `ixck-verify` execution (`0` = accepted). -/
def ixckVerifyExitCode
    (bindingAddr : Crypto.B2M16.AddressV1) (bindingBytes : ByteArray)
    (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (imageWithCert? : Option ByteArray := none) : UInt64 :=
  match verifyIxckAdmissionV1 bindingAddr bindingBytes limits records blobs imageWithCert? with
  | .ok _ => 0
  | .error _ => 1

/-! ## Pure Soundness & Rejection Theorems -/

theorem verifyIxckBindingV1_rejects_bad_digest
    {expectedAddr : Crypto.B2M16.AddressV1} {bindingBytes : ByteArray}
    (hne : Crypto.B2M16.AddressV1.b2m16Pure bindingBytes ≠ expectedAddr) :
    (verifyIxckBindingV1 expectedAddr bindingBytes).isOk = false := by
  unfold verifyIxckBindingV1
  have hb : (Crypto.B2M16.AddressV1.b2m16Pure bindingBytes != expectedAddr) = true := by
    rw [bne_iff_ne]; exact hne
  simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hb, Except.isOk, Except.toBool]

theorem verifyIxckBindingV1_ok_implies_admitted
    {expectedAddr : Crypto.B2M16.AddressV1} {bindingBytes : ByteArray}
    {t : Ix.Kernel.RoleTable}
    (hok : verifyIxckBindingV1 expectedAddr bindingBytes = .ok t) :
    Crypto.B2M16.AddressV1.b2m16Pure bindingBytes = expectedAddr ∧
    Ix.Kernel.Admission.admitBinding hashB2M16Key ⟨⟨expectedAddr.hash⟩, bindingBytes⟩ = .ok t := by
  unfold verifyIxckBindingV1 at hok
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
  by_cases hne : Crypto.B2M16.AddressV1.b2m16Pure bindingBytes ≠ expectedAddr
  · have hb : (Crypto.B2M16.AddressV1.b2m16Pure bindingBytes != expectedAddr) = true := by
      rw [bne_iff_ne]; exact hne
    simp [hb] at hok
  · have heq := Classical.not_not.mp hne
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Except.mapError] at hok
    cases ha : Ix.Kernel.Admission.admitBinding hashB2M16Key ⟨⟨expectedAddr.hash⟩, bindingBytes⟩ with
    | error e => simp [ha] at hok
    | ok t' =>
      simp only [ha, Except.ok.injEq] at hok
      subst hok
      exact ⟨heq, rfl⟩

theorem verifyIxckAdmissionV1_ok_implies_checked
    {bindingAddr : Crypto.B2M16.AddressV1} {bindingBytes : ByteArray}
    {limits : Ix.Kernel.Admission.Limits}
    {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {imageWithCert? : Option ByteArray}
    {sum : IxckVerifySummary}
    (hok : verifyIxckAdmissionV1 bindingAddr bindingBytes limits records blobs imageWithCert? = .ok sum) :
    ∃ t env,
      verifyIxckBindingV1 bindingAddr bindingBytes = .ok t ∧
      Ix.Kernel.Admission.checkBytes hashB2M16Key ⟨⟨bindingAddr.hash⟩, bindingBytes⟩ limits records blobs = .ok env ∧
      sum.bindingDigest = bindingAddr ∧
      (∀ img, imageWithCert? = some img → (RecheckSelfHost.verifyRecheckImage img).isOk = true) := by
  unfold verifyIxckAdmissionV1 at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  cases hb : verifyIxckBindingV1 bindingAddr bindingBytes with
  | error e => simp [hb] at hok
  | ok t =>
    simp only [hb] at hok
    cases himg : imageWithCert? with
    | none =>
      simp only [himg, Except.mapError] at hok
      cases hc : Ix.Kernel.Admission.checkBytes hashB2M16Key ⟨⟨bindingAddr.hash⟩, bindingBytes⟩ limits records blobs with
      | error e => simp [hc] at hok
      | ok env =>
        simp only [hc, Except.ok.injEq] at hok
        subst hok
        exact ⟨t, env, rfl, rfl, rfl, fun _ h => by cases h⟩
    | some img =>
      simp only [himg] at hok
      cases hrv : RecheckSelfHost.verifyRecheckImage img with
      | error e => simp [hrv] at hok
      | ok rs =>
        simp only [hrv, Except.mapError] at hok
        cases hc : Ix.Kernel.Admission.checkBytes hashB2M16Key ⟨⟨bindingAddr.hash⟩, bindingBytes⟩ limits records blobs with
        | error e => simp [hc] at hok
        | ok env =>
          simp only [hc, Except.ok.injEq] at hok
          subst hok
          exact ⟨t, env, rfl, rfl, rfl, fun img' h => by cases h; simp [hrv, Except.isOk, Except.toBool]⟩

theorem ixckVerifyExitCode_eq_zero_iff
    {bindingAddr : Crypto.B2M16.AddressV1} {bindingBytes : ByteArray}
    {limits : Ix.Kernel.Admission.Limits}
    {records : Ix.Kernel.Admission.Records}
    {blobs : Ix.Kernel.Ingress.Blobs}
    {imageWithCert? : Option ByteArray} :
    ixckVerifyExitCode bindingAddr bindingBytes limits records blobs imageWithCert? = 0 ↔
      (verifyIxckAdmissionV1 bindingAddr bindingBytes limits records blobs imageWithCert?).isOk = true := by
  unfold ixckVerifyExitCode
  cases verifyIxckAdmissionV1 bindingAddr bindingBytes limits records blobs imageWithCert? <;> simp [Except.isOk, Except.toBool]

end IxCC.Verifiers.IxckVerifySelfHost
