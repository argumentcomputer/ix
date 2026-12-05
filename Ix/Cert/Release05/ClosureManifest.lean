import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.ClosureManifest
import Ix.Cert.Release05.SecurityAudit

/-! # Definitional Closure Manifest of the Ix Release `0.5` Security Audit Stack

Pins the kernel-level definitional closure of every positive classical ROM (`≥ 127.71b` ideal
sponge / keyed byte-level at `(3/4)/2^133`), unconditional 64-bit QROM (`≥ 64b` compressed-oracle
and Zhandry Lemma 5 standard-QRO), concrete Ix shape-ceiling discharge, and honest constructive
negative control in `Ix.Cert.Release05.SecurityAudit`.

Also verifies via `#guard_module_axioms` that every safe declaration in
`Ix.Cert.Release05.SecurityAudit` depends solely on `[propext, Classical.choice, Quot.sound]`.

Updating (only with a reviewed change to Release `0.5` security statements): build with
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt`,
update `pinnedDigest` below with the reported SHA-256 digest, and commit both.
-/

#guard_module_axioms
  Ix.Cert.Release05.SecurityAudit

namespace Ix.Cert.Release05.ClosureManifest

def roots : Array Lean.Name := #[
  ``Ix.Cert.Release05.release05_inner_default_ok,
  ``Ix.Cert.Release05.release05_ep1_balanced_ok,
  ``Ix.Cert.Release05.negControl_release05_rejects_unpinned,
  ``Ix.Cert.Release05.negControl_release05_rejects_fp2,
  ``Ix.Cert.Release05.negControl_release05_rejects_v5_default,
  ``Ix.Cert.Release05.negControl_release05_rejects_deceptive_4_55_0,
  ``Ix.Cert.Release05.posControl_release05_blake3_256_classical_127,
  ``Ix.Cert.Release05.negControl_release05_blake3_256_below_128_classical,
  ``Ix.Cert.Release05.negControl_release05_blake3_256_below_128_qrom,
  ``Ix.Cert.Release05.negControl_release05_fp3_below_100_qrom,
  ``Ix.Cert.Release05.posControl_release05_blake3_256_qrom64_headroom,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_balance_lt_p,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_hypotheses,
  ``Ix.Cert.Release05.ixVm2p23_64sh_hypotheses,
  ``Ix.Cert.Release05.aggr2p22_16sh_hypotheses,
  ``Ix.Cert.Release05.rec2p22_1sh_hypotheses,
  ``Ix.Cert.Release05.ep1V6Hop4_hypotheses,
  ``Ix.Cert.Release05.ixVm2p23_64sh_qrom64,
  ``Ix.Cert.Release05.ixVm2p23_64sh_qrom64_sub_one,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_qrom64,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64,
  ``Ix.Cert.Release05.aggr2p22_16sh_qrom64,
  ``Ix.Cert.Release05.rec2p22_1sh_qrom64,
  ``Ix.Cert.Release05.ep1V6Hop4_qrom64,
  ``Ix.Cert.Release05.ep1V6Hop4_qrom64_sub_one,
  ``Ix.Cert.Release05.ep1V6Hop4_stdQro64,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_classical_rom_133,
  ``Ix.Cert.Release05.ep1V6Hop4_classical_rom_133,
  ``CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133,
  ``CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded,
  ``CertiFri.Qrom.stdQro_classicalVerifier_recording_bound,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6,
  ``CertiFri.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6,
  ``CertiFri.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1,
  ``CertiFri.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1
]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/release-05-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (populated on first build with
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt`). -/
def pinnedDigest : String := "b12beb263b3cbcdf87f21eee917e87368fc9d44ec4179f4235e419d7dae832bc"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_RELEASE05_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Ix.Cert.Release05.ClosureManifest
