import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.ClosureManifest
import Ix.Cert.Release05.SecurityAudit

/-! # Definitional Closure Manifest of the Ix Release `0.5` Security Audit Stack

Pins the kernel-level definitional closure of every positive classical ROM (`127.71b` ideal
sponge / keyed byte-level), unconditional full-cap concrete-bridge standard-QRO (`~61.7b`,
discharged directly from `Pinned.keyOk`), pre-adversary honest classical keygen binding
`BatchStatementHoldsBase` (fixed-trace `T` + integer `IntBalancedBy` + base-field `TuplesBase`),
1-shard transparent & hiding outer compact QROM (`OuterCompact.outerKeyCheck{,PinnedVk}` /
`OuterCompact.outerZkKeyCheck{,PinnedVk}`),
tightened `≤ 2^23` concrete-bridge standard-QRO (`64.0b`, `BatchLogDegLE 23` + `hpreH`), concrete
Ix shape-ceiling discharge, and honest constructive negative control in
`Ix.Cert.Release05.SecurityAudit`.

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
  ``Ix.Cert.Release05.keyOk_to_innerV6_checked,
  ``Ix.Cert.Release05.innerV6_keyOk_stdQroFull,
  ``Ix.Cert.Release05.innerV6_keyOk_stdQro61_5,
  ``Ix.Cert.Release05.innerV6_keyOk_stdQro61,
  ``Ix.Cert.Release05.innerV6_keyOk_stdQro61_5_sub_one,
  ``Ix.Cert.Release05.innerV6_keyOk_classical_rom_569,
  ``Ix.Cert.Release05.ep1Balanced_checked_stdQroFull,
  ``Ix.Cert.Release05.ep1Balanced_checked_stdQro61_5,
  ``Ix.Cert.Release05.ep1Balanced_checked_stdQro61_5_sub_one,
  ``Ix.Cert.Release05.ep1Fast_checked_stdQro61,
  ``Ix.Cert.Release05.ep1Compact_checked_stdQro61,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_balance_lt_p,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_hypotheses,
  ``Ix.Cert.Release05.ixVm2p23_64sh_hypotheses,
  ``Ix.Cert.Release05.ixVmC2p23_4096sh_balance_lt_p,
  ``Ix.Cert.Release05.ixVmC2p23_4096sh_hypotheses,
  ``Ix.Cert.Release05.ixVmC2p23_64sh_hypotheses,
  ``Ix.Cert.Release05.aggr2p22_16sh_hypotheses,
  ``Ix.Cert.Release05.rec2p22_1sh_hypotheses,
  ``Ix.Cert.Release05.ep1V6Hop4_hypotheses,
  ``Ix.Cert.Release05.ixVm2p23_64sh_stdQro64_uncond,
  ``Ix.Cert.Release05.ixVm2p23_64sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64_uncond,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Release05.ixVmC2p23_64sh_stdQro64_uncond,
  ``Ix.Cert.Release05.ixVmC2p23_64sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Release05.ixVmC2p23_4096sh_stdQro64_uncond,
  ``Ix.Cert.Release05.ixVmC2p23_4096sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Release05.aggr2p22_16sh_stdQro64_uncond,
  ``Ix.Cert.Release05.rec2p22_1sh_stdQro64_uncond,
  ``Ix.Cert.Release05.ep1V6Hop4_stdQro64_uncond,
  ``Ix.Cert.Release05.ep1V6Hop4_stdQro64_uncond_sub_one,
  ``CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded,
  ``CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded,
  ``CertiFri.Qrom.compInDomain_batchComp_of_accepts,
  ``CertiFri.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep,
  ``CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked,
  ``Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQroFull,
  ``Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQro61_5,
  ``Ix.Cert.Release05.innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one,
  ``Ix.Cert.Release05.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond,
  ``Ix.Cert.Release05.ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond,
  ``Ix.Cert.Release05.outerCompact_imported_stdQroFull,
  ``Ix.Cert.Release05.outerCompact_noFixed_stdQroFull,
  ``Ix.Cert.Release05.outerCompact_outerKeyCheck_stdQro61_5,
  ``Ix.Cert.Release05.outerCompactZk_imported_stdQroFull,
  ``Ix.Cert.Release05.outerCompactZk_outerZkKeyCheck_stdQro61_5,
  ``Ix.Cert.Release05.outerCompact_outerKeyCheckPinnedVk_stdQroFull,
  ``Ix.Cert.Release05.outerCompact_outerKeyCheckPinnedVk_stdQro61_5,
  ``Ix.Cert.Release05.outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull,
  ``Ix.Cert.Release05.outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5,
  ``CertiFri.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond,
  ``CertiFri.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond
]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/release-05-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (populated on first build with
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt`). -/
def pinnedDigest : String := "3c6571ba9f6f26312c75d5e6472f885ea553690f1dfebe8321f335522c3521e2"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_RELEASE05_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Ix.Cert.Release05.ClosureManifest
