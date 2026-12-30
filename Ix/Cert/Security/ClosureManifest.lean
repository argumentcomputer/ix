import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.ClosureManifest
import Ix.Cert.Security.SecurityAudit
import Ix.Cert.Security.GuardedField
import Ix.Cert.Security.GuardedCounts
import Ix.Cert.Security.GuardedArity
import Ix.Cert.Security.GuardedPerChannel

/-! # Definitional Closure Manifest of the Ix Release `0.5` Security Audit Stack

Pins the kernel-level definitional closure of every positive classical ROM (`127.71b` ideal
sponge / keyed byte-level), unconditional full-cap concrete-bridge standard-QRO (`~61.7b`,
discharged directly from `Pinned.keyOk`), pre-adversary honest classical keygen binding
`BatchStatementHoldsBase` (fixed-trace `T` + integer `IntBalancedBy` + base-field `TuplesBase`),
1-shard transparent & hiding outer compact QROM (`OuterCompact.outerKeyCheck{,PinnedVk}` /
`OuterCompact.outerZkKeyCheck{,PinnedVk}`),
tightened `≤ 2^23` concrete-bridge standard-QRO (`64.0b`, `BatchLogDegLE 23` + `hpreH`), concrete
Ix shape-ceiling discharge, guarded field, trimmed integer and memo byte-ROM reductions,
exact raw integer counts for separated widths and constructive negative controls.

Also verifies via `#guard_module_axioms` that every safe declaration in
`Ix.Cert.Security.SecurityAudit`, `Ix.Cert.Security.GuardedField`,
`Ix.Cert.Security.GuardedCounts`, `Ix.Cert.Security.LookupWidths` and
`Ix.Cert.Security.GuardedArity` depends solely on `[propext, Classical.choice, Quot.sound]`.

Updating (only with a reviewed change to Release `0.5` security statements): build with
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt`,
update `pinnedDigest` below with the reported SHA-256 digest, and commit both.
-/

#guard_module_axioms
  Ix.Cert.Security.SecurityAudit
  Ix.Cert.Security.GuardedField
  Ix.Cert.Security.GuardedCounts
  Ix.Cert.Security.LookupWidths
  Ix.Cert.Security.GuardedArity
  Ix.Cert.Security.GuardedPerChannel

namespace Ix.Cert.Security.ClosureManifest

def roots : Array Lean.Name := #[
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight,
  ``Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_noFixed_field_tight,
  ``Ix.Cert.Security.aiurProfile_excludes_integer_133,
  ``Ix.Cert.Security.guardedFieldAccepts_of_verify,
  ``Ix.Cert.Security.guardedField_soundness_133,
  ``Ix.Cert.Security.guardedMemo_soundness_133,
  ``Ix.Cert.Security.guarded_balance_iff,
  ``Ix.Cert.Security.guarded_weight_le_of_keyedWeight,
  ``Ix.Cert.Security.guardedTrimmed_soundness_133,
  ``Ix.Cert.Security.mem_aboveCut,
  ``Ix.Cert.Security.aboveCut_tableBalance,
  ``Ix.Cert.Security.guardedArity_soundness_133,
  ``Ix.Cert.Security.publicWidthsOk_of_accepts,
  ``Ix.Cert.Security.getD_trimZeros,
  ``Ix.Cert.Security.tag0_trimZeros,
  ``Ix.Cert.Security.tag01_trimZeros,
  ``Ix.Cert.Security.prefixTag_trimZeros,
  ``Ix.Cert.Security.prefixTag_eq_take_of_le,
  ``Ix.Cert.Security.filterTag_tableBalance_trimZeros,
  ``Ix.Cert.Security.tableBalance_id_of_tagLength,
  ``Ix.Cert.Security.rawCounts_of_tagLength,
  ``Ix.Cert.Security.tableBalance_id_of_tagArity,
  ``Ix.Cert.Security.rawCounts_of_tagArity,
  ``Ix.Cert.Security.prefixArity_tableBalance,
  ``Ix.Cert.Security.prefixArity_rawCounts,
  ``Ix.Cert.Security.guardedPerChannel_of_trimmed,
  ``Ix.Cert.Security.guardedPerChannel_implies_guardedArity,
  ``Ix.Cert.Security.guardedPerChannel_soundness_133,
  ``Ix.Cert.Security.publicPrefixArityOk_of_accepts,
  ``Ix.Cert.Security.posControl_prefixArity2_beats_systemArityOk,
  ``Ix.Cert.Security.negControl_mixedWidth_sameTag_collision,
  ``Ix.Cert.Security.negControl_prefixChansOk2_dynamicLookup_collision,
  ``Ix.Cert.Security.release05_inner_default_ok,
  ``Ix.Cert.Security.release05_ep1_balanced_ok,
  ``Ix.Cert.Security.negControl_release05_rejects_unpinned,
  ``Ix.Cert.Security.negControl_release05_rejects_fp2,
  ``Ix.Cert.Security.negControl_release05_rejects_v5_default,
  ``Ix.Cert.Security.negControl_release05_rejects_deceptive_4_55_0,
  ``Ix.Cert.Security.posControl_release05_blake3_256_classical_127,
  ``Ix.Cert.Security.negControl_release05_blake3_256_below_128_classical,
  ``Ix.Cert.Security.negControl_release05_blake3_256_below_128_qrom,
  ``Ix.Cert.Security.negControl_release05_fp3_below_100_qrom,
  ``Ix.Cert.Security.posControl_release05_blake3_256_qrom64_headroom,
  ``Ix.Cert.Security.negControl_release05_fullCap_rowsBudget_exceeds_qrom64,
  ``Ix.Cert.Security.keyOk_to_innerV6_checked,
  ``Ix.Cert.Security.innerV6_keyOk_stdQroFull,
  ``Ix.Cert.Security.innerV6_keyOk_stdQro61_5,
  ``Ix.Cert.Security.innerV6_keyOk_stdQro61,
  ``Ix.Cert.Security.innerV6_keyOk_stdQro61_5_sub_one,
  ``Ix.Cert.Security.innerV6_keyOk_classical_rom_569,
  ``Ix.Cert.Security.ep1Balanced_checked_stdQroFull,
  ``Ix.Cert.Security.ep1Balanced_checked_stdQro61_5,
  ``Ix.Cert.Security.ep1Balanced_checked_stdQro61_5_sub_one,
  ``Ix.Cert.Security.ep1Fast_checked_stdQro61,
  ``Ix.Cert.Security.ep1Compact_checked_stdQro61,
  ``Ix.Cert.Security.ixVm2p23_4096sh_balance_lt_p,
  ``Ix.Cert.Security.ixVm2p23_4096sh_hypotheses,
  ``Ix.Cert.Security.ixVm2p23_64sh_hypotheses,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_balance_lt_p,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_hypotheses,
  ``Ix.Cert.Security.ixVmC2p23_64sh_hypotheses,
  ``Ix.Cert.Security.aggr2p22_16sh_hypotheses,
  ``Ix.Cert.Security.rec2p22_1sh_hypotheses,
  ``Ix.Cert.Security.ep1V6Hop4_hypotheses,
  ``Ix.Cert.Security.ixVm2p23_64sh_stdQro64_uncond,
  ``Ix.Cert.Security.ixVm2p23_64sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Security.ixVm2p23_4096sh_stdQro64_uncond,
  ``Ix.Cert.Security.ixVm2p23_4096sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Security.ixVmC2p23_64sh_stdQro64_uncond,
  ``Ix.Cert.Security.ixVmC2p23_64sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_stdQro64_uncond,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_stdQro64_uncond_sub_one,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_keyedFieldPlainBase_stdQro64_uncond_sub_one,
  ``Ix.Cert.Security.aggr2p22_16sh_stdQro64_uncond,
  ``Ix.Cert.Security.rec2p22_1sh_stdQro64_uncond,
  ``Ix.Cert.Security.ep1V6Hop4_stdQro64_uncond,
  ``Ix.Cert.Security.ep1V6Hop4_stdQro64_uncond_sub_one,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133_bounded,
  ``Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked,
  ``Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded,
  ``Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded,
  ``Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded,
  ``Cryptix.CertiFRI.Qrom.compInDomain_batchComp_of_accepts,
  ``Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked,
  ``Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQroFull,
  ``Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQro61_5,
  ``Ix.Cert.Security.innerV6_keyOk_fixedKeygenBase_stdQro61_5_sub_one,
  ``Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond,
  ``Ix.Cert.Security.ixVmC2p23_4096sh_fixedKeygenBase_stdQro64_uncond,
  ``Ix.Cert.Security.outerCompact_imported_stdQroFull,
  ``Ix.Cert.Security.outerCompact_noFixed_stdQroFull,
  ``Ix.Cert.Security.outerCompact_outerKeyCheck_stdQro61_5,
  ``Ix.Cert.Security.outerCompactZk_imported_stdQroFull,
  ``Ix.Cert.Security.outerCompactZk_outerZkKeyCheck_stdQro61_5,
  ``Ix.Cert.Security.outerCompact_outerKeyCheckPinnedVk_stdQroFull,
  ``Ix.Cert.Security.outerCompact_outerKeyCheckPinnedVk_stdQro61_5,
  ``Ix.Cert.Security.outerCompactZk_outerZkKeyCheckPinnedVk_stdQroFull,
  ``Ix.Cert.Security.outerCompactZk_outerZkKeyCheckPinnedVk_stdQro61_5,
  ``Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond,
  ``Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond
]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/release-05-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (populated on first build with
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt`). -/
def pinnedDigest : String := "7fd737d8c517ead1e30e2dc0e667b3d8790336e77ae9e95a9e99304ca19b1ee5"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_RELEASE05_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Ix.Cert.Security.ClosureManifest
