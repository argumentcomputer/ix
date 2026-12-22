# Verified Signature-Only Lemma Catalog (`IxCK` · `IxCC` · `CertiFRI`)

Every declaration listed below was verified against the live `ix-1.0` repository (and `CertiFRI` citations match `Ix/Cert/Security128ClosureManifest.lean` / `Ix/Cert/Aggr/KeyCanonical.lean` pinned at `CertiFRI@64a17ec8`). Search before proving a helper.

## `IxCK` — Certified Kernel, Audits & Binding Witness

### `IxCK/Kernel/Verify/Cached/SilentRef.lean` (`Ix.Kernel`)
```lean
Ix.Kernel.checkDeclsSilent_acceptsRef
Ix.Kernel.checkDeclsSilent_sound
Ix.Kernel.checkDeclsSilent_model
Ix.Kernel.checkDeclsSilent_no_proof_of_False
Ix.Kernel.checkDeclsSilent_no_proof_of_Empty
Ix.Kernel.checkDeclsSilentPre_sound
Ix.Kernel.checkDeclsSilentPre_model
Ix.Kernel.checkDeclsSilentPre_no_proof_of_False
Ix.Kernel.checkDeclsSilentPre_no_proof_of_Empty
Ix.Kernel.checkDeclsSilentAllPre_sound
Ix.Kernel.checkDeclsSilentAllPre_no_proof_of_False
Ix.Kernel.checkDeclsSilentAllPre_no_proof_of_Empty
```

### `IxCK/Kernel/Audit/SilentAudit.lean` (`Ix.Kernel.Cached`) & `TrieAudit.lean`
```lean
Ix.Kernel.Cached.checkDeclsSilent_strongModel
Ix.Kernel.Cached.checkDeclsSilent_model_values
Ix.Kernel.Cached.checkDeclsSilentPre_strongModel
Ix.Kernel.Cached.checkDeclsSilentPre_model_values
Ix.Kernel.Cached.checkDeclsSilentAllPre_strongModel
Ix.Kernel.Cached.checkDeclsSilentAllPre_model_values
Ix.Kernel.Cached.checkDeclsTrie_strongModel
Ix.Kernel.Cached.checkDeclsTrie_model_values
```

### `IxCK/Kernel/Admission.lean` (`Ix.Kernel.Admission`)
```lean
Ix.Kernel.Admission.Limits.fold
Ix.Kernel.Admission.admitBinding
Ix.Kernel.Admission.checkBytes
Ix.Kernel.Admission.checkBytesWith
Ix.Kernel.Admission.checkBytesStrict
Ix.Kernel.Admission.checkBytesUnder
Ix.Kernel.Admission.checkConstants
Ix.Kernel.Admission.checkConstantsWith_cfg
Ix.Kernel.Admission.checkConstantsUnder_cfg
Ix.Kernel.Admission.admitPinnedRoles
Ix.Kernel.Admission.admitStrict
```

### `IxCK/Kernel/Audit/{Axioms,Imports,Runtime}.lean` (`Ix.Kernel.Audit`)
```lean
Ix.Kernel.Audit.checkAxioms
Ix.Kernel.Audit.checkModules
Ix.Kernel.Audit.logicalAxioms        -- #[``propext, ``Classical.choice, ``Quot.sound]
Ix.Kernel.Audit.checkImportsWith
Ix.Kernel.Audit.checkImports
Ix.Kernel.Audit.checkRuntimeWith
Ix.Kernel.Audit.checkRuntime
```
Commands: `#guard_kernel_axioms <ident> [propext, Classical.choice, Quot.sound]`, `#guard_module_axioms <mod>+`, `#guard_module_axioms_under <prefix>+`.

### `IxCK/Kernel/Binding/Spec.lean` & `Witness.lean` (`Ix.Kernel.Binding`)
```lean
Ix.Kernel.Binding.groupOf_lt_77 : (ro : Role) → groupOf ro < 77
Ix.Kernel.Binding.PrimEqnEnv.weaken
Ix.Kernel.Binding.synthDecls_accepted
Ix.Kernel.Binding.synthEnv_has_model
Ix.Kernel.Binding.synthEnv_consistent
Ix.Kernel.Binding.synthEnv_wf
Ix.Kernel.Binding.synthEnv_storeClosed
Ix.Kernel.Binding.synthEnv_baseKit
Ix.Kernel.Binding.synthEnv_shapes
Ix.Kernel.Binding.synthEnv_primEqnEnv
Ix.Kernel.Binding.binding_108_witness
```

## `IxCC` — Certified Compiler, Wire Codecs, CT, Verify-Only & Trust Ledger

### `IxCC/IxCC/Exe/Cert/CellsGrounded.lean` (`IxCC.Exe.Cert`)
```lean
IxCC.Exe.Cert.CellsGroundedPayload.decode_eq   : decode bs = .ok p → p.encode = bs
IxCC.Exe.Cert.CellsGroundedPayload.decode_encode : (p : CellsGroundedPayload) → p.WellFormed → decode p.encode = .ok p
IxCC.Exe.Cert.attachCellsGroundedTrailer
IxCC.Exe.Cert.buildCellsGroundedExe
IxCC.Exe.Cert.buildCellsGroundedBytesExe
IxCC.Exe.Cert.verifyCellsExeBytesGrounded
IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes
IxCC.Exe.Cert.verifyCellsExeBytesGrounded_parts
IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes_parts
```

### `IxCC/IxCCCorrect/CellsGroundedSound.lean` & `CellsGroundedBytesSound.lean` (`IxCC.Correct`)
```lean
IxCC.Correct.natLib_reread_acc
IxCC.Correct.natLib_prepare_acc
IxCC.Correct.cellsGrounded_core_sound
IxCC.Correct.cellsGrounded_core_sound_shapeT
IxCC.Correct.cellsGrounded_shipped_sound
IxCC.Correct.cellsGrounded_shipped_sound_shapeT
IxCC.Correct.cellsGrounded_shipped_sound_unconditional
IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap
IxCC.Correct.correctCellsGroundedShippedStdin_reading
IxCC.Correct.correctCellsGroundedShippedStdin_unconditional
```

### `IxCC/IxCC/Recheck/{BinaryCert.lean,Proof/BinaryCert.lean}` (`IxCC.Recheck.BinaryCert`)
```lean
IxCC.Recheck.BinaryCert.magicTag4            -- #[0xE9, 0x09]
IxCC.Recheck.BinaryCert.ixVersion            -- #[0x01, 0x00]
IxCC.Recheck.BinaryCert.decode_encode_binaryCert : (bc : BinaryCert) → bc.wf → decodeBinaryCert (encodeBinaryCert bc) = .ok bc
IxCC.Recheck.BinaryCert.binaryCert_ct_verified_preserved
IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_magic
IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_version
IxCC.Recheck.BinaryCert.decodeBinaryCert_truncated_header
IxCC.Recheck.BinaryCert.decodeBinaryCert_truncated_payload
IxCC.Recheck.BinaryCert.decodeBinaryCert_trailing
IxCC.Recheck.BinaryCert.decodeBinaryCert_bad_checksum
IxCC.Recheck.BinaryCert.decodeBinaryCert_records_consistent
IxCC.Recheck.BinaryCert.toCertBackHalf_rejects_mismatch
```

### `IxCC/IxCC/Recheck/Proof/{Sound.lean,Soundness.lean,RunFir.lean}` (`IxCC.Recheck`)
```lean
IxCC.Recheck.compile_sound
IxCC.Recheck.compile_safe
IxCC.Recheck.compile_diverges
IxCC.Recheck.sound
IxCC.Recheck.sound_bytes
IxCC.Recheck.compile_sound_linked
IxCC.Recheck.compile_safe_linked
IxCC.Recheck.runLir_runFir
```

### `IxCC/IxCC/X86/Ct/{Check.lean,Proof.lean}` (`IxCC.X86.Ct`)
```lean
IxCC.X86.Ct.checkInvariants_sound      : checkInvariants text textBase entryOff policy inv = true → ConstantTime text textBase entryOff policy
IxCC.X86.Ct.ctVerifyBytes_sound        : ctVerifyBytes text textBase entryOff policy maxSteps = .ok cert → ConstantTime text textBase entryOff policy
IxCC.X86.Ct.ctCheckBytes_sound
IxCC.X86.Ct.ctCheck_sound
IxCC.X86.Ct.ctCheckProgram_sound
```

### `IxCC/IxCC/Target/VerifyOnly.lean` (`IxCC.Target.VerifyOnly`)
```lean
IxCC.Target.VerifyOnly.admitClosure
IxCC.Target.VerifyOnly.admitClosure_sound : admitClosure target env roots = .ok cert → ∀ d, Reachable env roots d → DeclPolicyOk env d
IxCC.Target.VerifyOnly.admitClosure_nodup_ids
IxCC.Target.VerifyOnly.admitClosure_error_code
IxCC.Target.VerifyOnly.admitClosure_rejects_duplicate_id
IxCC.Target.VerifyOnly.admitClosure_rejects_violation
```

### `IxCC/IxCC/Xv/Select/IsaTarget.lean` (`IxCC.Xv.Select`)
```lean
IxCC.Xv.Select.IsaTarget
IxCC.Xv.Select.IsaTarget.allowsOp_base_eq_isBase
IxCC.Xv.Select.IsaTarget.mulWideOp_allows
IxCC.Xv.Select.tierBit
IxCC.Xv.Select.programFeatures
IxCC.Xv.Select.programAllows
```

### `IxCC/IxCC/Own/Plain/Check.lean` (`IxCC.Own.Plain`) & `Tools/TrustLedger.lean`
```lean
IxCC.Own.Plain.codeEq_iff
IxCC.Own.Plain.checkBody_iff
IxCC.Own.Plain.checkBody_erases
IxCC.Own.Plain.checkFunction_domain
IxCC.Own.Plain.checkBoolPins_sound
IxCC.Tools.TrustLedger.allowedProjectCSimps
IxCC.Tools.TrustLedger.auditHygiene
```

## `CertiFRI` & `Ix.Cert` — STARK, `BLAKE2b-512` & Outer Pinned Soundness

Symbols pinned via `Ix/Cert/Security128ClosureManifest.lean`, `Ix/Cert/Aggr/KeyCanonical.lean`, `Ix/Cert/Aggr/MultiStarkAggrPcd.lean`, and `Ix/Cert/MultiStark/OuterTiling2CompiledPinnedSound.lean` (note: resolving `CertiFri.*` requires `.lake/packages/certifri-proofs` at `CertiFRI@64a17ec8`):

```text
CertiFri.P3.Blake2b.kat_empty_hex
CertiFri.P3.Blake2b.kat_personal_abc_hex
CertiFri.P3.Blake2b512Domain.initState_injective
CertiFri.P3.Blake2b512Domain.v6Zk_initState_ne_nonZk
CertiFri.P3.card_digest64
CertiFri.P3.Wire.encodeKey_of_decodeKey
CertiFri.P3.KeyChecked.keyChecksPinnedImported_spec
CertiFri.P3.Exec.curveListCA_fp3
CertiFri.P3.Exec.goldilocksExt3_soundness_sponge_blake2b512_johnson_128_unconditional
CertiFri.P3.Exec.goldilocksExt3_v6Zk_soundness_blake2b512_johnson_128_unconditional
CertiFri.P3.GoldilocksExt3.rbrSound_starkTensor_ud
CertiFri.P3.GoldilocksExt3.rbrSound_pcsTensor_johnson
CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorPruned_digest64
CertiFri.P3.Exec.v6Zk_hvzk
```

In-tree `Ix.Cert` capstones:
```lean
Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith
Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core_capped
Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_bits_123
Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedVk_bits_124
Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_sound_bits_124_ep1
Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1
Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_rejects_wrong_vk_pure
```
