# Claim binder inventory

511 theorems, 44829 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked` — 1–31
* `CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked` — 1–8, 32–34, 10–12, 35–37, 15–16, 38, 18–19, 39–41, 21–30, 42
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 43–66, 6, 67–91, 88–89, 92–93, 91, 88–89, 94
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 43–66, 6, 67–68, 95, 71–91, 88–89, 92–93, 91, 88–89, 94
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 43–48, 50–56, 58–66, 6, 67–68, 95–96, 72–77, 97, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 45–48, 50–54, 61–66, 98, 6, 67–70, 96, 72, 99, 74–77, 100, 79–84, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 101–113
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 101–105, 114–120
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 121–123, 101–102, 124–132
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 101–102, 133, 104, 134–135, 115–116, 136–137, 112–113
* `Ix.Cert.Aggr.aggregated_root_sound` — 138–172, 101–102, 173–178
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 179, 8, 180–182, 19, 39–41, 21, 183–184, 24–27, 185, 29, 186–187
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 188, 7, 179, 8, 189–191, 182, 19, 39, 21, 183–184, 24–27, 185, 29, 186, 192
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 193–200, 197–198, 201–204, 201, 205
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 206–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 206–210, 227–228, 213–218, 88, 229–230, 221, 67, 222, 79, 216, 81, 224, 226
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 206–209, 231–233, 227, 234–238, 213–218, 88, 229–230, 221, 67, 222, 79, 216, 81, 224, 226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 239–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 239, 243, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 239, 244, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 239, 245, 241, 246, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 239, 247–255, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 241, 256, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 239, 257–258, 249–255, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 241, 259, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 239, 260, 241, 246, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 261, 232–233, 189, 262–265, 182, 266–268, 6, 269, 67–69, 270, 79, 216, 81, 223–224, 271–272
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 206, 273–276, 193, 261, 232–233, 277–282, 79, 216, 81, 223–226
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 206, 193, 208–210, 261, 232–233, 283–285, 278–279, 286, 79, 216, 81, 223–226
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 287–311, 305–306, 312–315, 302–303, 316–318
* `Ix.Cert.Security.guardedArity_soundness_133` — 319–320, 232–233, 321–326, 182, 6, 79, 216, 81, 224, 272
* `Ix.Cert.Security.guardedField_soundness_133` — 319–320, 232–233, 321–325, 182, 6, 79, 216, 81, 224, 272
* `Ix.Cert.Security.guardedMemo_soundness_133` — 319–320, 232–233, 43–44, 54, 327–330, 321–325, 182, 6, 79, 216, 81, 224, 272
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 319–320, 232–233, 321–326, 182, 6, 79, 216, 81, 224, 272
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 319–320, 232–233, 321–326, 182, 6, 79, 216, 81, 224, 272
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 188, 7, 189–190, 19, 39, 21, 331, 23, 332, 25–27, 333–336
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 179, 8, 180–182, 19, 39–41, 21, 183–184, 24–27, 185, 29, 186, 337
* `Ix.HostAdmission.Checked.no_empty_type` — 338–345, 314–315, 346–348
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 338–343
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 349, 339, 350–352, 342, 353–357, 344, 358, 314–315, 346, 359, 348
* `Ix.Kernel.model_exists` — 360–361, 339, 362–365
* `Ix.Kernel.model_exists_cfg` — 360–361, 339, 362–363, 366, 364, 367
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 368–386, 342, 387–398
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 399, 385, 400–403, 342, 404–408, 378, 409–470, 469, 471, 469, 472, 469, 473–475, 469, 476, 474–475, 477–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 496–497, 499, 501–506
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 399, 385, 400–403, 342, 404–408, 378, 409–413, 507–508, 416–438, 509, 440–470, 469, 471, 469, 472, 469, 473–475, 469, 476, 474–475, 477–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 496–497, 499, 501–506
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 385, 510–525, 378–379, 526, 437, 527, 144, 528–531, 139–141, 145, 532–553, 408, 554–560, 443–452, 159, 561–574, 150, 575–591, 55, 592–607, 457–468, 608–613, 469–470, 469, 471, 469, 472, 469, 473–475, 469, 476, 474–475, 477–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 496–497, 499, 501–506
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 361, 339, 614, 135, 615–625
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 626–630, 525, 631–633, 379, 634–671
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 413, 672, 54, 643–645, 673–676, 653–655, 677–678, 545, 679–685, 683, 686–691, 685, 692–699
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 626–628, 630, 525, 631–633, 379, 634–645, 700, 647–655, 701–702, 658, 703–706, 663–667, 707–709
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 413, 710–722, 720–721, 723–724, 711–722, 720–721, 723–724
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 413, 672, 54, 643–645, 673–674, 710, 676, 653–655, 677–678, 545, 679–682, 701, 725, 658, 726–727, 705–706, 663, 728–734
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 626–628, 630, 525, 631, 735, 371, 540, 384, 643–644, 736–747
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 413, 748, 711–722, 720–721, 723–724, 711–722, 720–721, 723–724
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 749–755, 342, 756–766, 763, 767–770, 309–310, 759–764, 771–777, 309–310, 778, 314–315
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 779, 54, 780, 590–591, 781–782, 144, 783–785, 261, 232, 786, 193, 787–792, 190, 278, 189, 262–263, 793–798, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 55, 779, 54, 780, 590–591, 781–782, 144, 783–785, 261, 232, 786, 193, 787–792, 190, 278, 189, 262–263, 793–796, 803–804, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 385, 805–851, 53, 852–873, 6, 79, 874, 81, 223, 875–880
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 385, 881–882, 805–834, 883–884, 837–851, 53, 852–868, 885–886, 871–873, 6, 79, 874, 81, 223, 875–880
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–800
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 675, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–800
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–800
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 675, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–800
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–800
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 675, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–800
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 675, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 675, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 675, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 361, 339, 55, 909, 779, 54, 910–911, 590–591, 781–782, 784, 892, 144, 912, 785, 261, 232, 786, 193, 787–789, 913, 896, 190, 278, 189, 262–263, 793, 897–899, 914–915, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908
* `IxVM.Refinement.Endpoint.circuitComposed` — 144, 916–918, 141, 919–920, 145, 921–938, 176, 939, 178
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 144, 916–918, 141, 919–920, 145, 921–938, 176, 939, 178
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 144, 916–918, 141, 919–920, 145, 921–938, 176, 939, 178
* `Refine.Aggr.ChildObserved.single` — 940–942, 672, 943–950, 949, 951–955, 952–957, 954, 958, 954, 958–960, 949, 961–963, 949, 964–966, 954, 967–971, 952, 972, 954–955, 973–978, 962, 979, 973, 980, 962, 981–983, 977, 984, 962, 979, 982, 985, 977, 984, 962, 979, 982, 986, 977, 984, 962, 979, 982, 987, 977, 984, 962, 979
* `Refine.Aggr.FixedActive.result` — 988–995, 942, 996–1000
* `Refine.Aggr.FixedAllowed.entry_blob` — 1001–1018, 942, 1019–1049
* `Refine.Aggr.FixedBatch.body` — 988, 1050–1052, 942, 1053, 997, 1054–1062, 1061, 1063, 1061, 1064, 1061, 1065, 1061, 1066, 1061, 1067, 1061, 1068, 1061, 1069
* `Refine.Aggr.FixedBatch.calculations` — 988, 940, 1050, 942, 996–997, 1070–1071
* `Refine.Aggr.FixedBatch.canonical` — 940, 1072, 1050, 1073–1076
* `Refine.Aggr.FixedBatch.canonical_size` — 1077, 1050, 1078
* `Refine.Aggr.FixedBatch.entry` — 988, 1079, 941, 1072, 942, 1053, 997, 1054–1055, 1080, 947–950, 949, 951–955, 952–957, 954, 958, 954, 958–960, 949, 961–963, 949, 964–966, 954, 967–971, 952, 972, 954–955, 973–978, 962, 979, 973, 980, 962, 981–983, 977, 984, 962, 979, 982, 985, 977, 984, 962, 979, 982, 986, 977, 984, 962, 979, 982, 987, 977, 984, 962, 979, 1081–1083, 1061, 1084–1086, 1061, 1087
* `Refine.Aggr.FixedBatch.extract` — 988, 940, 1088, 54, 1089–1090, 1002, 1091–1092, 942, 1053, 997, 1093–1097, 1061–1062, 1061, 1063, 1061, 1064, 1061, 1065, 1061, 1066, 1061, 1067, 1061, 1068, 1061, 1069, 1061, 1084, 1081–1083, 1098–1100, 1061, 1087, 1101–1105
* `Refine.Aggr.FixedBatch.pinned` — 940, 1072, 1050, 989, 1073–1076, 1106–1109
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 940, 989, 1110–1111
* `Refine.Aggr.FixedBinding.bridge` — 988, 1079, 1090, 1001–1002, 1091, 941–942, 996–997, 1112–1116, 1097, 1061, 1117
* `Refine.Aggr.FixedBinding.catalog` — 988, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1115, 1119, 1097, 1061, 1120, 1061, 1121
* `Refine.Aggr.FixedBinding.cross` — 988, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1115, 1122, 1097, 1061, 1120, 1061, 1121
* `Refine.Aggr.FixedBinding.discharge` — 988, 1123, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1115, 1124, 1097, 1061, 1120, 1061, 1121
* `Refine.Aggr.FixedBinding.dynamic` — 988, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1115, 1125, 1097, 1061, 1126, 1061, 1117, 1061, 1117
* `Refine.Aggr.FixedBinding.eval` — 988, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1115, 1127, 1097, 1061, 1120, 1061, 1121
* `Refine.Aggr.FixedBudget.extract` — 988, 940, 989, 1088, 54, 1089–1090, 1002, 1091–1092, 942, 1053, 997, 1128–1129, 1106, 1108, 1094–1097, 1061–1062, 1061, 1063, 1061, 1064, 1061, 1065, 1061, 1066, 1061, 1067, 1061, 1068, 1061, 1069, 1061, 1084, 1081–1083, 1130, 1105
* `Refine.Aggr.FixedBudget.result` — 988, 940, 989, 1050, 942, 996, 1131, 997, 1132–1133, 1129, 1106, 1134, 1058, 1135–1137
* `Refine.Aggr.FixedChallenge.transcript` — 940, 1072, 989, 1050, 988, 1138, 1129, 1106, 1074, 1139, 1075, 1135, 1140–1143, 942, 996, 1131, 1144–1152, 1136, 1153–1155
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1156–1161, 45, 1162–1165, 61, 1166–1172
* `Refine.Aggr.FixedChildBridge.of_leaf` — 940, 1173–1175, 47–48, 1176, 841, 1177–1181, 1105, 1182
* `Refine.Aggr.FixedChildBridge.of_recursive` — 940, 45, 1173–1175, 47–48, 1183–1184, 1177, 61, 1185–1193
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1156–1161, 1184, 45, 1174–1175, 1164–1165, 1194–1197
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 319, 1072, 1077, 1198–1201
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 319, 1072, 1077, 1198–1200, 1202
* `Refine.Aggr.FixedClaims.leaf` — 942, 1203–1204, 1053, 997, 1205, 941, 1206, 988, 54, 1072, 1092, 1207–1212, 1095, 1213–1221
* `Refine.Aggr.FixedClaims.recursive` — 942, 1203–1204, 1053, 997, 1205, 941, 1206, 988, 1173–1174, 1222, 1089, 1223–1224, 1092, 1225–1226, 1207–1208, 1227–1230, 1209–1210, 1231–1232, 1211, 1055, 1212, 1233–1238, 1218, 1239–1246, 1104, 1247–1248
* `Refine.Aggr.FixedComp.result` — 988, 1249–1250, 942, 1053, 997, 1251–1272, 941, 1273–1276
* `Refine.Aggr.FixedDispatch.leaf` — 988, 1079, 1089, 942, 1053, 997, 54, 1090, 1002, 1091–1092, 1277–1278, 1212, 1095, 1279–1280, 1061, 1281, 1081–1083, 1061, 1087
* `Refine.Aggr.FixedDispatch.recursive` — 988, 1173–1174, 1089, 1092, 942, 1053, 997, 1277, 1055, 1212, 1233–1235, 1282–1284, 1104, 1247–1248
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285, 1175, 997, 1286–1287, 1061, 1126, 1061, 1117
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 988, 940, 45, 1173–1175, 997, 47–48, 1183, 1176, 1184, 841, 1177, 61, 1178, 1185, 1179, 1186–1187, 1180, 1188–1189, 1288–1289, 1191, 1105, 1182, 1192–1193
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 988, 1175, 997, 1290–1292, 1061, 1126, 1061, 1117, 1293–1294
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1295–1297
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285, 1175, 1298, 1286, 1299–1301
* `Refine.Aggr.FixedEntry.result` — 988, 1091, 1118, 941–942, 996–997, 1302–1303, 1061, 1117
* `Refine.Aggr.FixedEval.result` — 988, 1304–1305, 1256, 1306–1310, 941–942, 1053, 997, 1311–1314
* `Refine.Aggr.FixedExecution.calls` — 988, 940, 1072, 989, 1050, 997, 1315, 1129, 1106, 1316, 1135, 1097, 1317–1318
* `Refine.Aggr.FixedExecution.extract` — 988, 940, 989, 1088, 54, 1089–1090, 1002, 1091–1092, 942, 1053, 997, 1315, 1129, 1106, 1108, 1094–1097, 1061–1062, 1061, 1063, 1061, 1064, 1061, 1065, 1061, 1066, 1061, 1067, 1061, 1068, 1061, 1069, 1061, 1084, 1081–1083, 1319–1320, 1105
* `Refine.Aggr.FixedFingerprint.result` — 988, 1305, 1256, 1306, 1321, 1304, 672, 1322–1326, 941–942, 996–997, 1327–1330, 1313, 1331–1334
* `Refine.Aggr.FixedInputs.pull` — 988–989, 1304, 1335, 942, 996, 1092, 997, 1336–1340
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 988, 942, 1053, 1150, 941, 1088, 1341–1344
* `Refine.Aggr.FixedLimbs.result` — 988, 1345, 942, 996, 1092, 997, 1346–1347
* `Refine.Aggr.FixedLoader.load_sys_one` — 1079, 1090, 941–942, 1053, 997, 1348, 1280, 1349–1350
* `Refine.Aggr.FixedLogup.result` — 988, 1304, 1321, 672, 1351–1352, 1305, 1256, 1261, 1353–1354, 1323, 942, 1263–1272, 1355, 1308, 1356, 1273, 1357–1371, 941, 1053, 997, 1372–1379
* `Refine.Aggr.FixedLookup.lookup` — 988–989, 1304, 1335, 942, 996, 1092, 997, 1380, 1338–1339, 1381
* `Refine.Aggr.FixedMaps.circuit` — 988, 942, 996, 1092, 997, 1335, 989, 1382–1384
* `Refine.Aggr.FixedMeta.read` — 988–990, 1335, 1251, 942, 996–997, 1092, 1385–1397, 1384, 1398–1408
* `Refine.Aggr.FixedNode.circuit` — 988–990, 1335, 1251, 942, 996, 1092, 997, 1409, 1397, 1384
* `Refine.Aggr.FixedNode.reads` — 988–989, 1304–1305, 1410–1411, 1335, 942, 996, 1092, 997, 1412–1413
* `Refine.Aggr.FixedOodLoop.result` — 988–989, 1414–1426, 1259, 1257–1258, 1261, 1427–1428, 1265, 1271, 1429–1438, 941–942, 1053, 1150, 1439–1455
* `Refine.Aggr.FixedPair.pair` — 988, 1456–1457, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1458–1459, 1097, 1061, 1120, 1061, 1121
* `Refine.Aggr.FixedPair.structural` — 988, 1456–1457, 1079, 1090, 1001–1002, 1091, 1118, 941–942, 996–997, 1458, 1460, 1097, 1061, 1120, 1061, 1121
* `Refine.Aggr.FixedPair.wrap` — 988, 1123, 1079, 1090, 1001–1002, 1091, 941–942, 996–997, 1461, 1458, 1462, 1061, 1117, 1294, 1463–1465
* `Refine.Aggr.FixedParent.child` — 988, 940, 989, 1173–1174, 1089, 1092, 942, 996–997, 1466, 1129, 1106, 1108, 1467–1473, 1097, 1317
* `Refine.Aggr.FixedParent.covered_miss_le` — 121, 1474, 26, 1475
* `Refine.Aggr.FixedParent.extract` — 988, 940, 989, 1174–1175, 942, 996–997, 941, 1476, 1466, 1129, 1106, 1108, 1471, 1477–1478, 1097, 1317, 1061, 1117, 1479–1482
* `Refine.Aggr.FixedParent.of_replay` — 988, 940, 989, 1174–1175, 942, 996, 941, 997, 1483–1484, 1061, 1117, 1479–1482
* `Refine.Aggr.FixedPinLoop.result` — 988, 990–991, 1485–1486, 1131, 1487, 941–942, 996–997, 1488–1493
* `Refine.Aggr.FixedPinRows.result` — 988–991, 1494, 992, 1495, 993, 1145, 942, 996–997, 1496–1499
* `Refine.Aggr.FixedPolicy.extract` — 988, 940, 989, 1088, 54, 1089–1090, 1002, 1091–1092, 942, 1053, 997, 1500, 1129, 1106, 1108, 1094–1097, 1061–1062, 1061, 1063, 1061, 1064, 1061, 1065, 1061, 1066, 1061, 1067, 1061, 1068, 1061, 1069, 1061, 1084, 1081–1083, 1099, 1501, 1105
* `Refine.Aggr.FixedPolicy.tableFacts` — 988–989, 997, 1050, 942, 996, 940, 1502, 1055, 1073, 1106, 1503, 1070
* `Refine.Aggr.FixedPolicy.widths` — 988–989, 997, 1050, 942, 996, 1504, 1058, 1070, 1505
* `Refine.Aggr.FixedPrep.merkle` — 988, 942, 996, 1206, 997, 1506–1508
* `Refine.Aggr.FixedPrep.result` — 988, 942, 996, 1206, 997, 1506–1508
* `Refine.Aggr.FixedRangeEntry.child` — 988, 1173–1174, 942, 996, 941, 997, 1089, 1509, 1233–1235, 1510, 1283–1284, 1061, 1117, 1104, 1247–1248
* `Refine.Aggr.FixedRangeEntry.join` — 988, 1173–1174, 942, 996, 941, 1118, 997, 1509, 1233–1235, 1511, 1283–1284, 1061, 1512, 1061, 1513, 1061, 1117, 1104, 1247–1248, 1061, 1117, 1104, 1247–1248, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117
* `Refine.Aggr.FixedRangeEntry.leaf` — 988, 942, 996, 941, 1118, 997, 1514–1515, 1341, 1509, 1516–1518, 1283, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117
* `Refine.Aggr.FixedRangeEntry.output` — 988, 942, 996, 941, 1118, 997, 1509, 1519, 1097
* `Refine.Aggr.FixedRangeEntry.root` — 988, 1173–1174, 942, 996, 941, 1118, 997, 1341, 1509, 1516, 1520, 1233–1235, 1521, 1283–1284, 1061, 1512, 1061, 1117, 1104, 1247–1248, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117, 1061, 1117
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 121, 1474, 26, 1475
* `Refine.Aggr.FixedRangeExecution.extract` — 988, 940, 989, 1174–1175, 942, 996, 941, 997, 1522, 1483, 1317, 1061, 1117, 1479–1482
* `Refine.Aggr.FixedRangeExecution.of_replay` — 988, 940, 989, 1174–1175, 942, 996, 941, 997, 1522, 1483–1484, 1061, 1117, 1479–1482
* `Refine.Aggr.FixedRangeLeaf.verify` — 988, 940, 989, 997, 996, 1523–1525, 1208, 1526, 1131, 1144, 1487, 1146–1149, 1527–1528, 1129, 1106, 1529–1536, 1097, 1317, 1537–1539, 1061, 1117, 1061, 1117
* `Refine.Aggr.FixedRangeTree.join` — 940, 989, 1173–1175, 1540–1543, 1541–1551
* `Refine.Aggr.FixedRangeTree.leaf` — 940, 989, 1173–1175, 1552
* `Refine.Aggr.FixedRangeTree.reconstruct` — 940, 989, 1173–1174, 1523, 1553–1562, 1537–1538
* `Refine.Aggr.FixedRangeTree.result` — 940, 989, 1173–1175, 1129, 1106, 1074, 1108, 1563, 1541–1543, 1564–1567, 1191, 1105
* `Refine.Aggr.FixedRecursive.extract_lenient` — 988, 1079, 1222, 1089, 941, 1568, 942, 1225, 1053, 1229–1230, 1569, 1055, 1570–1572, 1244–1245, 1573–1574, 947–950, 949, 951–955, 952–957, 954, 958, 954, 958–960, 949, 961–963, 949, 964–966, 954, 967–971, 952, 972, 954–955, 973–978, 962, 979, 973, 980, 962, 981–983, 977, 984, 962, 979, 982, 985, 977, 984, 962, 979, 982, 986, 977, 984, 962, 979, 982, 987, 977, 984, 962, 979
* `Refine.Aggr.FixedRecursive.extract_pinned` — 988, 1079, 1222, 1089, 941, 1568, 942, 1225, 1053, 1229–1230, 1569, 1055, 1570–1572, 1244–1246, 1573–1575, 1104, 1247
* `Refine.Aggr.FixedRecursive.result` — 988, 1222, 1089, 941–942, 1225, 1053, 1229–1230, 1569, 1173–1174, 1055, 1233, 1236, 1572, 1244–1246, 1573–1574, 1576–1578, 1104, 1247–1248
* `Refine.Aggr.FixedRomPull.result` — 988–989, 1304, 1335, 942, 996, 1092, 997, 1579–1584
* `Refine.Aggr.FixedRoots.facts` — 988–989, 1335, 990, 1251–1252, 1585, 1397, 1586
* `Refine.Aggr.FixedRoots.result` — 988, 1304, 1321, 672, 1305, 1587, 1256, 1306, 1362, 1261, 1429, 1437, 941–942, 996–997, 1588–1589, 1356, 1590–1593, 1313, 1594
* `Refine.Aggr.FixedSamples.bound` — 997, 1595–1598, 941–942, 1053, 1599–1602
* `Refine.Aggr.FixedSamples.covered_failure_le` — 121, 1474, 26, 1475
* `Refine.Aggr.FixedSamples.failure` — 997, 1603, 1083, 1604–1605, 1083, 1606
* `Refine.Aggr.FixedSamples.twoRejected` — 1164, 997, 1607, 1603
* `Refine.Aggr.FixedShard.result` — 672, 988–989, 1414, 1608–1611, 1257–1258, 1612, 1495, 1131, 1613–1617, 1145, 941–942, 1053, 997, 1618–1638
* `Refine.Aggr.FixedShardLoop.shards` — 988, 940, 1072, 1050, 997, 1639, 1316, 1318, 942, 996, 1131, 1487, 1145, 1149, 1146–1148, 1640, 1092, 1150, 1641–1650
* `Refine.Aggr.FixedSplit.result` — 988–990, 1651, 1418, 991, 1495, 942, 996, 994–995, 1487, 1616, 1144, 997, 1652–1658
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 988, 940, 45, 989, 1184, 841, 1285, 1659
* `Refine.Aggr.FixedTraversal.extract_range` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285–1286, 1660–1662, 1175, 1663–1665, 1191, 1666–1671
* `Refine.Aggr.FixedTraversal.extract_tree` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285–1286, 1660–1662, 1175, 1672, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1680–1682
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1683
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 988, 940, 989, 1184, 1684–1688
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1680, 1689–1692, 1061, 1117, 1693, 1537–1538, 1541–1543, 1541–1543, 1694–1699
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285–1286, 1660–1661, 1175, 1700–1701, 1664–1665, 1191, 1105, 1702, 1668–1671
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1680, 1689–1691, 1703–1705, 1061, 1117, 1693
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 940, 47–48, 841, 1175, 1165, 1170
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285–1286, 1660–1662, 1523, 1706–1707
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1680, 1689, 1708–1709
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1680, 1689, 1710
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1184, 1174–1175, 1165, 1711
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1184, 841, 1712, 1174–1175, 1165, 1713
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 988, 940, 45, 989, 1184, 1285, 1660–1662, 1175, 1680, 1689, 1714
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 988, 940, 45, 989, 47–48, 1183, 1176, 1184, 841, 1285–1286, 1660–1661, 1715–1717, 1191
* `Refine.Aggr.FixedVerifiedNode.extract` — 1718, 940, 989, 54, 47–48, 52–53, 50–51, 1156–1161, 1164, 45, 1662, 1719–1722, 1522, 1466, 1129, 1106, 1108, 1723–1724, 609, 1725, 611–613, 1726–1728, 178, 1729–1730, 1061, 1117, 1479–1482
* `Refine.Aggr.FixedVerifier.acceptance` — 988, 940, 1072, 989, 1050, 997, 942, 996, 1315, 1129, 1106, 1108, 1316, 1135, 1097, 1070, 1731, 1317–1318, 1105
* `Refine.Aggr.FixedVerifier.extract` — 988, 940, 989, 1088, 54, 1089–1090, 1002, 1091–1092, 942, 1053, 997, 1466, 1129, 1106, 1108, 1094–1097, 1061–1062, 1061, 1063, 1061, 1064, 1061, 1065, 1061, 1066, 1061, 1067, 1061, 1068, 1061, 1069, 1061, 1084, 1081–1083, 1319, 1105
* `Refine.Aggr.FixedVerifier.gates` — 988, 940, 989, 1088, 54, 1089–1090, 1002, 1091–1092, 942, 1053, 997, 1466, 1129, 1106, 1108, 1094–1097, 1284, 1732, 233, 1733–1735, 1105, 1736
* `Refine.Aggr.FixedVerifier.ood` — 988–989, 1414, 1737, 1418–1426, 1259, 1257–1258, 1261, 1427–1428, 1265, 1271, 1429–1438, 941–942, 1053, 1150, 1439–1455
* `Refine.Aggr.FixedVerifier.output` — 940, 1072, 1050, 54, 1569, 1092, 1316, 1738–1741
* `Refine.Aggr.FixedVerifier.shards` — 988, 940, 1072, 989, 1050, 997, 942, 996, 1742–1743, 1129, 1106, 1316, 1135, 1097, 1317, 1070, 1744, 1608, 1335, 1610, 1495, 1131, 1487, 1614, 1617, 1615–1616, 1145, 941–942, 996, 1150, 1745, 1641, 1746–1756, 1498, 1757
* `Refine.Aggr.FixedWeights.weights` — 988–989, 997, 942, 1053, 1092, 1758–1762
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1770–1771, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1770–1771, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1770–1771, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 399, 361, 339, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1772–1773, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1770–1771, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1770–1771, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1770–1771, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 399, 361, 339, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 262–263, 793–796, 1772–1773, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 399, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 847, 1775–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1184, 841, 1662, 1174, 1794, 1661, 43–44, 1177, 1795–1803
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1184, 841, 1662, 1804, 1661, 43–44, 1805–1807, 1798–1803
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1184, 841, 1808, 1662, 1804, 1661, 43–44, 1809–1810, 1807, 1811
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1184, 841, 1662, 1164, 1661, 1812–1818, 1177, 1819, 1795, 1820–1824, 1821–1823, 1825, 1799–1803, 1799–1803, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873–1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873–1885, 74–77, 1886, 1893, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 399, 385, 101–102, 1894, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873–1877, 1880, 1895, 1881–1884, 1191, 1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1880, 1895, 1881–1884, 1191, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 399, 385, 101–102, 1894, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873–1877, 1880, 1895, 1881–1884, 1191, 1885, 74–77, 1886, 1893, 79–91, 88–90, 1888, 1880, 1895, 1881–1884, 1191, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 399, 385, 101–102, 1896, 104, 1897, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 1874–1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 399, 385, 1898–1904, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 1874–1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 399, 385, 1898–1904, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1874–1885, 74–77, 1886, 1893, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 399, 385, 1898–1904, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 1874–1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 399, 361, 339, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873–1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826, 1905, 479, 486–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 399, 361, 339, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873–1885, 74–77, 1886, 1893, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826, 1905, 479, 486–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873–1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873–1885, 74–77, 1886, 1893, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 1885, 74–77, 1886–1887, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 399, 385, 101–102, 1896, 104, 1897, 49, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873, 71–77, 1906, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1896, 67–70, 67–69, 1873, 71–77, 1912, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1913, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873, 71–77, 1912, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 123, 101–102, 67–70, 67–69, 1873, 71–77, 1912, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 399, 385, 101–102, 1914, 104, 1915, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873, 71–77, 1912, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1914, 67–70, 67–69, 1873, 71–77, 1912, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 399, 385, 1898–1904, 49, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873, 71–77, 1906, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 1898–1904, 67–70, 67–69, 1873, 71–77, 1912, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 399, 385, 101–102, 1896, 104, 1897, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873, 96, 72–77, 1916, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1896, 67–70, 67–69, 1873, 96, 72–77, 1917, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1913, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873, 96, 72–77, 1917, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 123, 101–102, 67–70, 67–69, 1873, 96, 72–77, 1917, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 399, 385, 101–102, 1914, 104, 1915, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873, 96, 72–77, 1917, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1914, 67–70, 67–69, 1873, 96, 72–77, 1917, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 399, 385, 1898–1904, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873, 96, 72–77, 1916, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 1898–1904, 67–70, 67–69, 1873, 96, 72–77, 1917, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1662, 1173–1174, 1198, 1918–1924
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1662, 1925
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1662, 47–48, 52–53, 50–51, 1156–1161, 1164, 45, 1719–1721, 1926
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1662, 43–44, 1174–1175, 1927–1932
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1662, 47–48, 52–53, 50–51, 1156–1161, 1164, 45, 43–44, 1719–1721, 1933–1935, 1926, 1936–1938, 1932
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1156–1159, 45, 43–44, 1939–1940, 1719–1721, 1933–1935, 1941–1942, 1942–1944, 1936–1938, 1932, 1945–1946, 87, 1947–1948, 1799–1803
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1174–1175, 1927
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1184, 841, 1174–1175, 43–44, 1949, 1164, 1950, 1661, 1951–1954, 1799–1803
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1184, 43–44, 385, 55, 1955–1956, 846, 849, 892, 847, 1957–1958, 841, 46, 48, 53, 1861–1864, 1959, 1909, 66, 64, 1868, 1910–1911, 510, 1960–1970, 26, 1971–1976, 88–90, 1888, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1662, 1174–1175, 1927
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1662, 1977, 47–48, 1978–1984, 1164, 1985–1989
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1662, 1977, 47–48, 1978, 1985–1986
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1914, 104, 1915, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 6, 71–77, 2006, 79, 2007, 81, 2008–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 399, 385, 123, 101–102, 1913, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 6, 96, 72–77, 2019, 79, 2007, 81, 2008–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1914, 104, 1915, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 6, 71–77, 2006, 79, 2007, 81, 2008, 2010–2011, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1913, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 6, 96, 72–77, 2019, 79, 2007, 81, 2008, 2010–2011, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1914, 104, 1915, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 6, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 2006, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1913, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 6, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 2019, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2043, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 6, 2044–2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 71–77, 2006, 79, 2007, 81, 2008, 2010–2011, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2043, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 6, 2044–2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 96, 72–77, 2019, 79, 2007, 81, 2008, 2010–2011, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2043, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 2053–2054, 2044–2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2055–2056, 71–77, 2006, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2043, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2053–2054, 2044–2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2049, 609, 2050, 611–613, 2051–2052, 2055–2056, 96, 72–77, 2019, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 510, 1969, 2064, 1961, 2065–2067, 1970, 26, 1971, 2068
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 121, 1474, 26, 1475
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 121, 1474, 26, 1475
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 121, 1474, 26, 1475
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1164, 1554, 2069–2071
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 988, 940, 45, 989, 47–48, 53, 1183, 1176, 1184, 841, 1285, 385, 1286, 55, 1955–1956, 846, 849, 892, 847, 1957–1958, 1861–1864, 1959, 1909, 66, 1868, 1910, 2072, 1660–1662, 1175, 1672, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073–2074, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 988, 940, 45, 989, 47–48, 53, 1183, 1176, 1184, 841, 1285, 385, 1286, 55, 1955–1956, 846, 849, 892, 847, 1957–1958, 1861–1864, 1959, 1909, 66, 1868, 1910, 2072, 1813, 1817, 2075, 1072, 2076–2078, 1660–1661, 1175, 2079, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073–2074, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 2080–2081
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 940, 47–48, 53, 841, 385, 55, 1955–1956, 846, 849, 892, 847, 1957–1958, 1861–1864, 1959, 1909, 66, 1178, 1868, 1910, 2072, 2082–2086, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826, 2087, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1850, 2088, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 2089, 1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 2089, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 988, 940, 45, 989, 47–48, 52–53, 50–51, 1156–1159, 1183, 1176, 1184, 841, 1285, 1939–1940, 1286, 62–63, 2090, 1941–1942, 2091, 1942, 2092–2096, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 940, 1072, 1077, 54, 1732, 233, 1733–1734, 1073, 2097, 1738, 1735–1736
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 881, 805–828, 830–833, 883–884, 834, 2136–2141, 1997–1998, 2142–2143, 2023–2029, 2144–2146, 101–102, 1896, 104, 2147–2178
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2136–2141, 2144, 101–102, 1896, 104, 2147–2177, 2179
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2136–2141, 2144, 123, 101–102, 1913, 2148–2177, 2180
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2136–2141, 2144, 101–102, 1914, 104, 2181, 2148–2177, 2182
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2136–2141, 2144, 2148–2165, 2183, 2166, 2184, 2168–2174, 2185, 2176–2177, 2186–2187
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2137, 2140, 2188–2191, 2023–2024, 2192, 2026–2028, 2193–2196, 2148–2152, 2197, 2154–2156, 2198–2200, 2160–2161, 2163, 2201–2203, 2171, 2204–2207
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 2138, 2137, 2141, 2140, 2188–2191, 2023–2024, 2192, 2026–2028, 2193–2196, 101–102, 1896, 104, 2147–2152, 2208, 2154–2156, 2209–2211, 2160–2161, 2164, 2163, 2201, 2212–2214, 2172, 2171, 2204, 2215–2218
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 2138, 2137, 2141, 2140, 2188–2191, 2023–2024, 2192, 2026–2028, 2193–2196, 123, 101–102, 1913, 2148–2152, 2208, 2154–2156, 2209–2211, 2160–2161, 2164, 2163, 2201, 2212–2214, 2172, 2171, 2204, 2215–2217, 2219
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 2138, 2137, 2141, 2140, 2188–2191, 2023–2024, 2192, 2026–2028, 2193–2196, 101–102, 1914, 104, 2181, 2148–2152, 2208, 2154–2156, 2209–2211, 2160–2161, 2164, 2163, 2201, 2212–2214, 2172, 2171, 2204, 2215–2217, 2220
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 2138, 2137, 2141, 2140, 1997–1998, 2142–2143, 2023–2029, 2144–2146, 2148–2152, 2208, 2154–2156, 2221–2223, 2160–2161, 2164, 2163, 2165, 2183, 2224–2226, 2172, 2171, 2173, 2227–2231
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 399, 385, 882, 2098–2115, 2232–2233, 2118–2124, 2234–2235, 846, 849, 2236, 847, 2237, 850–851, 53, 852–856, 2238–2239, 860–862, 864–865, 2240–2244, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 2138, 2137, 2141, 2140, 1997–1998, 2142–2143, 2023–2029, 2144–2146, 2148–2152, 2208, 2154–2156, 2221–2223, 2160–2161, 2164, 2163, 2165, 2183, 2224–2226, 2172, 2171, 2173, 2227–2231
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2137, 2140, 2148–2152, 2245, 2154–2156, 2246–2248, 2160–2161, 2163, 2183, 2249, 2171, 2250–2252
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2137, 2140, 1997–1998, 2142–2143, 2023–2029, 2144–2146, 2148–2152, 2253, 2154–2156, 2254–2256, 2160–2161, 2165, 2163, 2257–2258, 2173, 2171, 2259–2262
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 399, 361, 339, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2263, 896, 190, 278, 189, 2264, 793, 897–899, 2265–2266, 6, 79, 216, 81, 224, 800
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1812–1813, 47–48, 1184, 841, 1814–1817, 1661, 1164, 2267–2269, 1072, 2077, 2270–2271, 1799–1803, 1799–1803, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 2272, 2081
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1184, 841, 1174–1175, 1927, 2273–2274
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1184, 2275, 1934–1935, 1662, 2276–2278
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 385, 206, 273–274, 1995, 276, 1996–2005, 43–44, 47, 1184, 55, 1955–1956, 846, 849, 892, 847, 1957–1958, 841, 46, 48, 53, 1861–1864, 1959, 1909, 66, 64, 1868, 1910–1911, 2279–2281, 77, 2282, 79, 216, 81, 2009, 224, 2283, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 385, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 43–44, 47, 1184, 55, 1955–1956, 846, 849, 892, 847, 1957–1958, 841, 46, 48, 53, 1861–1864, 1959, 1909, 66, 64, 1868, 1910–1911, 2279–2281, 77, 2282, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 239, 2296, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 1885, 74–77, 2297, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 1885, 74–77, 2297, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2299–2300, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 239, 2301, 241, 2302–2304, 242, 2305–2308, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 239, 2296, 241, 2302–2304, 242, 2305–2307, 2309, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 399, 385, 2310–2311, 1900–1902, 2312, 1904, 2313–2326, 102, 206, 273–274, 1995, 276, 1996–2005, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1874–1878, 2327, 1880–1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878, 2327, 1880–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 206, 273–274, 1995, 276, 1996–2005, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1995, 276, 1996–2005, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1896, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 273–274, 1995, 276, 1996–2005, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1995, 276, 1996–2005, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 1898–1904, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 206, 273–274, 1995, 276, 1996–2005, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 96, 72–77, 1917, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1995, 276, 1996–2005, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1896, 96, 72–77, 1917, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 273–274, 1995, 276, 1996–2005, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 96, 72–77, 1917, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1995, 276, 1996–2005, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 1898–1904, 96, 72–77, 1917, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 399, 385, 101–102, 206, 273–274, 1995, 276, 1996–2005, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873–1885, 74–77, 1886–1887, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273–274, 1995, 276, 1996–2005, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873–1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1874–1885, 74–77, 1886, 1893, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 71–77, 1912, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 71–77, 1912, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 96, 72–77, 1917, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 96, 72–77, 1917, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1912, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1896, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1912, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 1891–1892, 6, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1912, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 1898–1904, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1912, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1917, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 101–102, 1896, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1917, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1917, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 1898–1904, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1917, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 399, 385, 101–102, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1872, 6, 67–70, 67–69, 1873–1885, 74–77, 1886–1887, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 67–70, 67–69, 1873–1885, 74–77, 1886, 1893, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273–276, 2020, 1996–1998, 2022–2029, 2328, 2001, 2329–2331, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273–276, 2020, 1996–1998, 2022, 2332, 2328, 2001, 2329–2331, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1733, 2333, 206, 273–274, 2334, 276, 2020, 1996–1998, 2143, 2023–2029, 2328, 2001, 2335, 2330–2331, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2020, 208–210, 1996–1998, 2143, 2336–2338, 2328, 2001, 2339, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2020, 208–209, 2021, 1997–1998, 2022, 2332, 2030–2032, 2001, 2033–2034, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2020, 208–209, 2021, 1997–1998, 2143, 2023–2029, 2036, 2031–2032, 2001, 2033–2034, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2020, 208–209, 2021, 1997–1998, 2143, 2336, 2036, 2031–2032, 2001, 2033–2034, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1885, 74–77, 1886, 1893, 79, 2038, 81, 2039, 2014, 2040–2041, 2017, 2042, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 273–274, 1995, 276, 1996–2005, 101–102, 1896, 104, 1897, 49, 57, 2340, 71–73, 2279–2281, 77, 2341, 79, 216, 81, 2009, 224, 2283, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 273–274, 1995, 276, 1996–2005, 2342–2348, 49, 57, 2340, 71–73, 2279–2281, 77, 2341, 79, 216, 81, 2009, 224, 2283, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 399, 385, 206, 273–274, 1995, 276, 1996–2005, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 48, 53, 1865–1867, 66, 1869, 1891–1892, 49, 2349, 2340, 71–73, 2279–2281, 77, 2341, 79, 216, 81, 2009, 224, 2283, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 273–274, 1995, 276, 1996–2005, 101–102, 1896, 104, 1897, 2350, 96, 72–73, 2279–2281, 77, 2341, 79, 216, 81, 2009, 224, 2283, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 273–274, 1995, 276, 1996–2005, 2342–2348, 2350, 96, 72–73, 2279–2281, 77, 2341, 79, 216, 81, 2009, 224, 2283, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 399, 385, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 48, 53, 1865–1867, 66, 1869, 1891–1892, 49, 2349, 2340, 71–73, 2279–2281, 77, 2351, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 399, 385, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 47, 2350, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 48, 53, 1865–1867, 66, 1869, 1891–1892, 96, 72–73, 2279–2281, 77, 2351, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 101–102, 1896, 104, 1897, 49, 57, 2340, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2279–2281, 77, 2351, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 2342–2348, 49, 57, 2340, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2279–2281, 77, 2351, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 101–102, 1896, 104, 1897, 2350, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2279–2281, 77, 2351, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 206, 2020, 208–209, 2021, 1997–1998, 2035, 2000, 2036, 2031–2032, 2001, 2033–2034, 2342–2348, 2350, 213–218, 88, 2037, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2279–2281, 77, 2351, 79, 216, 81, 224, 226, 2284, 87–88, 2285, 90, 2286, 88, 2285, 92–93, 2286, 88, 2285, 2287
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 101–102, 1896, 104, 1897, 49, 57, 2340, 2352–2355, 2355–2358, 2355–2357, 2359, 71–73, 2360–2362, 77, 2363, 79, 216, 81, 2009, 224, 2283, 226, 2364–2367, 87–88, 2368, 90, 2369, 88, 2368, 92–93, 2369, 88, 2368, 2370–2371
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 101–102, 1914, 104, 1915, 49, 57, 2340, 2352–2355, 2355–2358, 2355–2357, 2359, 71–73, 2360–2362, 77, 2363, 79, 216, 81, 2009, 224, 2283, 226, 2364–2367, 87–88, 2368, 90, 2369, 88, 2368, 92–93, 2369, 88, 2368, 2370–2371
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 2342–2348, 49, 57, 2340, 2352–2355, 2355–2358, 2355–2357, 2359, 71–73, 2360–2362, 77, 2363, 79, 216, 81, 2009, 224, 2283, 226, 2364–2367, 87–88, 2368, 90, 2369, 88, 2368, 92–93, 2369, 88, 2368, 2370–2371
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 101–102, 1896, 104, 1897, 2350, 2352–2355, 2355–2358, 2355–2357, 2359, 96, 72–73, 2360–2362, 77, 2363, 79, 216, 81, 2009, 224, 2283, 226, 2364–2367, 87–88, 2368, 90, 2369, 88, 2368, 92–93, 2369, 88, 2368, 2370–2371
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 2342–2348, 2350, 2352–2355, 2355–2358, 2355–2357, 2359, 96, 72–73, 2360–2362, 77, 2363, 79, 216, 81, 2009, 224, 2283, 226, 2364–2367, 87–88, 2368, 90, 2369, 88, 2368, 92–93, 2369, 88, 2368, 2370–2371
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 48, 53, 1865–1867, 66, 1869, 1891–1892, 49, 2349, 2340, 2372–2373, 2354, 2055, 2055, 2356–2358, 2055, 2356–2357, 2359, 71–73, 2374–2376, 77, 2377, 79, 216, 81, 2009, 224, 2283, 226, 2364, 2378–2380, 87–88, 2381, 90, 2382, 88, 2381, 92–93, 2382, 88, 2381, 2383–2384
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 48, 53, 1865–1867, 66, 1869, 1891–1892, 101–102, 1914, 104, 1915, 49, 2349, 2340, 2385–2387, 2354, 2388, 2388, 2356–2358, 2388, 2356–2357, 2359, 71–73, 2389–2391, 77, 2392, 79, 216, 81, 2009, 224, 2283, 226, 2364, 2393–2395, 87–88, 2396, 90, 2397, 88, 2396, 92–93, 2397, 88, 2396, 2398–2399
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 48, 53, 1865–1867, 66, 1869, 1891–1892, 2342–2348, 49, 2349, 2340, 2385–2387, 2354, 2388, 2388, 2356–2358, 2388, 2356–2357, 2359, 71–73, 2389–2391, 77, 2392, 79, 216, 81, 2009, 224, 2283, 226, 2364, 2393–2395, 87–88, 2396, 90, 2397, 88, 2396, 92–93, 2397, 88, 2396, 2398–2399
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 881, 805–828, 830–833, 883–884, 834, 101–102, 1896, 104, 2147–2152, 2400, 2154–2156, 2401, 2222, 2402, 2160–2164, 2403–2405, 2170–2172, 2406–2409
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 881, 805–828, 830–833, 883–884, 834, 123, 101–102, 1913, 2148–2152, 2400, 2154–2156, 2401, 2222, 2402, 2160–2164, 2403–2405, 2170–2172, 2406–2408, 2410
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 881, 805–828, 830–833, 883–884, 834, 101–102, 1914, 104, 2411, 2148–2152, 2400, 2154–2156, 2401, 2222, 2402, 2160–2164, 2403–2405, 2170–2172, 2406–2408, 2412
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 2136–2137, 2142, 2139–2140, 1996–1999, 2413–2414, 2145–2146, 2148–2152, 2415, 2154–2156, 2416, 2222, 2417, 2160–2163, 2165, 2418–2420, 2170–2171, 2173, 2421–2424
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 2136–2137, 2142, 2139–2140, 1997–1998, 2143, 2023–2029, 2144–2146, 2148–2152, 2415, 2154–2156, 2416, 2222, 2417, 2160–2163, 2165, 2418–2420, 2170–2171, 2173, 2421–2423, 2425
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2138, 2137, 2141, 2140, 2144, 101–102, 1896, 104, 2147–2152, 2208, 2154–2156, 2221–2223, 2160–2161, 2164, 2163, 2165, 2224, 2426, 2226, 2172, 2171, 2173, 2227, 2427, 2229, 2428
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 399, 385, 882, 2098–2115, 2232–2233, 2118–2124, 2234–2235, 846, 849, 2236, 847, 2237, 850–851, 53, 852–856, 2238–2239, 860–862, 864–865, 2240–2244, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2138, 2137, 2141, 2140, 2144, 101–102, 1896, 104, 2147–2152, 2208, 2154–2156, 2221–2223, 2160–2161, 2164, 2163, 2165, 2224, 2426, 2226, 2172, 2171, 2173, 2227, 2427, 2229, 2428
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2138, 2137, 2141, 2140, 2144, 123, 101–102, 1913, 2148–2152, 2208, 2154–2156, 2221–2223, 2160–2161, 2164, 2163, 2165, 2224, 2426, 2226, 2172, 2171, 2173, 2227, 2427, 2229, 2429
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1855–1856, 47, 52, 50, 1184, 1857–1859, 2132–2135, 1997–1998, 2142–2143, 2023–2029, 2145–2146, 2138, 2137, 2141, 2140, 2144, 101–102, 1914, 104, 2411, 2148–2152, 2208, 2154–2156, 2221–2223, 2160–2161, 2164, 2163, 2165, 2224, 2426, 2226, 2172, 2171, 2173, 2227, 2427, 2229, 2430
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1997–1998, 2142, 2022–2029, 2431, 2145–2146, 2137, 2140, 2148–2152, 2253, 2154–2156, 2254–2256, 2160–2161, 2165, 2163, 2257, 2432, 2173, 2171, 2259, 2433–2434
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1997–1998, 2142–2143, 2023–2029, 2144–2146, 2137, 2140, 2148–2152, 2253, 2154–2156, 2254–2256, 2160–2161, 2165, 2163, 2257, 2432, 2173, 2171, 2259, 2433, 2435
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 1997–1998, 2142–2143, 2023–2029, 2144–2146, 2137, 2140, 2148–2152, 2253, 2154–2156, 2254–2256, 2160–2161, 2165, 2163, 2257–2258, 2173, 2171, 2259–2261, 2436
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 399, 385, 805–828, 830–836, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–868, 2437–2438, 2148–2152, 2439, 2154–2156, 2440, 2255, 2441, 2160–2163, 2442–2443, 2170–2171, 2444–2447
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 399, 385, 805–817, 2136, 818–828, 830–834, 2139, 835–836, 2098–2126, 846–847, 2127, 849–851, 53, 2137, 852–856, 2128–2129, 859–862, 864–868, 2140, 2437–2438, 2148–2152, 2439, 2154–2156, 2440, 2255, 2441, 2160–2163, 2448–2449, 2170–2171, 2444–2446, 2450
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 399, 385, 805–828, 830–836, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–868, 2437–2438, 2148–2152, 2439, 2154–2156, 2440, 2255, 2441, 2160–2163, 2442–2443, 2170–2171, 2444–2446, 2451
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 399, 385, 805–817, 2136, 818–828, 830–834, 2139, 835–836, 2098–2126, 846–847, 2127, 849–851, 53, 2137, 852–856, 2128–2129, 859–862, 864–868, 2140, 2437–2438, 2148–2152, 2439, 2154–2156, 2440, 2255, 2441, 2160–2163, 2448–2449, 2170–2171, 2444–2446, 2452
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 399, 385, 805–828, 830–836, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–868, 2437–2438, 2148–2152, 2439, 2154–2156, 2440, 2255, 2441, 2160–2163, 2442, 2453, 2170–2171, 2444, 2454–2455
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 399, 385, 805–817, 2136, 818–828, 830–834, 2139, 835–836, 2098–2126, 846–847, 2127, 849–851, 53, 2137, 852–856, 2128–2129, 859–862, 864–868, 2140, 2437–2438, 2148–2152, 2439, 2154–2156, 2440, 2255, 2441, 2160–2163, 2448, 2456, 2170–2171, 2444, 2454, 2457
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 263, 793–796, 1770–1771, 2148–2152, 2458, 2154–2156, 2459, 2247, 2460, 2160–2161, 2461–2465
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 2466, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 263, 793–796, 180, 1770–1771, 2148–2152, 2458, 2154–2156, 2459, 2247, 2460, 2160–2161, 2461, 2467, 2463–2464, 2468
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 2466, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 263, 793–796, 180, 1770–1771, 2148–2152, 2458, 2154–2156, 2459, 2247, 2460, 2160–2161, 2461, 2467, 2463, 2469–2471
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 782, 784, 892, 144, 893, 785, 261, 232, 2466, 786, 193, 787–789, 2263, 896, 190, 278, 189, 263, 793, 897–899, 180, 2265–2266, 2148–2152, 2458, 2154–2156, 2459, 2247, 2460, 2160–2161, 2461, 2467, 2463, 2469–2470, 2472
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 782, 144, 1768, 784–785, 261, 232, 786, 193, 787–789, 1769, 895, 792, 190, 278, 189, 263, 793–796, 1770–1771, 2148–2152, 2458, 2154–2156, 2459, 2247, 2460, 2160–2161, 2461–2463, 2469–2470, 2473
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2474–2479
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2474–2475, 2478, 2476–2477, 2480
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2474–2475, 2481, 2478, 2476–2477, 2482–2483
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2474–2478, 2484, 2483, 2485
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2474–2475, 2483, 2486–2488
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2474–2475, 2483, 2486–2487
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2474–2475, 2477, 384, 2489, 1352, 2490, 2478, 2491–2501
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2474–2475, 2478, 2477, 384, 2489, 1352, 2490–2500, 2502
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2474, 2486–2487
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2503–2508
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2509–2511, 2503–2505, 2512–2514
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2503–2505, 2512–2514
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2474–2477, 2483, 2515
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2474–2475, 2385, 2483, 2486–2487, 2516–2517
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 384, 2478, 2518–2519
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2474, 2486–2487
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2474, 2486–2487, 2520–2521
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2474, 26, 384, 2478, 2491, 2522, 339, 43–44, 2523, 54–55, 2524–2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2474, 26, 384, 2478, 2491, 2522, 339, 43–44, 2523, 54–55, 2524–2535, 2543, 2537–2541, 2544, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2474, 26, 384, 2478, 2491, 2522, 339, 43–44, 2523, 54–55, 2524–2530, 2545–2548, 2532, 2534, 2549–2550, 2537–2539, 2551–2552, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2474, 26, 384, 2478, 2491, 2522, 339, 43–44, 2523, 54–55, 2524–2530, 2545–2548, 2532, 2534, 2549, 2553, 2537–2539, 2551–2552, 2554, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2474, 26, 2522, 339, 43–44, 261, 54–55, 2489, 1352, 2491, 2524, 2555–2556, 2527–2528, 2557–2562, 2539, 2563–2564, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2474, 26, 384, 2478, 2522, 339, 43–44, 261, 54–55, 2489, 2524, 2555–2556, 2527–2528, 2557–2561, 2536, 2565, 2539, 2563, 2566, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2474, 26, 384, 2490, 2522, 339, 43–44, 261, 54–55, 2489, 2524, 2555–2556, 2527–2528, 2557–2561, 2518, 2565, 2567, 2539, 2563, 2568, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2474, 26, 384, 2522, 339, 43–44, 261, 54–55, 2524, 2555–2556, 2527–2528, 2557–2561, 2536, 2569, 2539, 2563, 2570–2571, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2474, 26, 384, 2490, 2522, 339, 43–44, 261, 54–55, 2489, 2524, 2555–2556, 2527–2528, 2557–2558, 189, 2572–2574, 2560, 2550, 2565, 2539, 2563, 2575, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2474, 26, 384, 2490, 2522, 339, 43–44, 261, 54–55, 2489, 2524, 2555–2556, 2527–2528, 2557–2558, 189, 2572–2574, 2560, 2576, 2565, 2567, 2539, 2563, 2575, 2542
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2474, 26, 384, 2478, 2491, 2522, 339, 43–44, 2523, 54–55, 2524–2534, 2577, 2496, 2539, 2578, 2536–2538, 2579–2580, 2542
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 2136, 2139, 2137, 2140, 2581–2582, 1997–1998, 2583–2587, 2146, 2588–2591, 2143, 2025, 2592–2595, 2148–2151, 2596–2597, 2154–2156, 2598–2600, 2160–2163, 2165, 2418, 2601, 2420, 2170–2171, 2602–2607
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 881, 805–828, 830–833, 883–884, 834, 2136, 2139, 2137, 2140, 2581, 2608, 1997–1998, 2583, 2609–2611, 2585–2586, 2612, 2033, 2613, 2589–2591, 2143, 2025, 2592–2595, 2148–2151, 2614, 2597, 2154–2156, 2615, 2599, 2616, 2160–2163, 2165, 2617–2619, 2170–2171, 2602, 2620–2624
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2625, 2148–2151, 2626–2627, 2154–2156, 2628–2630, 2160–2161, 2163, 2631–2633, 2171, 2634–2637
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2137, 2140, 2638, 2148–2151, 2639–2640, 2154–2156, 2641, 2629, 2642, 2160–2161, 2163, 2631, 2643–2644, 2171, 2634, 2645–2647
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 399, 385, 882, 2098–2115, 2232–2233, 2118–2124, 2234–2235, 846, 849, 2236, 847, 2237, 850–851, 53, 852–856, 2238–2239, 860–862, 864–865, 2240–2244, 2137, 2140, 2638, 2148–2151, 2639–2640, 2154–2156, 2641, 2629, 2642, 2160–2161, 2163, 2631, 2643–2644, 2171, 2634, 2645–2647
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2648–2650, 2020, 2582, 1997–1998, 2651, 2586, 2652, 2589–2591, 2143, 2025, 2592–2595, 2148–2151, 2596, 2653, 2154–2156, 2654–2656, 2160–2161, 2163, 2165, 2657–2658, 2171, 2602, 2659–2661
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2648, 2662, 2020, 2608, 1997–1998, 2663, 2586, 2664, 2589–2591, 2143, 2025, 2592–2595, 2148–2151, 2614, 2653, 2154–2156, 2665, 2655, 2666, 2160–2161, 2163, 2165, 2667–2668, 2171, 2602, 2669–2671
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2137, 2140, 2581–2582, 1997–1998, 2583–2587, 2146, 2588–2591, 2143, 2025, 2592–2595, 2148–2151, 2596, 2653, 2154–2156, 2654–2656, 2160–2161, 2163, 2165, 2258, 2257, 2171, 2602, 2672–2673, 2660, 2674
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 399, 385, 882, 2098–2126, 846–847, 2127, 849–851, 53, 852–856, 2128–2129, 859–862, 864–867, 2130–2131, 868, 2137, 2140, 2581, 2608, 1997–1998, 2583, 2609–2611, 2585–2586, 2612, 2033, 2613, 2589–2591, 2143, 2025, 2592–2595, 2148–2151, 2614, 2653, 2154–2156, 2665, 2655, 2666, 2160–2161, 2163, 2165, 2675–2676, 2171, 2602, 2677–2678, 2670, 2679
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 101–102, 1914, 104, 1915, 49, 57, 2681, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 1898–1904, 49, 57, 2681, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 101–102, 1914, 104, 1915, 2681, 2056, 96, 72–77, 2019, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 1898–1904, 2681, 2056, 96, 72–77, 2019, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 1898–1904, 49, 57, 2681, 2689, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 101–102, 1914, 104, 1915, 49, 57, 2690, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 1898–1904, 49, 57, 2690, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 101–102, 1914, 104, 1915, 2690, 2056, 96, 72–77, 2019, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 1898–1904, 2690, 2056, 96, 72–77, 2019, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 1898–1904, 49, 57, 2690, 2689, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1898–1904, 49, 57, 2690, 2056, 71–77, 2006, 79, 2057, 81, 2009, 2058, 2691, 2060–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2385, 2692–2695, 2387, 2696–2709
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1352, 2710–2725, 2708–2709
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 101–102, 1896, 104, 1897, 49, 57, 2053–2056, 71–77, 2006, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 101–102, 1914, 104, 1915, 49, 57, 2053–2056, 71–77, 2006, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 123, 101–102, 1913, 2053–2056, 96, 72–77, 2019, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 1898–1904, 2053–2056, 96, 72–77, 2019, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2726, 2054, 2727–2728, 1885, 74–77, 1886, 1893, 79, 2729, 81, 2009, 2730–2734, 2017, 2735, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2053–2056, 1885, 74–77, 1886, 1893, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2736–2737, 2055–2056, 1885, 74–77, 1886, 1893, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2738–2739, 2055–2056, 1885, 74–77, 1886, 1893, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2736, 2740, 2055–2056, 1885, 74–77, 1886, 1893, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2738, 2741, 2055–2056, 1885, 74–77, 1886, 1893, 79, 2057, 81, 2009, 2058–2062, 2017, 2063, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 2385, 2742, 2054, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 2388, 2707, 1885, 74–77, 1886, 1893, 79, 2743, 81, 2009, 2744–2748, 2017, 2749, 87–91, 88–90, 1888, 1878–1884, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 49, 57, 101–102, 1896, 104, 1897, 2053–2054, 6, 2055–2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683, 2750–2751, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 49, 57, 101–102, 1914, 104, 1915, 2053–2054, 6, 2055–2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683, 2750–2751, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 123, 101–102, 1913, 2053–2054, 6, 2055–2056, 96, 72–77, 2019, 79, 2682, 81, 2008–2009, 2683, 2750–2751, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 1898–1904, 2053–2054, 6, 2055–2056, 96, 72–77, 2019, 79, 2682, 81, 2008–2009, 2683, 2750–2751, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 49, 57, 1898–1904, 2053–2054, 2689, 6, 2055–2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683, 2750–2751, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 1885, 74–77, 1886, 2754, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–274, 1995, 276, 1996–2005, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 1855–1856, 1184, 45, 47, 50, 52, 61–63, 1857–1859, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 1885, 74–77, 1886, 2754, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–90, 94, 94, 1889–1890, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273, 2288–2290, 2021, 1997–1998, 2035, 2000–2002, 2291–2295, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–276, 2020, 1996–1998, 2022–2029, 2328, 2001, 2329–2331, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 273–276, 2020, 1996–1998, 2022–2029, 2328, 2001, 2329–2331, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 1733, 2333, 206, 273–274, 2334, 276, 2020, 1996–1998, 2143, 2023–2029, 2328, 2001, 2335, 2330–2331, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008–2010, 2755, 2012–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1896, 104, 1897, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2022–2032, 2001, 2033–2034, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1864, 57, 1865–1867, 66, 64, 1868–1870, 2752–2753, 6, 71–77, 2756, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1898–1904, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 834, 883–884, 837–839, 206, 2020, 208–209, 2021, 1997–1998, 2143, 2023–2029, 2036, 2031–2032, 2001, 2033–2034, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 2752–2753, 6, 96, 72–77, 2757, 79, 2007, 81, 2008, 2010, 2755, 2013–2018, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2758
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_certifiedBindings22_subset_and_compiledIxVM128` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_compiledIxVMAggrE2E_rootLinked_and_handwrittenAggrPcd` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_compiledIxVMOuterE2E_and_outerRefinements` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_compressWrap_and_shippedMultiHop_with_keyRowWeightsMirrorOk` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_constructiveMultiHop_and_allShapes` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_dlcOuterE2E_and_fibDlcWitness` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_child_controls` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_parent_controls` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_range_controls` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_shard_controls` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_frontendEndToEnd_outer_tiling2_multiHop` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_livePinParity_and_sq8ConcreteArtifactWitness` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_outerExtract_finding49_keyAndPinBinding` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_qrom_stack_and_batchLogDeg23` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_sq8Coherence_bidirectionalClaim_and_row11` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_stream_and_extraction_controls` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_wave4_fixed_traversal_and_stream_controls` — none
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 49, 57, 101–102, 1896, 104, 1897, 2759, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 49, 57, 123, 101–102, 1913, 2759, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 49, 57, 101–102, 1914, 104, 1915, 2759, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 881, 805–817, 1990, 819, 1991–1993, 823–832, 1994, 2680, 883–884, 837–839, 6, 49, 57, 1898–1904, 2759, 2056, 71–77, 2006, 79, 2682, 81, 2008–2009, 2683–2685, 2013, 2060, 2686–2687, 2017, 2688, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 49, 57, 101–102, 1896, 104, 1897, 2759, 2056, 71–77, 2006, 79, 2057, 81, 2009, 2058, 2691, 2060–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 49, 57, 123, 101–102, 1913, 2759, 2056, 71–77, 2006, 79, 2057, 81, 2009, 2058, 2691, 2060–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 49, 57, 101–102, 1914, 104, 1915, 2759, 2056, 71–77, 2006, 79, 2057, 81, 2009, 2058, 2691, 2060–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1763–1764, 419–422, 588–589, 1765–1767, 846–847, 1860, 849, 841, 46, 48, 53, 1861–1867, 66, 64, 1868–1870, 1891–1892, 6, 49, 57, 1898–1904, 2759, 2056, 71–77, 2006, 79, 2057, 81, 2009, 2058, 2691, 2060–2062, 2017, 2063, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 881, 815–817, 2760, 2385, 2761, 49, 47, 50, 52, 48, 51, 53, 841, 55, 2762–2764, 2707, 71–77, 2765, 79, 2766, 81, 2008–2009, 2767–2769, 2013, 2746, 2770–2771, 2017, 2772–2776, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2385, 2761, 49, 47, 50, 52, 48, 51, 53, 841, 55, 2762, 2777–2778, 2707, 71–77, 2765, 79, 2743, 81, 2009, 2744, 2779, 2746–2748, 2017, 2749, 2773–2776, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2385, 2761, 2780–2781, 2387, 2696–2697, 2782–2783, 2388, 2388, 2707–2709
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 2264, 793, 897–906, 6, 79, 216, 81, 224, 800
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2263, 896, 190, 278, 189, 2264, 793, 897–899, 2265–2266, 6, 79, 216, 81, 224, 800
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2263, 896, 190, 278, 189, 262–263, 793, 897–899, 2265–2266, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2263, 896, 190, 278, 189, 262–263, 793, 897–899, 2265–2266, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 239, 2296, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2299–2300, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 399, 206, 273–276, 2020, 1996–1998, 2022–2029, 2328, 2001, 2329–2331, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 399, 1733, 2333, 206, 273–274, 2334, 276, 2020, 1996–1998, 2143, 2023–2029, 2328, 2001, 2335, 2330–2331, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 841, 46, 48, 53, 1861–1864, 57, 1908–1909, 66, 64, 1868, 1910–1911, 1776–1777, 6, 71–77, 1912, 79, 2038, 81, 2009, 2039, 2298, 2014, 2040–2041, 2017, 2042, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 52–53, 50–51, 1156–1159, 1939–1940, 1183, 1176, 1184, 841, 1285–1286, 62–63, 2090, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 1861–1864, 1908–1909, 66, 1868, 1910, 2072, 1776–1777, 1798, 1942, 2091, 1942, 2784, 2093–2096, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073–2074, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1183, 1176, 1184, 841, 1285–1286, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 1861–1864, 1908–1909, 66, 1868, 1910, 2072, 1776–1777, 1660–1662, 1175, 1672, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073–2074, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1183, 1176, 1184, 841, 1285–1286, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 846, 892, 847, 1907, 849, 1861–1864, 2785, 1866, 1909, 66, 1868, 1910, 2072, 2786–2787, 902–905, 2788, 1660–1662, 1175, 1672, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073, 2789, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 399, 385, 940, 47–48, 53, 841, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 1861–1864, 1908–1909, 66, 1178, 1868, 1910, 2072, 1776–1777, 2082–2086, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826, 2087, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1850, 2088, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 2089, 1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 2089, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1183, 1176, 1184, 841, 1285–1286, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1765, 891, 1774, 846, 849, 892, 847, 1907, 1861–1864, 1908–1909, 66, 1868, 1910, 2072, 1776–1777, 1813, 1817, 2075, 1072, 2076–2078, 1660–1661, 1175, 2079, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073–2074, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 2080–2081
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1183, 1176, 1184, 841, 1285–1286, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 846, 892, 847, 1907, 849, 1861–1864, 2785, 1866, 1909, 66, 1868, 1910, 2072, 2786–2787, 902–905, 2788, 1813, 1817, 2075, 1072, 2076–2078, 1660–1661, 1175, 2079, 1664, 1673, 1191, 1674–1675, 1105, 1676, 1668, 1677, 1670–1671, 1678–1679, 1674–1675, 2073, 2789, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1826–1827, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1828–1833, 1829, 1834, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1840, 344, 358, 1836–1837, 1841, 1831–1833, 1829, 1834, 1842, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1835–1837, 1843–1844, 1838–1840, 344, 358, 1836–1837, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1845, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1846–1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853–1854, 1852, 504–506, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1852, 504–506, 1846–1850, 1853, 1788–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793, 1854, 1852, 504–506, 2080–2081
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 399–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 847, 1775, 2786–2787, 902–905, 2788, 1778–1782, 2790–2791, 1785–1789, 1788, 1790, 1788, 1791, 1788, 1792, 1788, 1793
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 207, 2792–2794
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2795, 2792
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2796–2797, 232–233, 2798–2812, 1824
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2813–2816, 232, 2817, 277, 2818–2819, 2804, 2820–2829, 1824
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2830–2832, 2276–2277, 2833–2837, 1824
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2813–2814, 2838–2840, 2276–2277, 2833–2835, 2841–2842, 1824
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2813–2814, 2838–2840, 2276–2277, 2833–2835, 2841–2847
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2848–2850, 2826–2827, 2833–2835, 2851, 2837, 2812, 1824
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2848–2850, 2826–2827, 2833–2835, 2851, 2837, 2843, 2852–2853, 2844–2845, 2854, 2812, 2855, 2847
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2813–2814, 2838–2839, 2856, 2826–2827, 2833–2835, 2857, 2842, 1824
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2813–2814, 2838–2839, 2856, 2826–2827, 2833–2835, 2857, 2842–2845, 2858, 2847, 2859–2861
* `Refine.StarkVerifier.FixedSource.count` — 988, 941–942, 1053, 997, 2862–2865
* `Refine.StarkVerifier.FixedSource.pairs` — 988, 941–942, 1053, 997, 2866, 1144, 2863, 2867–2868
* `Refine.StarkVerifier.FixedSource.rows` — 988, 941–942, 1053, 997, 940, 989, 1198, 2869, 1485, 2870, 1131, 2804, 2863, 2871–2876
* `Refine.StarkVerifier.FixedSource.transfer` — 988, 941–942, 1053, 997, 2877–2878, 2863, 2879–2880
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 940, 1072, 1077, 1073, 2097
* `WireBridge.FixedChild.pinned_of_domain` — 940, 1072, 1077, 1198, 1073, 2097, 2881–2882
* `WireBridge.FixedChild.pinned_of_log23` — 940, 1072, 1077, 1073, 2097, 2883
* `WireBridge.FixedChild.reject_claim_change` — 989, 940, 1072, 1077, 2884–2888
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2889–2904, 940, 1072, 1077, 1198, 2905–2907, 2881, 2908–2913
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2914–2915, 940, 1072, 1077, 1198, 2916–2925, 2881, 2908, 2926–2927, 2909, 2928

## Binder key

```text
[1] open  {fslots} : ℕ
[2] open  {slots} : ℕ
[3] open  {width} : ℕ
[4] open  {W_aux} : Type
[5] open  [inst] : Fintype W_aux
[6] open  s₀ : CertiFri.P3.Digest
[7] open  sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[8] open  B : CertiFri.Stark.BatchBounds
[9] open  hfri : sys.fri = CertiFri.FriParams.compact400KBBalanced
[10] open  hadm : sys.admissible = true
[11] open  hmainOk : CertiFri.Stark.Admissible.mainWidthOk sys = true
[12] open  hpreH : ∀ (ci : ℕ), (sys.circuits.getD ci default).preprocessedHeight.log2 ≤ 23
[13] open  hC : 4 * 2 ^ 133 * (13 * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[14] open  hZ : 4 * 2 ^ 133 * (13 * CertiFri.Exec.Stark.zetaBound sys + CertiFri.Exec.Stark.cosetBound sys) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[15] open  hβ : 4 * 2 ^ 133 * (2 * CertiFri.Exec.Stark.rowItemBound B.toBounds) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[16] open  hγ : 4 * 2 ^ 133 * (2 * CertiFri.Exec.Stark.rowItemBound B.toBounds * CertiFri.Exec.Stark.lenBound sys B.toBounds) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[17] open  hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[18] open  hNp : CertiFri.Stark.Admissible.boundsMax sys B < CertiFri.P3.Goldilocks.order
[19] open  hfslots : 32 ≤ fslots
[20] open  hslots : 59 ≤ slots
[21] open  hwidth : 32 ≤ width
[22] open  {advU} : ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[23] open  hAdvU : ∀ (k : ℕ), CertiFri.Qrom.IsUnitary (advU k)
[24] open  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[25] open  hψ0 : CertiFri.Qrom.IsUnitState ψ0
[26] open  {Q} : ℕ
[27] open  {Nv} : ℕ
[28] open  hQ : Q + Nv ≤ 2 ^ 64
[29] open  hNv : B.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[30] open  attempt : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[31] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel sys true (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned sys B.toBounds (attempt a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt a) ∧ ¬CertiFri.Qrom.BatchHasWitness CertiFri.P3.GoldilocksExt3.starkModel sys (attempt a)
[32] open  hbl : sys.fri.logBlowup = 2
[33] open  hqn : 128 ≤ sys.fri.numQueries
[34] open  hqpow : sys.fri.queryPowBits = 20
[35] open  hk : CertiFri.Fri.tensorNumChallenges (CertiFri.Exec.Stark.maxWidthBound sys 3) + CertiFri.Fri.tensorNumChallenges (9 * sys.circuits.size) ≤ 26
[36] open  hC : 4 * 2 ^ 133 * (7 * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[37] open  hZ : 4 * 2 ^ 133 * (7 * CertiFri.Exec.Stark.zetaBound sys + CertiFri.Exec.Stark.cosetBound sys) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[38] open  hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * CertiFri.P3.Goldilocks.order ^ 3
[39] open  hslots : sys.fri.numQueries + 1 ≤ slots
[40] open  hcommit : sys.fri.commitPowBits ≤ width
[41] open  hquery : sys.fri.queryPowBits ≤ width
[42] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel sys false (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned sys B.toBounds (attempt a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt a) ∧ ¬CertiFri.Qrom.BatchHasWitness CertiFri.P3.GoldilocksExt3.starkModel sys (attempt a)
[43] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[44] open  {entry} : String
[45] open  {vkA} : ByteArray
[46] open  {vkV} : ByteArray
[47] open  {kA} : CertiFri.P3.Wire.Key
[48] open  {kV} : CertiFri.P3.Wire.Key
[49] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[50] open  {TA} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[51] open  {TV} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[52] open  {sysA} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[53] open  {sysV} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[54] open  {idx} : ℕ
[55] open  {rowCap} : ℕ
[56] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[57] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[58] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[59] open  {Qsem} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → Prop
[60] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest8), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[61] open  hdecA : CertiFri.P3.Wire.decodeKey vkA = some kA
[62] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true = true
[63] open  hsA : kA.toPinnedSystem = some sysA
[64] open  hdecV : CertiFri.P3.Wire.decodeKey vkV = some kV
[65] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false true = true
[66] open  hsV : kV.toPinnedSystem = some sysV
[67] open (local)  claimsBytes : ByteArray
[68] open (local)  proofBytes : ByteArray
[69] open (local)  maxLogDeg? : Option ℕ
[70] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[71] open (local)  preparedA : Aiur.Modules.Prepared progA
[72] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[73] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[74] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[75] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[76] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns (CertiFri.P3.Digest × CertiFri.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[77] open (local)  κ : ℕ → ℕ → ℝ
[78] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[79] open (local)  A : Type
[80] open (local)  adv : CertiFri.P3.Digest × CertiFri.P3.Digest → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[81] open (local)  Q : ℕ
[82] open (local)  a : ∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q
[83] open (local)  root : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[84] open (local)  a : Class A adv root
[85] open (local)  W : Bool → ℕ
[86] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[87] open (local)  d : ℕ
[88] open (local)  l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[89] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[90] open (local)  a : Valid l n
[91] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[92] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[93] open (local)  a : R.Good l n
[94] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[95] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[96] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[97] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[98] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[99] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[100] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[101] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[102] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[103] open  {Valid} : Address → (Address → Prop) → Address → Prop
[104] open  hWf : WellFounded fun y x => sem.Dep x y
[105] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[106] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[107] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[108] open  b : Address
[109] open  S : Address → Prop
[110] open  Ax : Address → Prop
[111] open  a : members (b, S, Ax)
[112] open  x : Address
[113] open  a : S x
[114] open  {mode} : Aggr.ValidatorMode Address
[115] open  {S} : Address → Prop
[116] open  {Ax} : Address → Prop
[117] open  hDis : mode.isBindingDischarged = true
[118] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[119] open (local)  x : Address
[120] open (local)  a : S x
[121] open  {α} : Type
[122] open  {β} : Type
[123] open  {accepts} : Ix.DynamicLink.TraceRelation
[124] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[125] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[126] open  {encode} : α → β → Array UInt64
[127] open  {R} : α → β → Prop
[128] open  {x} : α
[129] open  {y} : β
[130] open  hEnc : encode x y = s.expectedMultiStarkClaim
[131] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[132] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[133] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[134] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[135] open  {b} : Address
[136] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[137] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[138] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[139] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[140] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[141] open  {cfg} : Aiur.Optimized.Depth.Config
[142] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[143] open  bits : cfg.bits ≤ 24
[144] open  {id} : String → Except String ℕ
[145] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[146] open  activated : plan.WellFormedActivation
[147] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[148] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[149] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[150] open  ivlsOf : ℕ → List (ℕ × ℕ)
[151] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[152] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < CertiFri.P3.Goldilocks.order
[153] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[154] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[155] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[156] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[157] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[158] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[159] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[160] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[161] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[162] open  outside : root.channel ∉ cfg.names
[163] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[164] open  hrows_len : rows.length ≤ 2 ^ 39
[165] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[166] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[167] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[168] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < CertiFri.P3.Goldilocks.order
[169] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[170] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[171] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[172] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[173] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[174] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[175] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[176] open (local)  a : c ∈ calls
[177] open (local)  v : Aiur.SourceValue MultiStark.F
[178] open (local)  a : v ∈ c.args
[179] open  T : CertiFri.P3.FixedKeygen.FixedTrace CertiFri.P3.Goldilocks
[180] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[181] open  hbal : CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order B sys = true
[182] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys T = true
[183] open  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[184] open  hAdvU : ∀ (d : CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU d k)
[185] open  hQ : Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[186] open  attempt : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[187] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ CertiFri.Stark.Model.statementOk sys (CertiFri.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬CertiFri.Exec.Stark.BatchStatementHoldsBase CertiFri.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[188] open  key : CertiFri.P3.Wire.Key
[189] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[190] open  hsys : key.toPinnedSystem = some sys
[191] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[192] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬CertiFri.Exec.Stark.BatchStatementHoldsFieldPlainBase CertiFri.P3.GoldilocksExt3.starkModel sys T CertiFri.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[193] open  {vkBytes} : ByteArray
[194] open  {claimsBytes} : ByteArray
[195] open  {proofBytes} : ByteArray
[196] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[197] open (local)  hdr : CertiFri.Stark.ShardHeader CertiFri.P3.Goldilocks CertiFri.P3.Digest
[198] open (local)  a : hdr ∈ pb.batch.preamble.headers
[199] open (local)  pos : ℕ
[200] open (local)  a : pos < (CertiFri.Stark.activeIndices hdr.active).length
[201] open (local)  k : ℕ
[202] open (local)  a : k ∈ hdr.logDegrees
[203] open (local)  p : CertiFri.Stark.Proof CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest (CertiFri.P3.PrunedPaths CertiFri.P3.Digest) (CertiFri.P3.PrunedPaths CertiFri.P3.Digest)
[204] open (local)  a : p ∈ pb.batch.proofs
[205] open (local)  a : k ∈ p.logDegrees
[206] open  {profile} : String
[207] open  {key} : ByteArray
[208] open  {claims} : ByteArray
[209] open  {proof} : ByteArray
[210] open  {fixed} : ByteArray
[211] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[212] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[213] open (local)  {A} : Type
[214] open (local)  {Att} : Type
[215] open (local)  verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[216] open (local)  adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[217] open (local)  attempt : CertiFri.P3.Digest × A → Att
[218] open (local)  out : (CertiFri.P3.Digest × A) × Bool
[219] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[220] open (local)  a : ∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → CertiFri.P3.Encoding.keyedDigest x = y
[221] open (local)  G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest
[222] open (local)  compactBytes : ByteArray
[223] open (local)  W : ℕ
[224] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[225] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv vk) W
[226] open (local)  output : A → ByteArray × ByteArray
[227] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[228] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[229] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[230] open (local)  a : ∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → CertiFri.P3.keyedBlake3 x = y
[231] open  {k} : CertiFri.P3.Wire.ZkKey
[232] open  {sys} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[233] open  {T} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[234] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[235] open  hdec : CertiFri.P3.Wire.decodeZkKey key = some k
[236] open  hsys : k.toSystem = some sys
[237] open  hT : CertiFri.Exec.Stark.fixedTraceOkZk sys T = true
[238] open  hRoot : k.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sys T]
[239] open  bs : ByteArray
[240] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[241] open (local)  fixed : ByteArray
[242] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[243] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[244] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[245] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[246] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[247] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[248] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[249] open (local)  k : CertiFri.P3.Wire.Key
[250] open (local)  sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[251] open (local)  T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[252] open (local)  a : CertiFri.P3.Wire.decodeKey vkBytes = some k
[253] open (local)  a : k.toSystem = some sys
[254] open (local)  a : CertiFri.Stark.KeyChecks.fixedTraceOk sys T = true
[255] open (local)  a : k.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T]
[256] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[257] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[258] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[259] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[260] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[261] open  {key} : CertiFri.P3.Wire.Key
[262] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[263] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[264] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[265] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[266] open  hbl : key.params.logBlowup = 2
[267] open  hqn : 128 ≤ key.params.numQueries
[268] open  hqpow : key.params.queryPowBits = 20
[269] open (local)  d : CertiFri.P3.Digest
[270] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[271] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[272] open (local)  output : A → ByteArray × ByteArray × ByteArray
[273] open  {Pf} : CertiFri.Stark.Profile
[274] open  {pre} : CertiFri.Stark.Preset
[275] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[276] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[277] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[278] open  hdec : CertiFri.P3.Wire.decodeKey vkBytes = some key
[279] open  hsys : key.toSystem = some sys
[280] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[281] open  hT : CertiFri.Stark.KeyChecks.fixedTraceOk sys T = true
[282] open  hRoot : key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T]
[283] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[284] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[285] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[286] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[287] open  env : Ix.Environment
[288] open  roots : List Ix.Name
[289] open  sub : Ix.Environment
[290] open  ixe : Ixon.Env
[291] open  failures : Ix.Cert.Failures
[292] open  t : Ix.Kernel.RoleTable
[293] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[294] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[295] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[296] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[297] open  a : Ix.Cert.NoFailure failures sub
[298] open  a : Ix.Cert.PublishedRolesBound t ixe
[299] open  a : Ix.Cert.PublishedAgree ixe
[300] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[301] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[302] open (local)  n : Ix.Name
[303] open (local)  ci : Ix.ConstantInfo
[304] open (local)  a : sub.consts.get? n = some ci
[305] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[306] open (local)  a : c ∈ envQ.consts
[307] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[308] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[309] open (local)  V : Type w
[310] open (local)  [inst] : Ix.Kernel.SetTheory V
[311] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[312] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[313] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[314] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[315] open (local)  ρ : Ix.Kernel.BVarIdx → V
[316] open (local)  a : (n, ci) ∈ sub.consts.toList
[317] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[318] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[319] open  {vk} : ByteArray
[320] open  {k₀} : CertiFri.P3.Wire.Key
[321] open  hk₀ : CertiFri.P3.Wire.decodeKey vk = some k₀
[322] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[323] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[324] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[325] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[326] open  hw : CertiFri.Stark.Model.keyWeight sys ≤ 32768
[327] open  {Pub} : Type
[328] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[329] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[330] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[331] open  {advU} : ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[332] open  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[333] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[334] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[335] open  attempt : CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[336] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel sys false (CertiFri.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬CertiFri.Qrom.BatchHasWitness CertiFri.P3.GoldilocksExt3.starkModel sys (attempt a)
[337] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ CertiFri.Stark.Model.statementOk sys (CertiFri.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬CertiFri.Exec.Stark.BatchStatementHoldsBase CertiFri.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[338] open  V : Type u
[339] open  [inst] : Ix.Kernel.SetTheory V
[340] open  {statement} : Ix.HostAdmission.Statement
[341] open  {artifact} : Ixon.Env
[342] open  {limits} : Ix.Kernel.Admission.Limits
[343] open  checked : Ix.HostAdmission.Checked statement artifact limits
[344] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[345] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[346] open (local)  T : V
[347] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[348] open (local)  a : T = Ix.Kernel.SetTheory.empty
[349] open  V : Type v
[350] open  {hash} : ByteArray → Address
[351] open  {binding} : Ix.Kernel.Admission.Binding
[352] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[353] open  {records} : Ix.Kernel.Admission.Records
[354] open  {blobs} : Ix.Kernel.Ingress.Blobs
[355] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[356] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[357] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[358] open (local)  a : ci ∈ env.consts
[359] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[360] open  {md} : Ix.Kernel.Mode
[361] open  V : Type w
[362] open  ev : Ix.Kernel.Evidences md
[363] open  ds : Array (Ix.Kernel.Declaration md)
[364] open  env : Ix.Kernel.Env md
[365] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[366] open  cfg : Ix.Kernel.Cached.FoldConfig
[367] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[368] open  {cfg} : IxCC.Recheck.Config
[369] open  {c} : IxCC.Recheck.Cert
[370] open  {f} : IxCC.Recheck.FrontFir
[371] open  {g} : IxCC.Fir.FunId
[372] open  {view} : IxCC.Correct.View
[373] open  {target} : IxCC.Ixon.Address
[374] open  {rootC} : IxCC.Src.CId
[375] open  {abi} : IxCC.Correct.Abi
[376] open  {shapes} : IxCC.SrcShape.Cert
[377] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[378] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[379] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[380] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[381] open  {prepared} : Aiur.Modules.Prepared modProg
[382] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[383] open  {ns} : List ℕ
[384] open  {n} : ℕ
[385] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[386] open  {env} : IxCC.Ixon.V3.Env
[387] open  {inp} : IxCC.Recheck.Input
[388] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[389] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[390] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[391] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[392] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[393] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[394] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[395] open  hlen : ns.length = abi.arity
[396] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[397] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[398] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[399] open  {profileRows} : Std.HashMap String ℕ
[400] open  {bytes} : ByteArray
[401] open  {equations} : Json
[402] open  {roots} : List String
[403] open  {noInlineAddrs} : List IxCC.Ixon.Address
[404] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[405] open  {fr} : IxCC.AiurBackend.Driver.Front
[406] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[407] open  {env?} : Option IxCC.Ixon.V3.Env
[408] open  {rootIdx} : ℕ
[409] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[410] open  {fuelErase} : Bool
[411] open  {deadFieldErase} : Bool
[412] open  {partialEvalTargeted} : Bool
[413] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[414] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[415] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[416] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[417] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[418] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[419] open  {manifestRoot} : IxCC.Src.CId
[420] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[421] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[422] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[423] open  {compCfg} : Aiur.Optimized.Config
[424] open  {perChipDegreeBudget} : Bool
[425] open  {logBlowup} : ℕ
[426] open  {extDegree} : ℕ
[427] open  {isZk} : Bool
[428] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[429] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2391
[430] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[431] open  {finalGroups} : List (String × List String)
[432] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[433] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[434] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[435] open  {trace} : ByteArray
[436] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[437] open  {bindings} : List (IxCC.Fir.FunId × String)
[438] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[439] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[440] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[441] open  valid : rom.Valid
[442] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 36791858088640512
[443] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[444] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[445] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[446] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[447] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[448] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[449] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[450] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[451] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[452] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[453] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[454] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[455] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[456] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[457] open  {refClaim} : ByteArray
[458] open  {refRoleBytes} : ByteArray
[459] open  {refConstBytes} : ByteArray
[460] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[461] open  {falseAddr} : IxCCAiur.IxVM.Wire.DigestWords
[462] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[463] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[464] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[465] open  hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[466] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[467] open  hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[468] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[469] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × List UInt8
[470] open (local)  a : x ∈ p.consts
[471] open (local)  a : x ∈ p.blobs
[472] open (local)  a : x ∈ p.roles
[473] open (local)  a : x ∈ p.trees
[474] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × ℕ
[475] open (local)  a : x ∈ p.hints
[476] open (local)  a : x ∈ p.advice
[477] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[478] open (local)  a : IxCCAiur.IxVM.claimStoreFrontier (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).index (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w0 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w1 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w2 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w3 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w4 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w5 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w6 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w7 = none
[479] open (local)  a : env.consts = []
[480] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[481] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[482] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[483] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[484] open (local)  a : caps.eta = true
[485] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[486] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[487] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[488] open (local)  hint : Ix.Kernel.ReducibilityHint
[489] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[490] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[491] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[492] open (local)  a : env.find? n = some ci
[493] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[494] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[495] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[496] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[497] open (local)  a : c ∈ env.consts
[498] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[499] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[500] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[501] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[502] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim
[503] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim = refClaim
[504] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw = refRoleBytes
[505] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw' = refConstBytes
[506] open (local)  a : image = refConstBytes
[507] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[508] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[509] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[510] open  {K} : Type
[511] open  [inst] : Field K
[512] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[513] open  β : K
[514] open  γ : K
[515] open  {P0} : IxCC.Fir.Program
[516] open  {P1} : IxCC.Fir.Program
[517] open  {P2} : IxCC.Fir.Program
[518] open  {P3} : IxCC.Fir.Program
[519] open  {P4} : IxCC.Fir.Program
[520] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[521] open  {minFuel} : ℕ
[522] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[523] open  {origOf} : Array IxCC.Fir.FunId
[524] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[525] open  {cert} : IxCC.Fir.Shape.ShapeCert
[526] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[527] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[528] open  prepared : Aiur.Modules.Prepared moduleProg
[529] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[530] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[531] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[532] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[533] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[534] open  {external} : String
[535] open  {entryNm} : String
[536] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[537] open  selected : prepared.find? external = some entry
[538] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[539] open  {root} : IxCC.Fir.FunId
[540] open  {fd} : IxCC.Fir.Fun
[541] open  hfun : P4.fun? root = some fd
[542] open  hsz : root < P4.size
[543] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[544] open  hexp0 : root ∈ P0.exports
[545] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[546] open  hdesc : desc.matches P4 cert root = true
[547] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[548] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[549] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[550] open  {recheckCfg} : IxCC.Recheck.Config
[551] open  {Psrc} : IxCC.Src.Program
[552] open  {recheckCert} : IxCC.Recheck.Cert
[553] open  {front} : IxCC.Recheck.FrontFir
[554] open  {rootAddr} : IxCC.Ixon.Address
[555] open  {srcRoot} : IxCC.Src.CId
[556] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[557] open  hP0 : front.fir = P0
[558] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[559] open  hexpFront : front.fir.exports[rootIdx]? = some root
[560] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[561] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[562] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[563] open  outside : rootMsg.channel ∉ cfg.names
[564] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[565] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[566] open  callableId : String → ℕ
[567] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[568] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[569] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[570] open  romWidths : List ℕ
[571] open  hndRom : romWidths.Nodup
[572] open  logBlowup : ℕ
[573] open  extDegree : ℕ
[574] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[575] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[576] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[577] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[578] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[579] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[580] open  acc : ℕ → ℕ → ℕ → K
[581] open  accInitial : ℕ → K
[582] open  accFinal : ℕ → K
[583] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[584] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[585] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[586] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[587] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[588] open  {bindSlope} : ℕ
[589] open  {bindSlack} : ℕ
[590] open  {ptrSlope} : ℕ
[591] open  {ptrSlack} : ℕ
[592] open  {romDepth} : ℕ
[593] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[594] open  hRowCap : rowCap ≤ 2 ^ 39
[595] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[596] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[597] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[598] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[599] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[600] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[601] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[602] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[603] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[604] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[605] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[606] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[607] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[608] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[609] open (local)  a : a ∈ rom.entries
[610] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[611] open (local)  a : b ∈ rom.entries
[612] open (local)  a : a.1 = b.1
[613] open (local)  a : a.2.length = b.2.length
[614] open  {pB} : IxCCAiur.IxVM.VerifyParams
[615] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[616] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[617] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[618] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[619] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[620] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[621] open  preB : Bool
[622] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[623] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.DigestWords × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[624] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[625] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[626] open  {F} : Type
[627] open  [inst] : Field F
[628] open  [inst] : DecidableEq F
[629] open  {encoder} : IxCC.Fir.FunId
[630] open  {P} : IxCC.Fir.Program
[631] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[632] open  {s} : Aiur.Generic.Source F
[633] open  {skip} : List String
[634] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[635] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[636] open  {ids} : List IxCC.Fir.FunId
[637] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[638] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[639] open  {closed} : List String
[640] open  {extSet} : List String
[641] open  {sub} : List String
[642] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[643] open  {slope} : ℕ
[644] open  {slack} : ℕ
[645] open  {cap} : ℕ
[646] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[647] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[648] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[649] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[650] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[651] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[652] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[653] open  hs : 63 ≤ slope
[654] open  ht : 139 ≤ slack
[655] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[656] open  g : IxCC.Fir.FunId
[657] open  a : g ∈ ids
[658] open  fd : IxCC.Fir.Fun
[659] open  a : P.fun? g = some fd
[660] open  a : g < P.size
[661] open  n : ℕ
[662] open  a : n < cap
[663] open  vs : List IxCC.Fir.Val
[664] open  ws : List (Aiur.SourceValue F)
[665] open  h : Aiur.Heap F
[666] open  r : Aiur.SourceValue F
[667] open  h' : Aiur.Heap F
[668] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[669] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[670] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[671] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[672] open  {fuel} : ℕ
[673] open  {front} : Option IxCC.AiurBackend.Driver.Front
[674] open  {fold} : Bool
[675] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[676] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[677] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[678] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[679] open  a : l.loweredRaw? = some lp
[680] open  a : l.loweredPreFuse? = some run
[681] open  a : l.paramsDesc? = some desc
[682] open  a : l.bigNatPlan.isEmpty = false
[683] open (local)  f : IxCC.Fir.FunId
[684] open (local)  a : f ∉ l.boundFunIds
[685] open (local)  vs : List IxCC.Fir.Val
[686] open (local)  a : f ∈ l.boundFunIds
[687] open (local)  fd : IxCC.Fir.Fun
[688] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[689] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[690] open (local)  d' : ℕ
[691] open (local)  a : d' < cap
[692] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[693] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[694] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[695] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[696] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[697] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[698] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[699] open (local)  a : guard.allowed f vs
[700] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[701] open  f : IxCC.Fir.FunId
[702] open  a : f ∈ ids
[703] open  a : P.fun? f = some fd
[704] open  a : f < P.size
[705] open  d' : ℕ
[706] open  a : d' < cap
[707] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[708] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[709] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[710] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[711] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[712] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[713] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[714] open (local)  a : l.loweredRaw? = some lp
[715] open (local)  a : l.loweredPreFuse? = some run
[716] open (local)  a : l.paramsDesc? = some desc
[717] open (local)  a : l.bigNatPlan.isEmpty = false
[718] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[719] open (local)  a : sp ∈ w.2.2.2.2.2
[720] open (local)  g : IxCC.Fir.FunId
[721] open (local)  a : g ∈ l.boundFunIds
[722] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[723] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[724] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[725] open  a : f ∈ l.boundFunIds
[726] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[727] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[728] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[729] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[730] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[731] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[732] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[733] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[734] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[735] open  {w} : Aiur.Generic.SourceSemantics.World F
[736] open  {vs} : List IxCC.Fir.Val
[737] open  {ws} : List (Aiur.SourceValue F)
[738] open  {h} : Aiur.Heap F
[739] open  {h'} : Aiur.Heap F
[740] open  {r} : Aiur.SourceValue F
[741] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[742] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[743] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[744] open  hf : P.fun? g = some fd
[745] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[746] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[747] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[748] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[749] open  V₀ : Type w
[750] open  [inst] : Ix.Kernel.SetTheory V₀
[751] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[752] open  {exe} : ByteArray
[753] open  {bin} : ByteArray
[754] open  {thm} : ByteArray
[755] open  {eqs} : Option ByteArray
[756] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[757] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[758] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[759] open (local)  args : List (List ℕ)
[760] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[761] open (local)  s₀ : IxCC.X86.ByteEval.State
[762] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[763] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[764] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[765] open (local)  e : IxCC.X86.Exe.Process.Sys
[766] open (local)  a : e ∈ σ
[767] open (local)  s : IxCC.X86.ByteEval.State
[768] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[769] open (local)  a : IxCC.X86.Word
[770] open (local)  a : ¬IxCC.Correct.Writable exe a
[771] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[772] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[773] open (local)  fd : IxCC.X86.Word
[774] open (local)  b : List UInt8
[775] open (local)  r : IxCC.X86.Word
[776] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[777] open (local)  a : fd = 0
[778] open (local)  N : Ix.Kernel.Model V out.t.kenv
[779] open  {front} : IxCC.AiurBackend.Driver.Front
[780] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[781] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[782] open  {groups} : List (String × List String)
[783] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[784] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[785] open  {entryIdx} : ℕ
[786] open  {packageBytes} : ByteArray
[787] open  {sourceBytes} : ByteArray
[788] open  {pinnedPkgDigest} : ByteArray
[789] open  {pinnedVkDigest} : ByteArray
[790] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[791] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[792] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[793] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[794] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[795] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[796] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[797] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[798] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[799] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[800] open (local)  out : A → ByteArray × ByteArray × ByteArray
[801] open (local)  a : work ≤ 2 ^ 60
[802] open (local)  a : work ≤ 2 ^ 80
[803] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[804] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[805] open  {frontF} : IxCC.AiurBackend.Driver.Front
[806] open  {idxF} : ℕ
[807] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[808] open  {ptrSlopeF} : ℕ
[809] open  {ptrSlackF} : ℕ
[810] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[811] open  {groupsF} : List (String × List String)
[812] open  {idF} : String → Except String ℕ
[813] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[814] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[815] open  {entryIdxF} : ℕ
[816] open  {keyF} : CertiFri.P3.Wire.Key
[817] open  {sysF} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[818] open  {packageBytesF} : ByteArray
[819] open  {vkBytesF} : ByteArray
[820] open  {sourceBytesF} : ByteArray
[821] open  {pinnedPkgDigestF} : ByteArray
[822] open  {pinnedVkDigestF} : ByteArray
[823] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[824] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[825] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[826] open  hsysF : keyF.toPinnedSystem = some sysF
[827] open  hdecF : CertiFri.P3.Wire.decodeKey vkBytesF = some keyF
[828] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[829] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[830] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[831] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[832] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[833] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[834] open  hTF : CertiFri.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[835] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[836] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[837] open  hblF : keyF.params.logBlowup = 2
[838] open  hqnF : 128 ≤ keyF.params.numQueries
[839] open  hqpowF : keyF.params.queryPowBits = 20
[840] open  {frontV} : IxCC.AiurBackend.Driver.Front
[841] open  {idxV} : ℕ
[842] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[843] open  {ptrSlopeV} : ℕ
[844] open  {ptrSlackV} : ℕ
[845] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[846] open  {groupsV} : List (String × List String)
[847] open  {idV} : String → Except String ℕ
[848] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[849] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[850] open  {entryIdxV} : ℕ
[851] open  {keyV} : CertiFri.P3.Wire.Key
[852] open  {packageBytesV} : ByteArray
[853] open  {vkBytesV} : ByteArray
[854] open  {sourceBytesV} : ByteArray
[855] open  {pinnedPkgDigestV} : ByteArray
[856] open  {pinnedVkDigestV} : ByteArray
[857] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[858] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[859] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[860] open  hsysV : keyV.toPinnedSystem = some sysV
[861] open  hdecV : CertiFri.P3.Wire.decodeKey vkBytesV = some keyV
[862] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[863] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[864] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[865] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[866] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[867] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[868] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[869] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[870] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[871] open  hblV : keyV.params.logBlowup = 2
[872] open  hqnV : 128 ≤ keyV.params.numQueries
[873] open  hqpowV : keyV.params.queryPowBits = 20
[874] open (local)  adv : ByteArray × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[875] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[876] open (local)  a : ∀ (vks : ByteArray × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[877] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[878] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[879] open (local)  a : work2 ≤ 2 ^ 60
[880] open (local)  a : work2 ≤ 2 ^ 80
[881] open  {rowCapF} : ℕ
[882] open  {rowCapV} : ℕ
[883] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[884] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[885] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[886] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[887] open  {fuelEraseMin} : ℕ
[888] open  {constFold} : Bool
[889] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[890] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[891] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[892] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[893] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[894] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[895] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[896] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[897] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[898] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[899] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[900] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2391
[901] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[902] open  hFuel : fuelEraseMin = 4611686018427387903
[903] open  hFold : constFold = true
[904] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[905] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[906] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 36791858088640512
[907] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[908] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[909] open  {u32D} : ℕ
[910] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[911] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[912] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[913] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[914] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[915] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[916] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[917] open  compiled : Aiur.Optimized.GenericArtifact specialized
[918] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[919] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[920] open  a : cfg.bits ≤ 24
[921] open  a : plan.WellFormedActivation
[922] open  {rom} : Aiur.WidthROM IxVM_A.F
[923] open  a : rom.Valid
[924] open  a : rom.entries.length ≤ 2 ^ 39
[925] open  d : IxVM.Refinement.Digest
[926] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[927] open  {output} : Aiur.WireValue IxVM_A.F
[928] open  {result} : Aiur.Value IxVM_A.F
[929] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[930] open  {root} : Aiur.Circuit.Message IxVM_A.F
[931] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[932] open  a : root.channel ∉ cfg.names
[933] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[934] open  a : rows.length ≤ 2 ^ 39
[935] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[936] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[937] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[938] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[939] open (local)  v : Aiur.SourceValue IxVM_A.F
[940] open  {kb} : ByteArray
[941] open  {r} : Aiur.SourceValue MultiStark.F
[942] open  {h} : Aiur.Heap MultiStark.F
[943] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[944] open (local)  c : StarkWire.U64List
[945] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[946] open (local)  a : StarkWire.u64ListLen c ≤ 18
[947] open (local)  hd : StarkWire.ShardHeader
[948] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[949] open (local)  b : ℕ
[950] open (local)  a : b ∈ hd.active.toL
[951] open (local)  a : b ∈ hd.logDegrees.toL
[952] open (local)  xs : StarkWire.U64List
[953] open (local)  a : xs ∈ hd.claims.toL
[954] open (local)  x : StarkWire.U64Bytes
[955] open (local)  a : x ∈ xs.toL
[956] open (local)  m : StarkWire.BatchMessage
[957] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[958] open (local)  a : x ∈ m.args.toL
[959] open (local)  p : StarkWire.ShardProof
[960] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[961] open (local)  a : b ∈ p.active.toL
[962] open (local)  e : StarkWire.ExtGl
[963] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[964] open (local)  a : b ∈ p.logDegrees.toL
[965] open (local)  c : StarkWire.DigestBytesList
[966] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[967] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[968] open (local)  bo : StarkWire.BatchMultiOpening
[969] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[970] open (local)  xss : StarkWire.U64ListList
[971] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[972] open (local)  a : xs ∈ xss.toL
[973] open (local)  d : StarkWire.DigestBytes
[974] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[975] open (local)  st : StarkWire.CommitPhaseMultiStep
[976] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[977] open (local)  es : StarkWire.ExtGlList
[978] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[979] open (local)  a : e ∈ Refine.ProofDes.extsL es
[980] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[981] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[982] open (local)  ess : StarkWire.ExtGlListList
[983] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[984] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[985] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[986] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[987] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[988] open  {s} : Aiur.Generic.Source MultiStark.F
[989] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[990] open  {C} : StarkWire.SysCircuitList
[991] open  {I} : StarkWire.OptIdxList
[992] open  {A} : StarkWire.NatList
[993] open  {av} : Aiur.SourceValue MultiStark.F
[994] open  {idv} : Aiur.SourceValue MultiStark.F
[995] open  {prv} : Aiur.SourceValue MultiStark.F
[996] open  {t} : Aiur.Heap MultiStark.F
[997] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[998] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[999] open  ha : Refine.RepNatList h A av
[1000] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[1001] open  {vi} : Aiur.SourceValue MultiStark.F
[1002] open  {ai} : Aiur.SourceValue MultiStark.F
[1003] open  {aidx} : Aiur.SourceValue MultiStark.F
[1004] open  {vb} : Aiur.SourceValue MultiStark.F
[1005] open  {dh} : Aiur.SourceValue MultiStark.F
[1006] open  {vpd} : Aiur.SourceValue MultiStark.F
[1007] open  {addr1} : Aiur.SourceValue MultiStark.F
[1008] open  {as1} : Aiur.SourceValue MultiStark.F
[1009] open  {w1} : Aiur.SourceValue MultiStark.F
[1010] open  {as2} : Aiur.SourceValue MultiStark.F
[1011] open  {addr2} : Aiur.SourceValue MultiStark.F
[1012] open  {as3} : Aiur.SourceValue MultiStark.F
[1013] open  {w2} : Aiur.SourceValue MultiStark.F
[1014] open  {astop} : Aiur.SourceValue MultiStark.F
[1015] open  {vP} : Aiur.SourceValue MultiStark.F
[1016] open  {sP} : Aiur.SourceValue MultiStark.F
[1017] open  {mV} : Aiur.Heap MultiStark.F
[1018] open  {mA} : Aiur.Heap MultiStark.F
[1019] open  {m1} : Aiur.Heap MultiStark.F
[1020] open  {mh} : Aiur.Heap MultiStark.F
[1021] open  {mpd} : Aiur.Heap MultiStark.F
[1022] open  {m2} : Aiur.Heap MultiStark.F
[1023] open  {m3} : Aiur.Heap MultiStark.F
[1024] open  {m4} : Aiur.Heap MultiStark.F
[1025] open  {m5} : Aiur.Heap MultiStark.F
[1026] open  {mP} : Aiur.Heap MultiStark.F
[1027] open  {mS} : Aiur.Heap MultiStark.F
[1028] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1029] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1030] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1031] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1032] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1033] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1034] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1035] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1036] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1037] open  {cP} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1038] open  {cS} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1039] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 80] h vb m1 cs1
[1040] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [vb] m1 dh mh csh
[1041] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh] mh vpd mpd cspd
[1042] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1043] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1044] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1045] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1046] open  epa1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP
[1047] open  epa2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS
[1048] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] mS vi mV cV
[1049] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1050] open  {B} : StarkWire.BatchProof
[1051] open  {bv} : Aiur.SourceValue MultiStark.F
[1052] open  {found} : Aiur.SourceValue MultiStark.F
[1053] open  {h'} : Aiur.Heap MultiStark.F
[1054] open  checked : Refine.Aggr.FixedBatch.check s = true
[1055] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1056] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1057] open  rep : Refine.RepBatch h B bv
[1058] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1059] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1060] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1061] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1062] open (local)  a : a ∈ bounds
[1063] open (local)  a : a ∈ budget
[1064] open (local)  a : a ∈ widths
[1065] open (local)  a : a ∈ unseg
[1066] open (local)  a : a ∈ challenges
[1067] open (local)  a : a ∈ messages
[1068] open (local)  a : a ∈ shards
[1069] open (local)  a : a ∈ zero
[1070] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1071] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1072] open  {cb} : ByteArray
[1073] open  key : WireBridge.FixedChild.checkKey kb = true
[1074] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1075] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1076] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1077] open  {pb} : ByteArray
[1078] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1079] open  {dv} : Aiur.SourceValue MultiStark.F
[1080] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1081] open (local)  name : String
[1082] open (local)  a : name ∈ Refine.retainedNames
[1083] open (local)  j : ℕ
[1084] open (local)  a : a ∈ vc
[1085] open (local)  X : StarkWire.U64ListList
[1086] open (local)  a : Refine.RepU64ListList t X found
[1087] open (local)  a : a ∈ bs
[1088] open  {d} : StarkWire.Digest32Words
[1089] open  {key} : Aiur.SourceValue MultiStark.F
[1090] open  {da} : Aiur.SourceValue MultiStark.F
[1091] open  {ad} : Aiur.SourceValue MultiStark.F
[1092] open  {out} : Aiur.SourceValue MultiStark.F
[1093] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.keyDigest kb.data.toList) = true
[1094] open  canon : Refine.Aggr.WordsCanon d
[1095] open  index : Refine.Canon idx
[1096] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, Refine.Aggr.wordsV d, da, Refine.natV idx, ai, ad] h out h' cs
[1097] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1098] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1099] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1100] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1101] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1102] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1103] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1104] open (local)  a : kb.size < 2 ^ 40
[1105] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1106] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1107] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1108] open  klen : kb.size < 2 ^ 40
[1109] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1110] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1111] open  bound : kb.size < 2 ^ 64
[1112] open  {spec} : Aiur.SourceValue MultiStark.F
[1113] open  {binding} : Aiur.SourceValue MultiStark.F
[1114] open  {cert} : Aiur.SourceValue MultiStark.F
[1115] open  ok : Refine.Aggr.FixedBinding.check s = true
[1116] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1117] open (local)  a : a ∈ calls
[1118] open  {od} : Aiur.SourceValue MultiStark.F
[1119] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1120] open (local)  a : a ∈ cl
[1121] open (local)  a : a ∈ cr
[1122] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1123] open  {kind} : Aiur.SourceValue MultiStark.F
[1124] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1125] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1126] open (local)  a : a ∈ external
[1127] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1128] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1129] open  valid : WireBridge.FixedChild.checkKey kb = true
[1130] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1131] open  {hv} : Aiur.SourceValue MultiStark.F
[1132] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1133] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1134] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1135] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1136] open  hh : Refine.RepShardHeaderList h B.headers hv
[1137] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1138] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1139] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1140] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1141] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1142] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1143] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1144] open  {mv} : Aiur.SourceValue MultiStark.F
[1145] open  {nv} : Aiur.SourceValue MultiStark.F
[1146] open  {z} : Aiur.SourceValue MultiStark.F
[1147] open  {l} : Aiur.SourceValue MultiStark.F
[1148] open  {f} : Aiur.SourceValue MultiStark.F
[1149] open  {input} : Aiur.SourceValue MultiStark.F
[1150] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1151] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1152] open  sample : Refine.Lenient.SampleBound 64 calls
[1153] open  hm : Refine.RepBatchMessageList h B.messages mv
[1154] open  hn : Refine.RepOpenedRound h B.pinned nv
[1155] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1156] open  {NA} : ℕ
[1157] open  {NV} : ℕ
[1158] open  {vA} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1159] open  {vV} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1160] open  {hvA} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1161] open  {hvV} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1162] open  {d₀} : CertiFri.P3.Digest
[1163] open  {dA} : CertiFri.P3.Digest
[1164] open  {l} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1165] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1166] open  hrA : kA.preprocessedCommit = some #[d₀]
[1167] open  hwA : kA.wireOk = true
[1168] open  hckA : (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1169] open  hkey : node.1 = vkA
[1170] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1171] open  hroot : ∀ (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest), (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → CertiFri.Merkle.root (CertiFri.P3.ByteOracle.baseHasherOf CertiFri.P3.DomainSep.v6Batch G) (CertiFri.Exec.Stark.fixedMatsF CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1172] open  hne : dA ≠ d₀
[1173] open  {ap} : AggregatePure.AllowedParams
[1174] open  {ad} : StarkWire.Digest32Words
[1175] open  {od} : StarkWire.Digest32Words
[1176] open  {rootV} : CertiFri.P3.Digest
[1177] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1178] open  hdecV : CertiFri.P3.Wire.decodeKey kb = some kV
[1179] open  hrV : kV.preprocessedCommit = some #[rootV]
[1180] open  hidxV : ap.verifyIdx = idxV
[1181] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1182] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1183] open  {rootA} : CertiFri.P3.Digest
[1184] open  {idxA} : ℕ
[1185] open  hrA : kA.preprocessedCommit = some #[rootA]
[1186] open  hpinA : ap.selfVkDigest = Refine.Aggr.keyDigest vkA.data.toList
[1187] open  hidxA : ap.aggrIdx = idxA
[1188] open  hkSize : vkA.size < 2 ^ 40
[1189] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1190] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1191] open (local)  a : a = b
[1192] open (local)  a : node.2.2.size < 2 ^ 40
[1193] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1194] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1195] open  hsize : node.2.2.size < 2 ^ 40
[1196] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1197] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1198] open  {k} : CertiFri.P3.Wire.Key
[1199] open  hd : CertiFri.P3.Wire.decodeKey vk = some k
[1200] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1201] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1202] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1203] open  {m} : Aiur.Heap MultiStark.F
[1204] open  {n} : Aiur.Heap MultiStark.F
[1205] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1206] open  {v} : Aiur.SourceValue MultiStark.F
[1207] open  {a} : Aiur.Heap MultiStark.F
[1208] open  {b} : Aiur.Heap MultiStark.F
[1209] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1210] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1211] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1212] open  claims : Refine.Aggr.FixedClaims.check s = true
[1213] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1214] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1215] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1216] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1217] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1218] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1219] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1220] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1221] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1222] open  {sys} : Aiur.SourceValue MultiStark.F
[1223] open  {allowed} : Aiur.SourceValue MultiStark.F
[1224] open  {unit} : Aiur.SourceValue MultiStark.F
[1225] open  {mid} : Aiur.Heap MultiStark.F
[1226] open  {child} : Aiur.Heap MultiStark.F
[1227] open  {d} : Aiur.Heap MultiStark.F
[1228] open  {e} : Aiur.Heap MultiStark.F
[1229] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1230] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1231] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1232] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1233] open  canon : Refine.Aggr.WordsCanon ap.selfVkDigest
[1234] open  idx : Refine.Canon ap.aggrIdx
[1235] open  adOk : Refine.Aggr.WordsCanon ad
[1236] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest] h sys mid loadCalls
[1237] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1238] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1239] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1240] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1241] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1242] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1243] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1244] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1245] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1246] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1247] open (local)  a : pb.size < 2 ^ 40
[1248] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey (kb, cb, pb).1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1249] open  ok : Refine.Aggr.FixedComp.check s = true
[1250] open  steps : Refine.Aggr.FixedComp.Steps s
[1251] open  {c} : StarkWire.SysCircuit
[1252] open  {row} : Array ℕ
[1253] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1254] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1255] open  hw : Refine.StarkVerifier.CircuitWf c
[1256] open  {ctx} : CompressWrapPure.EvalCtx
[1257] open  {lch} : StarkWire.ExtGl
[1258] open  {fch} : StarkWire.ExtGl
[1259] open  {accp} : StarkWire.ExtGl
[1260] open  {naccp} : StarkWire.ExtGl
[1261] open  {alpha} : StarkWire.ExtGl
[1262] open  {inorm} : ℕ
[1263] open  {vm} : Aiur.SourceValue MultiStark.F
[1264] open  {vmn} : Aiur.SourceValue MultiStark.F
[1265] open  {vp} : Aiur.SourceValue MultiStark.F
[1266] open  {vpn} : Aiur.SourceValue MultiStark.F
[1267] open  {vs2} : Aiur.SourceValue MultiStark.F
[1268] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1269] open  {vpub} : Aiur.SourceValue MultiStark.F
[1270] open  {vf} : Aiur.SourceValue MultiStark.F
[1271] open  {vl} : Aiur.SourceValue MultiStark.F
[1272] open  {vt} : Aiur.SourceValue MultiStark.F
[1273] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1274] open  hfch : Refine.ExtOk fch
[1275] open  halpha : Refine.ExtOk alpha
[1276] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1277] open  code : Refine.Aggr.FixedDispatch.check s = true
[1278] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1279] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1280] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1281] open (local)  a : a ∈ child
[1282] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1283] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1284] open  sample : Refine.Lenient.SampleBound 64 cs
[1285] open  {blob} : List UInt8
[1286] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1287] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od cs 17
[1288] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1289] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1290] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1291] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1292] open  hfalse : ¬ExtStmt od
[1293] open (local)  kind : Bool
[1294] open (local)  d : StarkWire.Digest32Words
[1295] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1296] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1297] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1298] open  {shape} : ℕ
[1299] open  hlo : 2 ≤ shape
[1300] open  hhi : shape ≤ 9
[1301] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od shape
[1302] open  ok : Refine.Aggr.FixedEntry.check s = true
[1303] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1304] open  {base} : ℕ
[1305] open  {ns} : StarkWire.SysNodeList
[1306] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1307] open  ok : Refine.Aggr.FixedEval.check s = true
[1308] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1309] open  i : ℕ
[1310] open  {f} : ℕ
[1311] open  hi : i < StarkWire.sysNodeListLen ns
[1312] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1313] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1314] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1315] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1316] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1317] open  samples : Refine.Lenient.SampleBound 64 cs
[1318] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1319] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1320] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1321] open  {start} : ℕ
[1322] open  {args} : StarkWire.NatList
[1323] open  {gv} : CompressWrapPure.ExtTriple
[1324] open  {vg0} : Aiur.SourceValue MultiStark.F
[1325] open  {vg1} : Aiur.SourceValue MultiStark.F
[1326] open  {vg2} : Aiur.SourceValue MultiStark.F
[1327] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1328] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1329] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1330] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1331] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1332] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1333] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1334] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1335] open  {i} : ℕ
[1336] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1337] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1338] open  hb : base < 2 ^ 32
[1339] open  hi : Refine.Canon i
[1340] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1341] open  {expected} : StarkWire.Digest32Words
[1342] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1343] open  hd : Refine.Aggr.WordsCanon d
[1344] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [Refine.Aggr.wordsV d] h r h' calls
[1345] open  {tl} : StarkWire.U64List
[1346] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1347] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1348] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1349] open (local)  i : ℕ
[1350] open (local)  a : i < 8
[1351] open  {lcount} : ℕ
[1352] open  {k} : ℕ
[1353] open  {inj} : CompressWrapPure.ExtTriple
[1354] open  {bv} : CompressWrapPure.ExtTriple
[1355] open  ok : Refine.Aggr.FixedLogup.check s = true
[1356] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1357] open  hlc : lcount < 2 ^ 16
[1358] open  hk1 : 1 ≤ k
[1359] open  hk : k ≤ 8
[1360] open  hgv : Refine.StarkVerifier.TripOk gv
[1361] open  lks : StarkWire.SysLookupList
[1362] open  {acc} : StarkWire.ExtGl
[1363] open  {j} : ℕ
[1364] open  {g} : ℕ
[1365] open  {rem} : ℕ
[1366] open  {p0} : StarkWire.ExtGl
[1367] open  {p1} : StarkWire.ExtGl
[1368] open  {p2} : StarkWire.ExtGl
[1369] open  {r0} : StarkWire.ExtGl
[1370] open  {r1} : StarkWire.ExtGl
[1371] open  {r2} : StarkWire.ExtGl
[1372] open  hacc : Refine.ExtOk acc
[1373] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1374] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1375] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1376] open  hg : g ≤ j
[1377] open  hr1 : 1 ≤ rem
[1378] open  hrk : rem ≤ k
[1379] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
  (have y :=
    have y :=
      have y := [vs2n, vpub, vf, vl, vt];
      vmn :: vp :: vpn :: vs2 :: y;
    have y := Refine.extV gv.e1 :: Refine.extV gv.e2 :: Refine.natV base :: vm :: y;
    Refine.extV bv.e0 :: Refine.extV bv.e1 :: Refine.extV bv.e2 :: Refine.extV gv.e0 :: y;
  have y :=
    have y := Refine.extV r1 :: Refine.extV r2 :: Refine.extV inj.e0 :: Refine.extV inj.e1 :: Refine.extV inj.e2 :: y;
    Refine.extV p0 :: Refine.extV p1 :: Refine.extV p2 :: Refine.extV r0 :: y;
  have y := Refine.natV lcount :: Refine.natV g :: Refine.natV rem :: Refine.natV k :: y;
  Refine.extV acc :: Refine.extV alpha :: Refine.natV start :: Refine.natV j :: y)
  h r h' cs
[1380] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1381] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1382] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1383] open  hi : i < tbl.circuits.size
[1384] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1385] open  {base} : Aiur.SourceValue MultiStark.F
[1386] open  {zeros} : Aiur.SourceValue MultiStark.F
[1387] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1388] open  {md} : Aiur.SourceValue MultiStark.F
[1389] open  {lookup} : Aiur.SourceValue MultiStark.F
[1390] open  {nlk} : Aiur.SourceValue MultiStark.F
[1391] open  {k} : Aiur.SourceValue MultiStark.F
[1392] open  {mw} : Aiur.SourceValue MultiStark.F
[1393] open  {pw} : Aiur.SourceValue MultiStark.F
[1394] open  {ph} : Aiur.SourceValue MultiStark.F
[1395] open  {s2w} : Aiur.SourceValue MultiStark.F
[1396] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1397] open  atCircuit : C.toL[i]? = some c
[1398] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1399] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1400] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1401] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1402] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1403] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1404] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1405] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1406] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1407] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1408] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1409] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1410] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1411] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1412] open  a : i < StarkWire.sysNodeListLen ns
[1413] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1414] open  {S} : StarkWire.SysKey
[1415] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1416] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1417] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1418] open  {ids} : StarkWire.NatList
[1419] open  {circs} : StarkWire.SysCircuitList
[1420] open  {pis} : StarkWire.OptIdxList
[1421] open  {lds} : StarkWire.NatList
[1422] open  {accs} : StarkWire.ExtGlList
[1423] open  {s1} : StarkWire.OpenedRound
[1424] open  {s2} : StarkWire.OpenedRound
[1425] open  {q} : StarkWire.OpenedRound
[1426] open  {po} : StarkWire.PreprocessedOpt
[1427] open  {zeta} : StarkWire.ExtGl
[1428] open  {vc} : Aiur.SourceValue MultiStark.F
[1429] open  {va} : Aiur.SourceValue MultiStark.F
[1430] open  {v1} : Aiur.SourceValue MultiStark.F
[1431] open  {v2} : Aiur.SourceValue MultiStark.F
[1432] open  {vpo} : Aiur.SourceValue MultiStark.F
[1433] open  {vq} : Aiur.SourceValue MultiStark.F
[1434] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1435] open  {vlch} : Aiur.SourceValue MultiStark.F
[1436] open  {vfch} : Aiur.SourceValue MultiStark.F
[1437] open  {valpha} : Aiur.SourceValue MultiStark.F
[1438] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1439] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1440] open  _hc : Refine.RepNatList h ids vc
[1441] open  _hp : Refine.RepOptIdxList h pis vp
[1442] open  _hl : Refine.RepNatList h lds vl
[1443] open  _ha : Refine.RepExtList h accs va
[1444] open  _h1 : Refine.RepOpenedRound h s1 v1
[1445] open  _h2 : Refine.RepOpenedRound h s2 v2
[1446] open  _hpo : Refine.RepPrepOpt h po vpo
[1447] open  _hq : Refine.RepOpenedRound h q vq
[1448] open  _haccp : Refine.RepExt h accp vaccp
[1449] open  _hlch : Refine.RepExt h lch vlch
[1450] open  _hfch : Refine.RepExt h fch vfch
[1451] open  _halpha : Refine.RepExt h alpha valpha
[1452] open  _hzeta : Refine.RepExt h zeta vzeta
[1453] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1454] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1455] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1456] open  {lk} : Aiur.SourceValue MultiStark.F
[1457] open  {rk} : Aiur.SourceValue MultiStark.F
[1458] open  ok : Refine.Aggr.FixedPair.check s = true
[1459] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1460] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1461] open  {out} : StarkWire.Digest32Words
[1462] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1463] open (local)  a : child = Refine.Aggr.wordsV d
[1464] open (local)  a : Refine.Aggr.WordsCanon d
[1465] open (local)  a : Refine.Aggr.WordsCanon out
[1466] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1467] open  dv : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1468] open  da : Refine.Aggr.WordsCanon ap.selfVkDigest
[1469] open  vi : Refine.Canon ap.verifyIdx
[1470] open  ai : Refine.Canon ap.aggrIdx
[1471] open  auth : Refine.Aggr.WordsCanon ad
[1472] open  recursive : Bool
[1473] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1474] open  {c} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns α
[1475] open  hc : c.QueryBound Q
[1476] open  code : Refine.Aggr.FixedParent.check s = true
[1477] open  output : Refine.Aggr.WordsCanon od
[1478] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1479] open (local)  a : shape < 10
[1480] open (local)  a : 10 ≤ shape
[1481] open (local)  a : shape ≤ 12
[1482] open (local)  a : 13 ≤ shape
[1483] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1484] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1485] open  {H} : StarkWire.ShardHeaderList
[1486] open  {P} : StarkWire.OpenedRound
[1487] open  {pv} : Aiur.SourceValue MultiStark.F
[1488] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1489] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1490] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1491] open  hP : Refine.StarkVerifier.RepRound h P pv
[1492] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1493] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1494] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1495] open  {pins} : StarkWire.ExtGlListList
[1496] open  a : Refine.RepNatList h A av
[1497] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1498] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1499] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1500] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1501] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1502] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1503] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1504] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1505] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1506] open  {c} : StarkWire.DigestBytesList
[1507] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1508] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1509] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1510] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1511] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1512] open (local)  a : a ∈ lc
[1513] open (local)  a : a ∈ rc
[1514] open  {vk} : StarkWire.Digest32Words
[1515] open  {selfVk} : StarkWire.Digest32Words
[1516] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1517] open  canon : Refine.Aggr.WordsCanon vk
[1518] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [Refine.Aggr.wordsV vk, Refine.Aggr.wordsV selfVk, od] h r t cs
[1519] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1520] open  vk : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1521] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1522] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1523] open  {out} : StarkWire.ByteList
[1524] open  {pb} : StarkWire.ByteList
[1525] open  {pre} : Refine.Range.Preamble
[1526] open  {c} : Aiur.Heap MultiStark.F
[1527] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1528] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1529] open  stmt : (AggregatePure.aggrParseRange out).ok = 1
[1530] open  addr : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1531] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1532] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1533] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1534] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1535] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1536] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (AggregatePure.aggrParseRange out).lo) (Refine.u64V (AggregatePure.aggrParseRange out).hi) (Refine.extV (AggregatePure.aggrParseRange out).residual) hv pv z l f input c t
[1537] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1538] open (local)  a : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) ≤ 65536
[1539] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1540] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1541] open (local)  a : k.size < 2 ^ 40
[1542] open (local)  a : p.size < 2 ^ 40
[1543] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1544] open (local)  {l} : StarkWire.ByteList
[1545] open (local)  {r} : StarkWire.ByteList
[1546] open (local)  {ls} : List StarkWire.ByteList
[1547] open (local)  {rs} : List StarkWire.ByteList
[1548] open (local)  a : Refine.Range.stmtDigest j.leftBytes = Refine.Range.stmtDigest l
[1549] open (local)  a : Refine.Range.stmtDigest j.rightBytes = Refine.Range.stmtDigest r
[1550] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1551] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1552] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1553] open  {bytes} : List StarkWire.ByteList
[1554] open  {xs} : List StarkWire.ByteList
[1555] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1556] open  nc : ¬Refine.Range.Collision xs
[1557] open  sub : bytes ⊆ xs
[1558] open (local)  {pb} : StarkWire.ByteList
[1559] open (local)  {pre} : Refine.Range.Preamble
[1560] open (local)  a : pb ∈ xs
[1561] open (local)  a : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1562] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1563] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1564] open (local)  {out} : StarkWire.ByteList
[1565] open (local)  {bytes} : List StarkWire.ByteList
[1566] open (local)  a : Refine.Range.stmtDigest bs = Refine.Range.stmtDigest out
[1567] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1568] open  {da} : StarkWire.Digest32Words
[1569] open  {c} : StarkWire.U64List
[1570] open  canon : Refine.Aggr.WordsCanon da
[1571] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, Refine.Aggr.wordsV da] h sys mid loadCalls
[1572] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1573] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1574] open  width : StarkWire.u64ListLen c = 18
[1575] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1576] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1577] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1578] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1579] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1580] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1581] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1582] open  baseOk : base < 2 ^ 32
[1583] open  canon : Refine.Canon i
[1584] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1585] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1586] open  hit : tbl.circuits[i]? = some row
[1587] open  {zs} : StarkWire.NatList
[1588] open  ok : Refine.Aggr.FixedRoots.check s = true
[1589] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1590] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1591] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1592] open  hacc : Refine.RepExt h acc va
[1593] open  halpha : Refine.RepExt h alpha valpha
[1594] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1595] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1596] open  {st} : CompressWrapPure.ChallengerState
[1597] open  {ip} : Aiur.SourceValue MultiStark.F
[1598] open  {op} : Aiur.SourceValue MultiStark.F
[1599] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1600] open  a : ∀ c ∈ cs', c ∈ cs
[1601] open  a : Refine.Transcript.ChRep h st ip op
[1602] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1603] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1604] open (local)  a : j < k
[1605] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1606] open (local)  a : j ≤ k
[1607] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1608] open  {hd} : StarkWire.ShardHeader
[1609] open  {shard} : ℕ
[1610] open  {q} : StarkWire.ShardProof
[1611] open  {inp} : StarkWire.ByteList
[1612] open  {z0} : StarkWire.ExtGl
[1613] open  {qv} : Aiur.SourceValue MultiStark.F
[1614] open  {iv} : Aiur.SourceValue MultiStark.F
[1615] open  {lv} : Aiur.SourceValue MultiStark.F
[1616] open  {fv} : Aiur.SourceValue MultiStark.F
[1617] open  {zv} : Aiur.SourceValue MultiStark.F
[1618] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1619] open  ood : Refine.Aggr.FixedShard.Ood s S
[1620] open  hSok : Refine.StarkVerifier.SysOk S
[1621] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1622] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1623] open  hHd : Refine.RepShardHeader h hd hv
[1624] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1625] open  hShard : shard < 2 ^ 32
[1626] open  hQ : Refine.RepProof h q qv
[1627] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1628] open  hInp : Refine.RepBytes h inp iv
[1629] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1630] open  hLch : Refine.RepExt h lch lv
[1631] open  hFch : Refine.RepExt h fch fv
[1632] open  hZ0 : Refine.RepExt h z0 zv
[1633] open  hPins : Refine.RepExtListList h pins nv
[1634] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1635] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1636] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1637] open  hb : Refine.StarkVerifier.Bounded cs
[1638] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1639] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1640] open  {acc} : Aiur.SourceValue MultiStark.F
[1641] open  a : calls ⊆ cs
[1642] open  a : Refine.RepShardHeaderList h B.headers hv
[1643] open  a : Refine.RepProofList h B.proofs pv
[1644] open  a : Refine.RepOpenedRound h B.pinned nv
[1645] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1646] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1647] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1648] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1649] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1650] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1651] open  {active} : StarkWire.SysCircuitList
[1652] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1653] open  ha : Refine.RepNatList h ids idv
[1654] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1655] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1656] open  hp : Refine.RepExtListList h pins pv
[1657] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1658] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1659] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1660] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1661] open  {d} : ℕ
[1662] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1663] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1664] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1665] open (local)  a : cs ∈ traces
[1666] open (local)  ⦃a⦄ : StarkWire.ByteList
[1667] open (local)  a : a ∈ bytes
[1668] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1669] open (local)  a : rn ∈ recNodes
[1670] open (local)  a : rn.2.2.size < 2 ^ 40
[1671] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1672] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1673] open (local)  a : cs ∈ sum.traces
[1674] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1675] open (local)  a : lf ∈ sum.leaves
[1676] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1677] open (local)  a : rn ∈ sum.recNodes
[1678] open (local)  ex : StarkWire.Digest32Words
[1679] open (local)  a : ex ∈ sum.externals
[1680] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1681] open  hsome : read n = some step
[1682] open  hne : step.od ≠ od
[1683] open  hnone : read n = none
[1684] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1685] open  vkA : ByteArray
[1686] open  blob : List UInt8
[1687] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1688] open  od : StarkWire.Digest32Words
[1689] open  hread : read n = some step
[1690] open  had : step.ad = Refine.Aggr.keyDigest blob
[1691] open  hod : step.od = od
[1692] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Range.stmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Range.stmtDigest j.rightBytes))
[1693] open (local)  a : blob' = blob
[1694] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1695] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes)
[1696] open (local)  a : nL.1 = vkA
[1697] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1698] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes)
[1699] open (local)  a : nR.1 = vkA
[1700] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od 12
[1701] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1702] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1703] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1704] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1705] open  hrecRange : ∀ {blob' : List UInt8} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1706] open  hinv : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) < Refine.Range.rangeLo (AggregatePure.aggrParseRange out)
[1707] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision (out :: hashed)
[1708] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1709] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Range.rangeHi (AggregatePure.aggrParseRange j.leftBytes) ≠ Refine.Range.rangeLo (AggregatePure.aggrParseRange j.rightBytes)
[1710] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1711] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1712] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1713] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1714] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1715] open  {cd} : StarkWire.Digest32Words
[1716] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → read c = none
[1717] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1718] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1719] open  hdec : CertiFri.P3.Wire.decodeKey vkA = some kA
[1720] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true = true
[1721] open  hs : kA.toPinnedSystem = some sysA
[1722] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1723] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1724] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1725] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1726] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1727] open (local)  a : c ∈ cs
[1728] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1729] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1730] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1731] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1732] open  {P} : CertiFri.Stark.Profile
[1733] open  {balance} : Bool
[1734] open  {plain} : Bool
[1735] open  checked : P.keyChecksPinnedImported CertiFri.Stark.Preset.binary kb T balance plain = true
[1736] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1737] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1738] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1739] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1740] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1741] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1742] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1743] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1744] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1745] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1746] open  a : i < 65536
[1747] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1748] open  a : Refine.RepShardHeader h hd hv
[1749] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1750] open  a : Refine.RepProof h q pv
[1751] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1752] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1753] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1754] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1755] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1756] open  a : Refine.RepExtListList h pins nv
[1757] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1758] open  ok : Refine.Aggr.FixedWeights.check s = true
[1759] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1760] open  count : Refine.Canon tbl.circuits.size
[1761] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1762] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1763] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[1764] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1765] open  {maxDepth} : ℕ
[1766] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1767] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1768] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1769] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1770] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1771] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1772] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1773] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1774] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1775] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1776] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1777] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1778] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1779] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1780] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1781] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1782] open (local)  a : rom.Valid
[1783] open (local)  a : rom.entries.length ≤ rowCap
[1784] open (local)  a : rows.length ≤ rowCap
[1785] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1786] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1787] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1788] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1789] open (local)  a : kv ∈ p.consts
[1790] open (local)  a : kv ∈ p.blobs
[1791] open (local)  a : kv ∈ p.roles
[1792] open (local)  a : kv ∈ p.trees
[1793] open (local)  a : kv ∈ p.advice
[1794] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1795] open  root : n.1 = CertiFri.P3.Wire.encodeKey kA
[1796] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1797] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1798] open  log : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1799] open (local)  {ap} : AggregatePure.AllowedParams
[1800] open (local)  {w} : AggregatePure.ChildProofWitness
[1801] open (local)  {dig} : StarkWire.Digest32Words
[1802] open (local)  a : AggregateSpec.TreeUsesChild t w
[1803] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1804] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1805] open  {blob} : ByteArray
[1806] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1807] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1808] open  {allow} : StarkWire.ByteList
[1809] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1810] open  canonical : CompressWrapSpec.ValidBytes allow
[1811] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1812] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1813] open  {pre} : ByteArray × ByteArray → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1814] open  {Valid} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1815] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1816] open  {ko} : CertiFri.P3.Digest
[1817] open  {cp} : ByteArray × ByteArray
[1818] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1819] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1820] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (CertiFri.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1821] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1822] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1823] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1824] open (local)  a : cb.size < 2 ^ 35
[1825] open (local)  a : n.2.1.size < 2 ^ 35
[1826] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1827] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1828] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1829] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1830] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1831] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1832] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1833] open (local)  a : evalLeaves = []
[1834] open (local)  a : pCtx.hasAxioms = true
[1835] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1836] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1837] open (local)  a : c₀ ∈ block
[1838] open (local)  addr : IxCCAiur.IxVM.Wire.DigestWords
[1839] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1840] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1841] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1842] open (local)  a : seeds = []
[1843] open (local)  a : IxCCAiur.IxVM.Wire.DigestWords
[1844] open (local)  a : a ∈ seeds
[1845] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1846] open (local)  refClaim : ByteArray
[1847] open (local)  refRoleBytes : ByteArray
[1848] open (local)  refConstBytes : ByteArray
[1849] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1850] open (local)  falseAddr : IxCCAiur.IxVM.Wire.DigestWords
[1851] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1852] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1853] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1854] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.DigestWords), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1855] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1856] open  {entryA} : String
[1857] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1858] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1859] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1860] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1861] open  {pkgBytesV} : ByteArray
[1862] open  {srcBytesV} : ByteArray
[1863] open  {pinnedPkgV} : ByteArray
[1864] open  {pinnedVkV} : ByteArray
[1865] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1866] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1867] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1868] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1869] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1870] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1871] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1872] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1873] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1874] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1875] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1876] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1877] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1878] open (local)  {tbl} : List ByteArray
[1879] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1880] open (local)  t : AggregatePure.AggrTreeWitness
[1881] open (local)  a : t.rootStep = w
[1882] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1883] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1884] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1885] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1886] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1887] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1888] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1889] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1890] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1891] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1892] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1893] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1894] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1895] open (local)  tbl : List ByteArray
[1896] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1897] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1898] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1899] open  view : IxVM.Refinement.View
[1900] open  hashedBlobs : List ByteArray
[1901] open  refs : List ByteArray
[1902] open  b₀ : Address
[1903] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1904] open  Dep : Address → Address → Prop
[1905] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1906] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1907] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1908] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1909] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1910] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1911] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1912] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1913] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1914] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1915] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1916] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1917] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1918] open  {root} : CertiFri.P3.Digest
[1919] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1920] open  hk : n.1 = CertiFri.P3.Wire.encodeKey k
[1921] open  hd : CertiFri.P3.Wire.decodeKey n.1 = some k
[1922] open  hr : k.preprocessedCommit = some #[root]
[1923] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1924] open (local)  a : kind = 1
[1925] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1926] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1927] open  {s} : AggregatePure.AggrStepWitness
[1928] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1929] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1930] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1931] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1932] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1933] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1934] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1935] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1936] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1937] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1938] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1939] open  hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1940] open  hvV : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1941] open  l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1942] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1943] open (local)  s : AggregatePure.AggrStepWitness
[1944] open (local)  a : raw m = some s
[1945] open (local)  idxV : ℕ
[1946] open (local)  blob : ByteArray
[1947] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1948] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1949] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[1950] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[1951] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[1952] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[1953] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[1954] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[1955] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1956] open  {entryV} : String
[1957] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[1958] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[1959] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1960] open  {ι} : Type
[1961] open  {setup} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K
[1962] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1963] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1964] open  {wt} : ι → CertiFri.P3.DomainSep.KeyedInput → ℕ
[1965] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1966] open  {κ} : ℕ → ℕ → ℝ
[1967] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1968] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1969] open  {A} : Type
[1970] open  adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1971] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1972] open  {W} : ι → ℕ
[1973] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1974] open  hcl : Class A adv root
[1975] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1976] open  depth : ℕ
[1977] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1978] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1979] open  {pA} : CertiFri.Stark.Profile
[1980] open  {pV} : CertiFri.Stark.Profile
[1981] open  {sA} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1982] open  {sV} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1983] open  {tA} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1984] open  {tV} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1985] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1986] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[1987] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[1988] open (local)  i : Bool
[1989] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[1990] open  {pkgBytesF} : ByteArray
[1991] open  {srcBytesF} : ByteArray
[1992] open  {pinnedPkgF} : ByteArray
[1993] open  {pinnedVkF} : ByteArray
[1994] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[1995] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[1996] open  {keyO} : CertiFri.P3.Wire.Key
[1997] open  {sysO} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1998] open  {TO} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1999] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2000] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2001] open  hsysO : keyO.toSystem = some sysO
[2002] open  hckO : keyO.check = true
[2003] open  hwO : keyO.wireOk = true
[2004] open  hrootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[2005] open  hkcO : Pf.keyChecksOneShardImported pre (CertiFri.P3.Wire.encodeKey keyO) TO false true = true
[2006] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2007] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2008] open (local)  WF : ℕ
[2009] open (local)  WO : ℕ
[2010] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[2011] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2012] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[2013] open (local)  outF : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[2014] open (local)  outerOut : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2015] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2016] open (local)  a : Class (((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[2017] open (local)  WI : Bool → ℕ
[2018] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2019] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2020] open  {vkBytesO} : ByteArray
[2021] open  {keyO} : CertiFri.P3.Wire.ZkKey
[2022] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2023] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2024] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2025] open  hsrcO : LO.base.source = prepO.environment.source
[2026] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2027] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2028] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2029] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2030] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2031] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2032] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some keyO
[2033] open  hTO : CertiFri.Exec.Stark.fixedTraceOkZk sysO TO = true
[2034] open  hRootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2035] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2036] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2037] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2038] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2039] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2040] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (CertiFri.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2041] open (local)  a : Class ((CertiFri.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2042] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2043] open  vkDigest : Address
[2044] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2045] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2046] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2047] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2048] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2049] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2050] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2051] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2052] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2053] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2054] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2055] open (local)  i : Fin 7
[2056] open (local)  i : Fin (7 + 1)
[2057] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2058] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2059] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2060] open (local)  hopOut : Fin (7 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2061] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2062] open (local)  a : Class (((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2063] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2064] open  {Node} : Type
[2065] open  {NS} : ℕ
[2066] open  hS : setup.QueryBound NS
[2067] open  V : Ix.Cert.Aggr.Recursion.RomVerifier CertiFri.P3.ByteOracle.ByteAns Node
[2068] open  root : K × A → Node
[2069] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2070] open  hcol : Refine.Range.Collision xs
[2071] open (local)  a : e₁.fst = e₂.fst
[2072] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2073] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2074] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2075] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2076] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2077] open  hlen : cb.size < 2 ^ 35
[2078] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2079] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2080] open (local)  a : x = vkA
[2081] open (local)  a : x = cb
[2082] open  {leafOd} : StarkWire.Digest32Words
[2083] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2084] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2085] open  hfit : leafNode.2.2.size < 2 ^ 40
[2086] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2087] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2088] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2089] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2090] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2091] open (local)  a : (read m).isSome = true
[2092] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2093] open (local)  {d} : ℕ
[2094] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2095] open (local)  {od} : StarkWire.Digest32Words
[2096] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2097] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2098] open  {bytesV} : ByteArray
[2099] open  {equationsV} : Json
[2100] open  {rootsV} : List String
[2101] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2102] open  {limitsV} : Ix.Kernel.Admission.Limits
[2103] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2104] open  {frV} : IxCC.AiurBackend.Driver.Front
[2105] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2106] open  {envV?} : Option IxCC.Ixon.V3.Env
[2107] open  {rootIdxV} : ℕ
[2108] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2109] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2110] open  {fuelEraseV} : Bool
[2111] open  {fuelEraseMinV} : ℕ
[2112] open  {deadFieldEraseV} : Bool
[2113] open  {constFoldV} : Bool
[2114] open  {partialEvalTargetedV} : Bool
[2115] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2116] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[2117] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2118] open  {manifestRootV} : IxCC.Src.CId
[2119] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2120] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2121] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2122] open  {bindSlopeV} : ℕ
[2123] open  {bindSlackV} : ℕ
[2124] open  {maxDepthV} : ℕ
[2125] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2126] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2127] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2128] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2129] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2130] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2131] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2132] open  hsysA : kA.toPinnedSystem = some sysA
[2133] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2134] open  hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true
[2135] open  hTA : CertiFri.Exec.Stark.fixedTraceOk sysA TA = true
[2136] open  {BF} : CertiFri.Stark.BatchBounds
[2137] open  {BV} : CertiFri.Stark.BatchBounds
[2138] open  {BA} : CertiFri.Stark.BatchBounds
[2139] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2140] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2141] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2142] open  {BO} : CertiFri.Stark.BatchBounds
[2143] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2144] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2145] open  hplainCO : CertiFri.Stark.Admissible.constraintsPlainOk sysO = true
[2146] open  hTO : CertiFri.Exec.Stark.fixedTraceOk sysO TO = true
[2147] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2148] open (local)  s₀ : CertiFri.P3.Digest
[2149] open (local)  {fslots} : ℕ
[2150] open (local)  {slots} : ℕ
[2151] open (local)  {width} : ℕ
[2152] open (local)  _hfslots : 32 ≤ fslots
[2153] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2154] open (local)  _hwidth : 32 ≤ width
[2155] open (local)  {W_aux} : Type
[2156] open (local)  [inst] : Fintype W_aux
[2157] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2158] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2159] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2160] open (local)  _hψ0 : CertiFri.Qrom.IsUnitState ψ0
[2161] open (local)  {Q} : ℕ
[2162] open (local)  {NvF} : ℕ
[2163] open (local)  {NvV} : ℕ
[2164] open (local)  {NvA} : ℕ
[2165] open (local)  {NvO} : ℕ
[2166] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2167] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2168] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2169] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2170] open (local)  _hNvF : BF.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2171] open (local)  _hNvV : BV.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2172] open (local)  _hNvA : BA.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2173] open (local)  _hNvO : BO.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2174] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2175] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2176] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2177] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2178] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2179] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2180] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2181] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2182] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2183] open (local)  m : ℕ
[2184] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2185] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2186] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2187] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2188] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2189] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2190] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.BatchBounds
[2191] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2192] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2193] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2194] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2195] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2196] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2197] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2198] open (local)  {advU} : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2199] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2200] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2201] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2202] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2203] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2204] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2205] open (local)  attemptV : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2206] open (local)  attemptO : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2207] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2208] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2209] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2210] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2211] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2212] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2213] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2214] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2215] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2216] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2217] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2218] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2219] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2220] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2221] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2222] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2223] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2224] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2225] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2226] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2227] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2228] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2229] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2230] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2231] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2232] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[2233] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2234] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2235] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2236] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2237] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2238] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2239] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2240] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2241] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2242] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2243] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2244] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2245] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2246] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2247] open (local)  _hAdvU : ∀ (d : CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU d k)
[2248] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2249] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2250] open (local)  attemptBind : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2251] open (local)  attemptShard : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2252] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2253] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2254] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2255] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2256] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2257] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2258] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2259] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2260] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2261] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2262] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2263] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2264] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2265] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2266] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2267] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2268] open  {rA} : CertiFri.P3.Digest
[2269] open  hkey : kA.preprocessedCommit = some #[rA]
[2270] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (CertiFri.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2271] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2272] open (local)  a : x = CertiFri.P3.Wire.encodeKey kA
[2273] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2274] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2275] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2276] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2277] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2278] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2279] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2280] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2281] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2282] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2283] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv vk) WO
[2284] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2285] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2286] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2287] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2288] open  {pre} : CertiFri.Stark.HidingPreset
[2289] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2290] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2291] open  hwO : keyO.key.wireOk = true
[2292] open  hrwO : keyO.randomizerWidth < 65536
[2293] open  hmlO : keyO.minLogDegree < 65536
[2294] open  hrootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2295] open  hkcO : Pf.zkKeyChecksSingleImported pre (CertiFri.P3.Wire.encodeZkKey keyO) TO false true = true
[2296] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2297] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2298] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[2299] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2300] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2301] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2302] open (local)  keyO : CertiFri.P3.Wire.Key
[2303] open (local)  sysO : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2304] open (local)  TO : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2305] open (local)  a : CertiFri.P3.Wire.decodeKey vkBytes = some keyO
[2306] open (local)  a : keyO.toSystem = some sysO
[2307] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2308] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2309] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2310] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2311] open  Vview : IxVM.Refinement.View
[2312] open  seeds : List Address
[2313] open  AxHolds : Address → Address → Prop
[2314] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2315] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2316] open  LiteralClassOf : Address → Address → Prop
[2317] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2318] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2319] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2320] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2321] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2322] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2323] open  shardCount : ℕ → ℕ
[2324] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2325] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2326] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2327] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2328] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some keyO
[2329] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2330] open  hTO : CertiFri.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2331] open  hRootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[2332] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2333] open  {rejectInactive} : Bool
[2334] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2335] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2336] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2337] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2338] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2339] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2340] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2341] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2342] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2343] open  {view} : IxVM.Refinement.View
[2344] open  {hashedBlobs} : List ByteArray
[2345] open  {refs} : List ByteArray
[2346] open  {b₀} : Address
[2347] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2348] open  {Dep} : Address → Address → Prop
[2349] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (CertiFri.P3.Wire.encodeKey kV) = Except.ok progA
[2350] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2351] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => CertiFri.Exec.Stark.SAttemptPrunedZk.preamble (CertiFri.P3.CompactZkTransfer.compactZkSingleOf (CertiFri.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2352] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2353] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2354] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2355] open (local)  i : Fin 0
[2356] open (local)  predKey : ByteArray
[2357] open (local)  hsz : predKey.size < 2 ^ 64
[2358] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2359] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2360] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2361] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2362] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2363] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2364] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2365] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2366] open (local)  cb : Fin (0 + 1) → ByteArray
[2367] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2368] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2369] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2370] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2371] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2372] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2373] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2374] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2375] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2376] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2377] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2378] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2379] open (local)  cb : Fin (7 + 1) → ByteArray
[2380] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2381] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2382] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2383] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2384] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2385] open  {m} : ℕ
[2386] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2387] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2388] open (local)  i : Fin m
[2389] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2390] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2391] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2392] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2393] open (local)  vkDig : Fin (m + 1) → ByteArray
[2394] open (local)  cb : Fin (m + 1) → ByteArray
[2395] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2396] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2397] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2398] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2399] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2400] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2401] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2402] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2403] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2404] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2405] open (local)  _hQA : (Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2406] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2407] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2408] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2409] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2410] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2411] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2412] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2413] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2414] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2415] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2416] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2417] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2418] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2419] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2420] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2421] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2422] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2423] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2424] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2425] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2426] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2427] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2428] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2429] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2430] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2431] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2432] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2433] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2434] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ CertiFri.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2435] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2436] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2437] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2438] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2439] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2440] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2441] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2442] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2443] open (local)  _hQV : (Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2444] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2445] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2446] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2447] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2448] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2449] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2450] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2451] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2452] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2453] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2454] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2455] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2456] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2457] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2458] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2459] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2460] open (local)  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2461] open (local)  {Nv} : ℕ
[2462] open (local)  _hQ : (Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2463] open (local)  _hNv : B.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2464] open (local)  attempt : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2465] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2466] open  {B} : CertiFri.Stark.BatchBounds
[2467] open (local)  _hQ : Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2468] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2469] open (local)  attemptB : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2470] open (local)  attemptA : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2471] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2472] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2473] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2474] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2475] open  {q} : ℕ
[2476] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2477] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2478] open  {δ} : ℝ
[2479] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2480] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (CertiFri.Oracle.OracleComp.run H G.keygen) p
[2481] open  {q'} : ℕ
[2482] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2483] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2484] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2485] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2486] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2487] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2488] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2489] open  {budget} : ℕ
[2490] open  {κ} : ℝ
[2491] open  {ε} : ℝ
[2492] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2493] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2494] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2495] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2496] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2497] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2498] open  cost : c.total q ≤ n
[2499] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2500] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2501] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2502] open  loss : δ + ε ≤ κ
[2503] open  vk₀ : CertiFri.P3.Wire.Key
[2504] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2505] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2506] open (local)  q' : ℕ
[2507] open (local)  δ : ℝ
[2508] open (local)  a : δ < 1
[2509] open  m : ℕ
[2510] open  hm2 : 2 ≤ m
[2511] open  hdvd : m ∣ 2 ^ 32
[2512] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2513] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2514] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2515] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2516] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2517] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2518] open  queries : n ^ 2 ≤ 2 ^ 125
[2519] open  err : δ < 1 / 512
[2520] open (local)  q : ℕ
[2521] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2522] open  V : Type u_1
[2523] open  {keyL} : CertiFri.P3.Wire.Key
[2524] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2525] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2526] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2527] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2528] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2529] open  fixed : cL.sys.FixedOk
[2530] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk cL.sys = true
[2531] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2532] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2533] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2534] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2535] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2536] open  cap : n ≤ 2 ^ 64
[2537] open  costL : cL.total Q ≤ n
[2538] open  costO : cO.total Q ≤ n
[2539] open  d : Ix.Cert.IxVMBridge.Digest8
[2540] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2541] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2542] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2543] open  queries : n ^ 2 ≤ 2 ^ 127
[2544] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2545] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2546] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2547] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2548] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2549] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2550] open  cap : n ^ 2 ≤ 2 ^ 123
[2551] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2552] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2553] open  queries : n ≤ 2 ^ 61
[2554] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2555] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2556] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2557] open  fixed : c.sys.FixedOk
[2558] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk c.sys = true
[2559] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2560] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2561] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2562] open  fit : c.Fits budget
[2563] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2564] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2565] open  cost : c.total budget ≤ n
[2566] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2567] open  err : κ < 1 / 512
[2568] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2569] open  cost : c.total Q ≤ n
[2570] open  {tot} : ℝ
[2571] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2572] open  hsys : key.toPinnedSystem = some c.sys
[2573] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2574] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2575] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2576] open  queries : n ≤ 2 ^ 60
[2577] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2578] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2579] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2580] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2581] open  PO : CertiFri.Stark.Profile
[2582] open  {kO} : CertiFri.P3.Wire.Key
[2583] open  {d₀O} : CertiFri.P3.Digest
[2584] open  hwO : kO.wireOk = true
[2585] open  hckO : kO.check = true
[2586] open  hksO : kO.toSystem = some sysO
[2587] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2588] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2589] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2590] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2591] open  hmO : outerProg.Matches prepO
[2592] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2593] open  hfindO : prepO.find? outerProg.entry = some selO
[2594] open  hresO : selO.resolved.name = outerProg.entry
[2595] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2596] open (local)  _hfslots : max 32 (CertiFri.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2597] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2598] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2599] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2600] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2601] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2602] open (local)  _hNvO : CertiFri.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2603] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2604] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2605] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2606] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2607] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2608] open  {kO} : CertiFri.P3.Wire.ZkKey
[2609] open  hwO : kO.key.wireOk = true
[2610] open  hrwO : kO.randomizerWidth < 65536
[2611] open  hmlO : kO.minLogDegree < 65536
[2612] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2613] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2614] open (local)  _hfslots : max 32 CertiFri.Stark.defaultTensorChallengeCap ≤ fslots
[2615] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2616] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2617] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2618] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2619] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2620] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2621] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2622] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2623] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2624] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2625] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2626] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2627] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2628] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2629] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2630] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2631] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2632] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2633] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2634] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2635] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2636] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2637] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2638] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2639] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2640] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2641] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2642] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2643] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2644] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2645] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2646] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2647] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2648] open  {PO} : CertiFri.Stark.Profile
[2649] open  preO : CertiFri.Stark.Preset
[2650] open  hpreO : preO = CertiFri.Stark.Preset.balanced ∨ preO = CertiFri.Stark.Preset.fast ∨ preO = CertiFri.Stark.Preset.ultraZk
[2651] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some kO
[2652] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2653] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2654] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2655] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2656] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2657] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2658] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2659] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2660] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2661] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2662] open  preO : CertiFri.Stark.HidingPreset
[2663] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some kO
[2664] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2665] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2666] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2667] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2668] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2669] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2670] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2671] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2672] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2673] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2674] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2675] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2676] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2677] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2678] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2679] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2680] open  hTF : CertiFri.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2681] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2682] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2683] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2684] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2685] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2686] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2687] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2688] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2689] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2690] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2691] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2692] open  {extNames} : Fin (m + 1) → String
[2693] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2694] open  {pres} : Fin (m + 1) → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2695] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2696] open  vkDig : Fin (m + 1) → ByteArray
[2697] open  cb : Fin (m + 1) → ByteArray
[2698] open  hvk0 : (vkDig 0).size = 32
[2699] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2700] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2701] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2702] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2703] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2704] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2705] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2706] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2707] open (local)  i : Fin (m + 1)
[2708] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (Address.blake3Pure (cb i)).hash
[2709] open (local)  a : cb = cb✝ i
[2710] open  {fuels} : Fin k → ℕ
[2711] open  {extNames} : Fin k → String
[2712] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2713] open  {pres} : Fin k → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2714] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2715] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2716] open  vkDig : Fin k → ByteArray
[2717] open  cb : Fin k → ByteArray
[2718] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2719] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2720] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2721] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2722] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2723] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2724] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (Address.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, CertiFri.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = CertiFri.Stark.Preset.balanced ∨ pre = CertiFri.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ CertiFri.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ CertiFri.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ CertiFri.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (CertiFri.P3.Wire.encodeMessages #[]) pb = true
[2725] open (local)  i : Fin k
[2726] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2727] open (local)  i : Fin 3
[2728] open (local)  i : Fin (3 + 1)
[2729] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2730] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2731] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2732] open (local)  hopOut : Fin (3 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2733] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2734] open (local)  a : Class (((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2735] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2736] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2737] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2738] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2739] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2740] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2741] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2742] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2743] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2744] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2745] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2746] open (local)  hopOut : Fin (m + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2747] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2748] open (local)  a : Class (((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2749] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2750] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2751] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2752] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2753] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2754] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2755] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2756] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2757] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2758] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2759] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2760] open  {TF} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2761] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2762] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2763] open  {JointFails} : ByteArray → (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2764] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2765] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2766] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2767] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2768] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2769] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2770] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2771] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2772] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2773] open (local)  pins : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2774] open (local)  vkDig : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2775] open (local)  cb : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2776] open (local)  rootSpec : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2777] open  {InnerFails} : (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2778] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2779] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2780] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2781] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2782] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2783] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2784] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2785] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2786] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2391
[2787] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[2788] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 36791858088640512
[2789] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2790] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2791] open (local)  a : rows.length ≤ 2 ^ 39
[2792] open  hsz : key.size < 2 ^ 64
[2793] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2794] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2795] open  key : ByteArray
[2796] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2797] open  hm : Refine.Outer.NarrowCW.Matches prep
[2798] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2799] open  hsrc : LO.base.source = prep.environment.source
[2800] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2801] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2802] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2803] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2804] open  {pre} : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2805] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2806] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2807] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2808] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2809] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2810] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2811] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2812] open (local)  i : Fin 8
[2813] open  {predKey} : ByteArray
[2814] open  hsz : predKey.size < 2 ^ 64
[2815] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2816] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2817] open  {T} : CertiFri.P3.FixedKeygen.FixedTrace CertiFri.P3.Goldilocks
[2818] open  hsrc : L.base.source = prep.environment.source
[2819] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2820] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2821] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2822] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2823] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2824] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2825] open  hname : R.name = sel.resolved.name
[2826] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2827] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2828] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2829] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2830] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2831] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2832] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2833] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2834] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2835] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2836] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2837] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2838] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2839] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2840] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2841] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2842] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2843] open  h64 : Refine.Lenient.SampleBound 64 calls
[2844] open  cb₀ : ByteArray
[2845] open  hcb₀ : cb₀.size < 2 ^ 35
[2846] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb₀) = b
[2847] open (local)  a : cb = cb₀
[2848] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2849] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2850] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2851] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2852] open  vkDig₀ : ByteArray
[2853] open  hvk32 : vkDig₀.size = 32
[2854] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig
[2855] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
[2856] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2857] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2858] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2859] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2860] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2861] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2862] open  {x} : MultiStark.F
[2863] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2864] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2865] open (local)  a : ZMod.val x = 0
[2866] open  {ms} : StarkWire.BatchMessageList
[2867] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2868] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2869] open  {ws} : StarkWire.NatList
[2870] open  {wv} : Aiur.SourceValue MultiStark.F
[2871] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2872] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2873] open  weights : Refine.RepNatList h ws wv
[2874] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2875] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2876] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2877] open  {name} : String
[2878] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2879] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2880] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2881] open  hk : CertiFri.P3.Wire.decodeKey kb = some k
[2882] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2883] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2884] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2885] open  {kb'} : ByteArray
[2886] open  {cb'} : ByteArray
[2887] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2888] open  changed : CertiFri.P3.Wire.decodeClaims cb ≠ CertiFri.P3.Wire.decodeClaims cb'
[2889] open  {r0} : ℕ
[2890] open  {r1} : ℕ
[2891] open  {r2} : ℕ
[2892] open  {r3} : ℕ
[2893] open  {r4} : ℕ
[2894] open  {r5} : ℕ
[2895] open  {r6} : ℕ
[2896] open  {r7} : ℕ
[2897] open  {s0} : ℕ
[2898] open  {s1} : ℕ
[2899] open  {s2} : ℕ
[2900] open  {s3} : ℕ
[2901] open  {s4} : ℕ
[2902] open  {s5} : ℕ
[2903] open  {s6} : ℕ
[2904] open  {s7} : ℕ
[2905] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2906] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2907] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2908] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2909] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2910] open (local)  a : CertiFri.P3.Wire.PinnedBatch
[2911] open (local)  S : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2912] open (local)  a : CertiFri.P3.Wire.decodeBatchPinned pb = some a
[2913] open (local)  a : k.toPinnedSystem = some S
[2914] open  {dV} : StarkWire.Digest32Words
[2915] open  {dA} : StarkWire.Digest32Words
[2916] open  {len} : ℕ
[2917] open  {rowsK} : ℕ
[2918] open  {rowsP} : ℕ
[2919] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2920] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2921] open  hkb : kb.size ≤ 8 * rowsK + 7
[2922] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2923] open  hpb : pb.size ≤ 8 * rowsP + 7
[2924] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2925] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2926] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2927] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2928] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
