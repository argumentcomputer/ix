# Claim binder inventory

511 theorems, 44850 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked` — 1–31
* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked` — 1–8, 32–34, 10–12, 35–37, 15–16, 38, 18–19, 39–41, 21–30, 42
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
* `Refine.Aggr.FixedAllowed.entry_blob` — 1001–1016, 942, 1017–1041
* `Refine.Aggr.FixedBatch.body` — 988, 1042–1044, 942, 1045, 997, 1046–1054, 1053, 1055, 1053, 1056, 1053, 1057, 1053, 1058, 1053, 1059, 1053, 1060, 1053, 1061
* `Refine.Aggr.FixedBatch.calculations` — 988, 940, 1042, 942, 996–997, 1062–1063
* `Refine.Aggr.FixedBatch.canonical` — 940, 1064, 1042, 1065–1068
* `Refine.Aggr.FixedBatch.canonical_size` — 1069, 1042, 1070
* `Refine.Aggr.FixedBatch.entry` — 988, 1071, 941, 1064, 942, 1045, 997, 1046–1047, 1072, 947–950, 949, 951–955, 952–957, 954, 958, 954, 958–960, 949, 961–963, 949, 964–966, 954, 967–971, 952, 972, 954–955, 973–978, 962, 979, 973, 980, 962, 981–983, 977, 984, 962, 979, 982, 985, 977, 984, 962, 979, 982, 986, 977, 984, 962, 979, 982, 987, 977, 984, 962, 979, 1073–1075, 1053, 1076–1078, 1053, 1079
* `Refine.Aggr.FixedBatch.extract` — 988, 940, 1080, 54, 1081, 1071, 1082, 1002, 1083–1084, 942, 1045, 997, 1085–1089, 1053–1054, 1053, 1055, 1053, 1056, 1053, 1057, 1053, 1058, 1053, 1059, 1053, 1060, 1053, 1061, 1053, 1076, 1073–1075, 1090–1092, 1053, 1079, 1093–1097
* `Refine.Aggr.FixedBatch.pinned` — 940, 1064, 1042, 989, 1065–1068, 1098–1101
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 940, 989, 1102
* `Refine.Aggr.FixedBinding.bridge` — 988, 1071, 1082, 1001–1002, 1083, 941–942, 996–997, 1103–1107, 1089, 1053, 1108
* `Refine.Aggr.FixedBinding.catalog` — 988, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1106, 1110, 1089, 1053, 1111, 1053, 1112
* `Refine.Aggr.FixedBinding.cross` — 988, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1106, 1113, 1089, 1053, 1111, 1053, 1112
* `Refine.Aggr.FixedBinding.discharge` — 988, 1114, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1106, 1115, 1089, 1053, 1111, 1053, 1112
* `Refine.Aggr.FixedBinding.dynamic` — 988, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1106, 1116, 1089, 1053, 1117, 1053, 1108, 1053, 1108
* `Refine.Aggr.FixedBinding.eval` — 988, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1106, 1118, 1089, 1053, 1111, 1053, 1112
* `Refine.Aggr.FixedBudget.extract` — 988, 940, 989, 1080, 54, 1081, 1071, 1082, 1002, 1083–1084, 942, 1045, 997, 1119–1120, 1098, 1100, 1086–1089, 1053–1054, 1053, 1055, 1053, 1056, 1053, 1057, 1053, 1058, 1053, 1059, 1053, 1060, 1053, 1061, 1053, 1076, 1073–1075, 1121, 1097
* `Refine.Aggr.FixedBudget.result` — 988, 940, 989, 1042, 942, 996, 1122, 997, 1123–1124, 1120, 1098, 1125, 1050, 1126–1128
* `Refine.Aggr.FixedChallenge.transcript` — 940, 1064, 989, 1042, 988, 1129, 1120, 1098, 1066, 1130, 1067, 1126, 1131–1134, 942, 996, 1122, 1135–1143, 1127, 1144–1146
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1147–1152, 45, 1153–1156, 61, 1157–1163
* `Refine.Aggr.FixedChildBridge.of_leaf` — 940, 1164–1166, 47–48, 1167, 841, 1168–1172, 1097, 1173
* `Refine.Aggr.FixedChildBridge.of_recursive` — 940, 45, 1164–1166, 47–48, 1174–1175, 1168, 61, 1176–1184
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1147–1152, 1175, 45, 1165–1166, 1155–1156, 1185–1188
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 319, 1064, 1069, 1189–1192
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 319, 1064, 1069, 1189–1191, 1193
* `Refine.Aggr.FixedClaims.leaf` — 942, 1194–1195, 1045, 997, 1196, 941, 1197, 988, 54, 1064, 1084, 1198–1203, 1087, 1204–1212
* `Refine.Aggr.FixedClaims.recursive` — 942, 1194–1195, 1045, 997, 1196, 941, 1197, 988, 1164–1165, 1071, 1082, 1213, 1081, 1214–1215, 1084, 1216–1217, 1198–1199, 1218–1221, 1200–1201, 1222–1223, 1202, 1047, 1203, 1224–1229, 1209, 1230–1237, 1096, 1238–1239
* `Refine.Aggr.FixedComp.result` — 988, 1240–1241, 942, 1045, 997, 1242–1263, 941, 1264–1267
* `Refine.Aggr.FixedDispatch.leaf` — 988, 1071, 1081, 942, 1045, 997, 54, 1082, 1002, 1083–1084, 1268–1269, 1203, 1087–1088, 1270, 1053, 1271, 1073–1075, 1053, 1079
* `Refine.Aggr.FixedDispatch.recursive` — 988, 1164–1165, 1071, 1082, 1081, 1084, 942, 1045, 997, 1268, 1047, 1203, 1224–1226, 1272–1274, 1096, 1238–1239
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275, 1166, 997, 1276–1277, 1053, 1117, 1053, 1108
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 988, 940, 45, 1164–1166, 997, 47–48, 1174, 1167, 1175, 841, 1168, 61, 1169, 1176, 1170, 1177–1178, 1171, 1179–1180, 1278–1279, 1182, 1097, 1173, 1183–1184
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 988, 1166, 997, 1280–1282, 1053, 1117, 1053, 1108, 1283–1284
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1285–1287
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275, 1166, 1288, 1276, 1289–1291
* `Refine.Aggr.FixedEntry.result` — 988, 1083, 1109, 941–942, 996–997, 1292–1293, 1053, 1108
* `Refine.Aggr.FixedEval.result` — 988, 1294–1295, 1247, 1296–1300, 941–942, 1045, 997, 1301–1304
* `Refine.Aggr.FixedExecution.calls` — 988, 940, 1064, 989, 1042, 997, 1305, 1120, 1098, 1306, 1126, 1089, 1307–1308
* `Refine.Aggr.FixedExecution.extract` — 988, 940, 989, 1080, 54, 1081, 1071, 1082, 1002, 1083–1084, 942, 1045, 997, 1305, 1120, 1098, 1100, 1086–1089, 1053–1054, 1053, 1055, 1053, 1056, 1053, 1057, 1053, 1058, 1053, 1059, 1053, 1060, 1053, 1061, 1053, 1076, 1073–1075, 1309–1310, 1097
* `Refine.Aggr.FixedFingerprint.result` — 988, 1295, 1247, 1296, 1311, 1294, 672, 1312–1316, 941–942, 996–997, 1317–1320, 1303, 1321–1324
* `Refine.Aggr.FixedInputs.pull` — 988–989, 1294, 1325, 942, 996, 1084, 997, 1326–1330
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 988, 942, 1045, 1141, 1197, 941, 1331–1335
* `Refine.Aggr.FixedLimbs.result` — 988, 1336, 942, 996, 1084, 997, 1337–1338
* `Refine.Aggr.FixedLoader.load_sys_one` — 1071, 1082, 941–942, 1045, 997, 1339–1341, 1270
* `Refine.Aggr.FixedLogup.result` — 988, 1294, 1311, 672, 1342–1343, 1295, 1247, 1252, 1344–1345, 1313, 942, 1254–1263, 1346, 1298, 1347, 1264, 1348–1362, 941, 1045, 997, 1363–1370
* `Refine.Aggr.FixedLookup.lookup` — 988–989, 1294, 1325, 942, 996, 1084, 997, 1371, 1328–1329, 1372
* `Refine.Aggr.FixedMaps.circuit` — 988, 942, 996, 1084, 997, 1325, 989, 1373–1375
* `Refine.Aggr.FixedMeta.read` — 988–990, 1325, 1242, 942, 996–997, 1084, 1376–1388, 1375, 1389–1399
* `Refine.Aggr.FixedNode.circuit` — 988–990, 1325, 1242, 942, 996, 1084, 997, 1400, 1388, 1375
* `Refine.Aggr.FixedNode.reads` — 988–989, 1294–1295, 1401–1402, 1325, 942, 996, 1084, 997, 1403–1404
* `Refine.Aggr.FixedOodLoop.result` — 988–989, 1405–1417, 1250, 1248–1249, 1252, 1418–1419, 1256, 1262, 1420–1429, 941–942, 1045, 1141, 1430–1446
* `Refine.Aggr.FixedPair.pair` — 988, 1447–1448, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1449–1450, 1089, 1053, 1111, 1053, 1112
* `Refine.Aggr.FixedPair.structural` — 988, 1447–1448, 1071, 1082, 1001–1002, 1083, 1109, 941–942, 996–997, 1449, 1451, 1089, 1053, 1111, 1053, 1112
* `Refine.Aggr.FixedPair.wrap` — 988, 1114, 1071, 1082, 1001–1002, 1083, 941–942, 996–997, 1452, 1449, 1453, 1053, 1108, 1284, 1454–1456
* `Refine.Aggr.FixedParent.child` — 988, 940, 989, 1164–1165, 1071, 1082, 1081, 1084, 942, 996–997, 1457, 1120, 1098, 1100, 1458, 1224, 1459–1463, 1089, 1307
* `Refine.Aggr.FixedParent.covered_miss_le` — 121, 1464, 26, 1465
* `Refine.Aggr.FixedParent.extract` — 988, 940, 989, 1165–1166, 942, 996–997, 941, 1466, 1457, 1120, 1098, 1100, 1461, 1467–1468, 1089, 1307, 1053, 1108, 1469–1472
* `Refine.Aggr.FixedParent.of_replay` — 988, 940, 989, 1165–1166, 942, 996, 941, 997, 1473–1474, 1053, 1108, 1469–1472
* `Refine.Aggr.FixedPinLoop.result` — 988, 990–991, 1475–1476, 1122, 1477, 941–942, 996–997, 1478–1483
* `Refine.Aggr.FixedPinRows.result` — 988–991, 1484, 992, 1485, 993, 1136, 942, 996–997, 1486–1489
* `Refine.Aggr.FixedPolicy.extract` — 988, 940, 989, 1080, 54, 1081, 1071, 1082, 1002, 1083–1084, 942, 1045, 997, 1490, 1120, 1098, 1100, 1086–1089, 1053–1054, 1053, 1055, 1053, 1056, 1053, 1057, 1053, 1058, 1053, 1059, 1053, 1060, 1053, 1061, 1053, 1076, 1073–1075, 1091, 1491, 1097
* `Refine.Aggr.FixedPolicy.tableFacts` — 988–989, 997, 1042, 942, 996, 940, 1492, 1047, 1065, 1098, 1493, 1062
* `Refine.Aggr.FixedPolicy.widths` — 988–989, 997, 1042, 942, 996, 1494, 1050, 1062, 1495
* `Refine.Aggr.FixedPrep.merkle` — 988, 942, 996, 1197, 997, 1496–1498
* `Refine.Aggr.FixedPrep.result` — 988, 942, 996, 1197, 997, 1496–1498
* `Refine.Aggr.FixedRangeEntry.child` — 988, 1164–1165, 942, 996, 941, 997, 1071, 1082, 1081, 1499, 1224–1226, 1500, 1273–1274, 1053, 1108, 1096, 1238–1239
* `Refine.Aggr.FixedRangeEntry.join` — 988, 1164–1165, 942, 996, 941, 1109, 997, 1071, 1082, 1499, 1224–1226, 1501, 1273–1274, 1053, 1502, 1053, 1503, 1053, 1108, 1096, 1238–1239, 1053, 1108, 1096, 1238–1239, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108
* `Refine.Aggr.FixedRangeEntry.leaf` — 988, 942, 996, 941, 1109, 997, 1504, 1332, 1071, 1082, 1499, 1505–1507, 1273, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108
* `Refine.Aggr.FixedRangeEntry.output` — 988, 942, 996, 941, 1109, 997, 1499, 1508, 1089
* `Refine.Aggr.FixedRangeEntry.root` — 988, 1164–1165, 942, 996, 941, 1109, 997, 1332, 1071, 1082, 1499, 1505, 1458, 1224–1226, 1509, 1273–1274, 1053, 1502, 1053, 1108, 1096, 1238–1239, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108, 1053, 1108
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 121, 1464, 26, 1465
* `Refine.Aggr.FixedRangeExecution.extract` — 988, 940, 989, 1165–1166, 942, 996, 941, 997, 1510, 1473, 1307, 1053, 1108, 1469–1472
* `Refine.Aggr.FixedRangeExecution.of_replay` — 988, 940, 989, 1165–1166, 942, 996, 941, 997, 1510, 1473–1474, 1053, 1108, 1469–1472
* `Refine.Aggr.FixedRangeLeaf.verify` — 988, 940, 989, 997, 996, 1511–1513, 1199, 1514, 1122, 1135, 1477, 1137–1140, 1515–1516, 1120, 1098, 1517–1524, 1089, 1307, 1525–1527, 1053, 1108, 1053, 1108
* `Refine.Aggr.FixedRangeTree.join` — 940, 989, 1164–1166, 1528–1531, 1529–1539
* `Refine.Aggr.FixedRangeTree.leaf` — 940, 989, 1164–1166, 1540
* `Refine.Aggr.FixedRangeTree.reconstruct` — 940, 989, 1164–1165, 1511, 1541–1550, 1525–1526
* `Refine.Aggr.FixedRangeTree.result` — 940, 989, 1164–1166, 1120, 1098, 1066, 1100, 1551, 1529–1531, 1552–1555, 1182, 1097
* `Refine.Aggr.FixedRecursive.extract_lenient` — 988, 1071, 1082, 1213, 1081, 941, 1339, 942, 1216, 1045, 1220–1221, 1556, 1047, 1340, 1227, 1557, 1235–1236, 1558–1559, 947–950, 949, 951–955, 952–957, 954, 958, 954, 958–960, 949, 961–963, 949, 964–966, 954, 967–971, 952, 972, 954–955, 973–978, 962, 979, 973, 980, 962, 981–983, 977, 984, 962, 979, 982, 985, 977, 984, 962, 979, 982, 986, 977, 984, 962, 979, 982, 987, 977, 984, 962, 979
* `Refine.Aggr.FixedRecursive.extract_pinned` — 988, 1071, 1082, 1213, 1081, 941, 1339, 942, 1216, 1045, 1220–1221, 1556, 1047, 1340, 1227, 1557, 1235–1237, 1558–1559, 1239, 1096, 1238
* `Refine.Aggr.FixedRecursive.result` — 988, 1071, 1082, 1213, 1081, 941–942, 1216, 1045, 1220–1221, 1556, 1164–1165, 1047, 1224, 1227, 1557, 1235–1237, 1558–1562, 1096, 1238–1239
* `Refine.Aggr.FixedRomPull.result` — 988–989, 1294, 1325, 942, 996, 1084, 997, 1563–1568
* `Refine.Aggr.FixedRoots.facts` — 988–989, 1325, 990, 1242–1243, 1569, 1388, 1570
* `Refine.Aggr.FixedRoots.result` — 988, 1294, 1311, 672, 1295, 1571, 1247, 1296, 1353, 1252, 1420, 1428, 941–942, 996–997, 1572–1573, 1347, 1574–1577, 1303, 1578
* `Refine.Aggr.FixedSamples.bound` — 997, 1579–1582, 941–942, 1045, 1583–1586
* `Refine.Aggr.FixedSamples.covered_failure_le` — 121, 1464, 26, 1465
* `Refine.Aggr.FixedSamples.failure` — 997, 1587, 1075, 1588–1589, 1075, 1590
* `Refine.Aggr.FixedSamples.twoRejected` — 1155, 997, 1591, 1587
* `Refine.Aggr.FixedShard.result` — 672, 988–989, 1405, 1592–1595, 1248–1249, 1596, 1485, 1122, 1597–1601, 1136, 941–942, 1045, 997, 1602–1622
* `Refine.Aggr.FixedShardLoop.shards` — 988, 940, 1064, 1042, 997, 1623, 1306, 1308, 942, 996, 1122, 1477, 1136, 1140, 1137–1139, 1624, 1084, 1141, 1625–1634
* `Refine.Aggr.FixedSplit.result` — 988–990, 1635, 1409, 991, 1485, 942, 996, 994–995, 1477, 1600, 1135, 997, 1636–1642
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 988, 940, 45, 989, 1175, 841, 1275, 1643
* `Refine.Aggr.FixedTraversal.extract_range` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275–1276, 1644–1646, 1166, 1647–1649, 1182, 1650–1655
* `Refine.Aggr.FixedTraversal.extract_tree` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275–1276, 1644–1646, 1166, 1656, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1664–1666
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1667
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 988, 940, 989, 1175, 1668–1672
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1664, 1673–1676, 1053, 1108, 1677, 1525–1526, 1529–1531, 1529–1531, 1678–1683
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275–1276, 1644–1645, 1166, 1684–1685, 1648–1649, 1182, 1097, 1686, 1652–1655
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1664, 1673–1675, 1687–1689, 1053, 1108, 1677
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 940, 47–48, 841, 1166, 1156, 1161
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275–1276, 1644–1646, 1511, 1690–1691
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1664, 1673, 1692–1693
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1664, 1673, 1694
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1175, 1165–1166, 1156, 1695
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1175, 841, 1696, 1165–1166, 1156, 1697
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 988, 940, 45, 989, 1175, 1275, 1644–1646, 1166, 1664, 1673, 1698
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 988, 940, 45, 989, 47–48, 1174, 1167, 1175, 841, 1275–1276, 1644–1645, 1699–1701, 1182
* `Refine.Aggr.FixedVerifiedNode.extract` — 1702, 940, 989, 54, 47–48, 52–53, 50–51, 1147–1152, 1155, 45, 1646, 1703–1706, 1510, 1457, 1120, 1098, 1100, 1707–1708, 609, 1709, 611–613, 1710–1712, 178, 1713–1714, 1053, 1108, 1469–1472
* `Refine.Aggr.FixedVerifier.acceptance` — 988, 940, 1064, 989, 1042, 997, 942, 996, 1305, 1120, 1098, 1100, 1306, 1126, 1089, 1062, 1715, 1307–1308, 1097
* `Refine.Aggr.FixedVerifier.extract` — 988, 940, 989, 1080, 54, 1081, 1071, 1082, 1002, 1083–1084, 942, 1045, 997, 1457, 1120, 1098, 1100, 1086–1089, 1053–1054, 1053, 1055, 1053, 1056, 1053, 1057, 1053, 1058, 1053, 1059, 1053, 1060, 1053, 1061, 1053, 1076, 1073–1075, 1309, 1097
* `Refine.Aggr.FixedVerifier.gates` — 988, 940, 989, 1080, 54, 1081, 1071, 1082, 1002, 1083–1084, 942, 1045, 997, 1457, 1120, 1098, 1100, 1086–1089, 1274, 1716, 233, 1717–1719, 1097, 1720
* `Refine.Aggr.FixedVerifier.ood` — 988–989, 1405, 1721, 1409–1417, 1250, 1248–1249, 1252, 1418–1419, 1256, 1262, 1420–1429, 941–942, 1045, 1141, 1430–1446
* `Refine.Aggr.FixedVerifier.output` — 940, 1064, 1042, 54, 1556, 1084, 1306, 1722–1725
* `Refine.Aggr.FixedVerifier.shards` — 988, 940, 1064, 989, 1042, 997, 942, 996, 1726–1727, 1120, 1098, 1306, 1126, 1089, 1307, 1062, 1728, 1592, 1325, 1594, 1485, 1122, 1477, 1598, 1601, 1599–1600, 1136, 941–942, 996, 1141, 1729, 1625, 1730–1740, 1488, 1741
* `Refine.Aggr.FixedWeights.weights` — 988–989, 997, 942, 1045, 1084, 1742–1746
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1754–1755, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1754–1755, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1754–1755, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 399, 361, 339, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1756–1757, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1754–1755, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1754–1755, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1754–1755, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 399, 361, 339, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 262–263, 793–796, 1756–1757, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 399, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 847, 1759–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1175, 841, 1646, 1165, 1778, 1645, 43–44, 1168, 1779–1787
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1175, 841, 1646, 1788, 1645, 43–44, 1789–1791, 1782–1787
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1175, 841, 1792, 1646, 1788, 1645, 43–44, 1793–1794, 1791, 1795
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1175, 841, 1646, 1155, 1645, 1796–1802, 1168, 1803, 1779, 1804–1808, 1805–1807, 1809, 1783–1787, 1783–1787, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 399, 385, 101–102, 1878, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1861, 1864, 1879, 1865–1868, 1182, 1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1864, 1879, 1865–1868, 1182, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 399, 385, 101–102, 1878, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1861, 1864, 1879, 1865–1868, 1182, 1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1864, 1879, 1865–1868, 1182, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 399, 385, 101–102, 1880, 104, 1881, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1858–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 399, 385, 1882–1888, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1858–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 399, 385, 1882–1888, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1858–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 399, 385, 1882–1888, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1858–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 399, 361, 339, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810, 1889, 479, 486–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 399, 361, 339, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810, 1889, 479, 486–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314–315, 491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 399, 385, 101–102, 1880, 104, 1881, 49, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 71–77, 1890, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1880, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1897, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 123, 101–102, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 399, 385, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1898, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 399, 385, 1882–1888, 49, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 71–77, 1890, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 1882–1888, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 399, 385, 101–102, 1880, 104, 1881, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1880, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 123, 101–102, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 399, 385, 101–102, 1898, 104, 1899, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1898, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 399, 385, 1882–1888, 45, 47, 50, 52, 61–63, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 1882–1888, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1646, 1902, 1165, 1189, 1903–1909
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1646, 1910
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1646, 47–48, 52–53, 50–51, 1147–1152, 1155, 45, 1703–1705, 1911
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1646, 43–44, 1165–1166, 1912–1917
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1646, 47–48, 52–53, 50–51, 1147–1152, 1155, 45, 43–44, 1703–1705, 1918–1920, 1911, 1921–1923, 1917
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1147–1150, 45, 43–44, 1924–1925, 1703–1705, 1918–1920, 1926–1927, 1927–1929, 1921–1923, 1917, 1930–1931, 87, 1932–1933, 1783–1787
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1165–1166, 1912
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1175, 841, 1165–1166, 43–44, 1934, 1155, 1935, 1645, 1936–1939, 1783–1787
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1175, 43–44, 385, 55, 1940–1941, 846, 849, 892, 847, 1942–1943, 841, 46, 48, 53, 1845–1848, 1944, 1893, 66, 64, 1852, 1894–1895, 510, 1945–1955, 26, 1956–1961, 88–90, 1872, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1646, 1165–1166, 1912
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1646, 1962, 47–48, 1963–1969, 1155, 1970–1974
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1646, 1962, 47–48, 1963, 1970–1971
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 6, 71–77, 1991, 79, 1992, 81, 1993–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 399, 385, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 6, 96, 72–77, 2004, 79, 1992, 81, 1993–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 71–77, 1991, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 96, 72–77, 2004, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1991, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 2004, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2028, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 2029–2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 71–77, 1991, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2028, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 2029–2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 96, 72–77, 2004, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2028, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 2038–2039, 2029–2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2040–2041, 71–77, 1991, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 399, 385, 2028, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2038–2039, 2029–2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2034, 609, 2035, 611–613, 2036–2037, 2040–2041, 96, 72–77, 2004, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 510, 1954, 2049, 1946, 2050–2052, 1955, 26, 1956, 2053
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 121, 1464, 26, 1465
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 121, 1464, 26, 1465
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 121, 1464, 26, 1465
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1155, 1542, 2054–2056
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 988, 940, 45, 989, 47–48, 53, 1174, 1167, 1175, 841, 1275, 385, 1276, 55, 1940–1941, 846, 849, 892, 847, 1942–1943, 1845–1848, 1944, 1893, 66, 1852, 1894, 2057, 1644–1646, 1166, 1656, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058–2059, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 988, 940, 45, 989, 47–48, 53, 1174, 1167, 1175, 841, 1275, 385, 1276, 55, 1940–1941, 846, 849, 892, 847, 1942–1943, 1845–1848, 1944, 1893, 66, 1852, 1894, 2057, 1797, 1801, 2060, 1064, 2061–2063, 1644–1645, 1166, 2064, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058–2059, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 2065–2066
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 940, 47–48, 53, 841, 385, 55, 1940–1941, 846, 849, 892, 847, 1942–1943, 1845–1848, 1944, 1893, 66, 1169, 1852, 1894, 2057, 2067–2071, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810, 2072, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1834, 2073, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 2074, 1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 2074, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 988, 940, 45, 989, 47–48, 52–53, 50–51, 1147–1150, 1174, 1167, 1175, 841, 1275, 1924–1925, 1276, 62–63, 2075, 1926–1927, 2076, 1927, 2077–2081, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 940, 1064, 1069, 54, 1716, 233, 1717–1718, 1065, 2082, 1722, 1719–1720
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 881, 805–828, 830–833, 883–884, 834, 2121–2126, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 101–102, 1880, 104, 2132–2163
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 101–102, 1880, 104, 2132–2162, 2164
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 123, 101–102, 1897, 2133–2162, 2165
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 101–102, 1898, 104, 2166, 2133–2162, 2167
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 2133–2150, 2168, 2151, 2169, 2153–2159, 2170, 2161–2162, 2171–2172
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2122, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 2133–2137, 2182, 2139–2141, 2183–2185, 2145–2146, 2148, 2186–2188, 2156, 2189–2192
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 2123, 2122, 2126, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 101–102, 1880, 104, 2132–2137, 2193, 2139–2141, 2194–2196, 2145–2146, 2149, 2148, 2186, 2197–2199, 2157, 2156, 2189, 2200–2203
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 2123, 2122, 2126, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 123, 101–102, 1897, 2133–2137, 2193, 2139–2141, 2194–2196, 2145–2146, 2149, 2148, 2186, 2197–2199, 2157, 2156, 2189, 2200–2202, 2204
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 2123, 2122, 2126, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 101–102, 1898, 104, 2166, 2133–2137, 2193, 2139–2141, 2194–2196, 2145–2146, 2149, 2148, 2186, 2197–2199, 2157, 2156, 2189, 2200–2202, 2205
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 2123, 2122, 2126, 2125, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2168, 2209–2211, 2157, 2156, 2158, 2212–2216
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 399, 385, 882, 2083–2100, 2217–2218, 2103–2109, 2219–2220, 846, 849, 2221, 847, 2222, 850–851, 53, 852–856, 2223–2224, 860–862, 864–865, 2225–2229, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 2123, 2122, 2126, 2125, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2168, 2209–2211, 2157, 2156, 2158, 2212–2216
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2122, 2125, 2133–2137, 2230, 2139–2141, 2231–2233, 2145–2146, 2148, 2168, 2234, 2156, 2235–2237
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2122, 2125, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242–2243, 2158, 2156, 2244–2247
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 399, 361, 339, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2248, 896, 190, 278, 189, 2249, 793, 897–899, 2250–2251, 6, 79, 216, 81, 224, 800
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1796–1797, 47–48, 1175, 841, 1798–1801, 1645, 1155, 2252–2254, 1064, 2062, 2255–2256, 1783–1787, 1783–1787, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 2257, 2066
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1175, 841, 1165–1166, 1912, 2258–2259
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1175, 2260, 1919–1920, 1646, 2261–2263
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 385, 206, 273–274, 1980, 276, 1981–1990, 43–44, 47, 1175, 55, 1940–1941, 846, 849, 892, 847, 1942–1943, 841, 46, 48, 53, 1845–1848, 1944, 1893, 66, 64, 1852, 1894–1895, 2264–2266, 77, 2267, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 385, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 43–44, 47, 1175, 55, 1940–1941, 846, 849, 892, 847, 1942–1943, 841, 46, 48, 53, 1845–1848, 1944, 1893, 66, 64, 1852, 1894–1895, 2264–2266, 77, 2267, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 239, 2281, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 1869, 74–77, 2282, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 1869, 74–77, 2282, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2284–2285, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 239, 2286, 241, 2287–2289, 242, 2290–2293, 1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 239, 2281, 241, 2287–2289, 242, 2290–2292, 2294, 1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 399, 385, 2295–2296, 1884–1886, 2297, 1888, 2298–2311, 102, 206, 273–274, 1980, 276, 1981–1990, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1858–1862, 2312, 1864–1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862, 2312, 1864–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 206, 273–274, 1980, 276, 1981–1990, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1980, 276, 1981–1990, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1880, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 273–274, 1980, 276, 1981–1990, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1980, 276, 1981–1990, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 1882–1888, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 206, 273–274, 1980, 276, 1981–1990, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1980, 276, 1981–1990, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1880, 96, 72–77, 1901, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 273–274, 1980, 276, 1981–1990, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 273–274, 1980, 276, 1981–1990, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 1882–1888, 96, 72–77, 1901, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 399, 385, 101–102, 206, 273–274, 1980, 276, 1981–1990, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273–274, 1980, 276, 1981–1990, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1858–1869, 74–77, 1870, 1877, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1880, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 1882–1888, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 101–102, 1880, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 399, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 1882–1888, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 399, 385, 101–102, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273–276, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 273–276, 2005, 1981–1983, 2007, 2317, 2313, 1986, 2314–2316, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1717, 2318, 206, 273–274, 2319, 276, 2005, 1981–1983, 2128, 2008–2014, 2313, 1986, 2320, 2315–2316, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2005, 208–210, 1981–1983, 2128, 2321–2323, 2313, 1986, 2324, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2007, 2317, 2015–2017, 1986, 2018–2019, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2128, 2008–2014, 2021, 2016–2017, 1986, 2018–2019, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2128, 2321, 2021, 2016–2017, 1986, 2018–2019, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 273–274, 1980, 276, 1981–1990, 101–102, 1880, 104, 1881, 49, 57, 2325, 71–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 273–274, 1980, 276, 1981–1990, 2327–2333, 49, 57, 2325, 71–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 399, 385, 206, 273–274, 1980, 276, 1981–1990, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 48, 53, 1849–1851, 66, 1853, 1875–1876, 49, 2334, 2325, 71–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 273–274, 1980, 276, 1981–1990, 101–102, 1880, 104, 1881, 2335, 96, 72–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 273–274, 1980, 276, 1981–1990, 2327–2333, 2335, 96, 72–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 399, 385, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 48, 53, 1849–1851, 66, 1853, 1875–1876, 49, 2334, 2325, 71–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 399, 385, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 47, 2335, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 48, 53, 1849–1851, 66, 1853, 1875–1876, 96, 72–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 101–102, 1880, 104, 1881, 49, 57, 2325, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 2327–2333, 49, 57, 2325, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 101–102, 1880, 104, 1881, 2335, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 2327–2333, 2335, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 101–102, 1880, 104, 1881, 49, 57, 2325, 2337–2340, 2340–2343, 2340–2342, 2344, 71–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 101–102, 1898, 104, 1899, 49, 57, 2325, 2337–2340, 2340–2343, 2340–2342, 2344, 71–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 2327–2333, 49, 57, 2325, 2337–2340, 2340–2343, 2340–2342, 2344, 71–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 101–102, 1880, 104, 1881, 2335, 2337–2340, 2340–2343, 2340–2342, 2344, 96, 72–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 2327–2333, 2335, 2337–2340, 2340–2343, 2340–2342, 2344, 96, 72–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 48, 53, 1849–1851, 66, 1853, 1875–1876, 49, 2334, 2325, 2357–2358, 2339, 2040, 2040, 2341–2343, 2040, 2341–2342, 2344, 71–73, 2359–2361, 77, 2362, 79, 216, 81, 1994, 224, 2268, 226, 2349, 2363–2365, 87–88, 2366, 90, 2367, 88, 2366, 92–93, 2367, 88, 2366, 2368–2369
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 48, 53, 1849–1851, 66, 1853, 1875–1876, 101–102, 1898, 104, 1899, 49, 2334, 2325, 2370–2372, 2339, 2373, 2373, 2341–2343, 2373, 2341–2342, 2344, 71–73, 2374–2376, 77, 2377, 79, 216, 81, 1994, 224, 2268, 226, 2349, 2378–2380, 87–88, 2381, 90, 2382, 88, 2381, 92–93, 2382, 88, 2381, 2383–2384
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 399, 385, 47, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 48, 53, 1849–1851, 66, 1853, 1875–1876, 2327–2333, 49, 2334, 2325, 2370–2372, 2339, 2373, 2373, 2341–2343, 2373, 2341–2342, 2344, 71–73, 2374–2376, 77, 2377, 79, 216, 81, 1994, 224, 2268, 226, 2349, 2378–2380, 87–88, 2381, 90, 2382, 88, 2381, 92–93, 2382, 88, 2381, 2383–2384
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 881, 805–828, 830–833, 883–884, 834, 101–102, 1880, 104, 2132–2137, 2385, 2139–2141, 2386, 2207, 2387, 2145–2149, 2388–2390, 2155–2157, 2391–2394
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 881, 805–828, 830–833, 883–884, 834, 123, 101–102, 1897, 2133–2137, 2385, 2139–2141, 2386, 2207, 2387, 2145–2149, 2388–2390, 2155–2157, 2391–2393, 2395
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 881, 805–828, 830–833, 883–884, 834, 101–102, 1898, 104, 2396, 2133–2137, 2385, 2139–2141, 2386, 2207, 2387, 2145–2149, 2388–2390, 2155–2157, 2391–2393, 2397
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 2121–2122, 2127, 2124–2125, 1981–1984, 2398–2399, 2130–2131, 2133–2137, 2400, 2139–2141, 2401, 2207, 2402, 2145–2148, 2150, 2403–2405, 2155–2156, 2158, 2406–2409
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 2121–2122, 2127, 2124–2125, 1982–1983, 2128, 2008–2014, 2129–2131, 2133–2137, 2400, 2139–2141, 2401, 2207, 2402, 2145–2148, 2150, 2403–2405, 2155–2156, 2158, 2406–2408, 2410
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 101–102, 1880, 104, 2132–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2413
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 399, 385, 882, 2083–2100, 2217–2218, 2103–2109, 2219–2220, 846, 849, 2221, 847, 2222, 850–851, 53, 852–856, 2223–2224, 860–862, 864–865, 2225–2229, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 101–102, 1880, 104, 2132–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2413
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 123, 101–102, 1897, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2414
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1839–1840, 47, 52, 50, 1175, 1841–1843, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 101–102, 1898, 104, 2396, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2415
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1982–1983, 2127, 2007–2014, 2416, 2130–2131, 2122, 2125, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242, 2417, 2158, 2156, 2244, 2418–2419
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2122, 2125, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242, 2417, 2158, 2156, 2244, 2418, 2420
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2122, 2125, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242–2243, 2158, 2156, 2244–2246, 2421
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 399, 385, 805–828, 830–836, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–868, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2427–2428, 2155–2156, 2429–2432
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 399, 385, 805–817, 2121, 818–828, 830–834, 2124, 835–836, 2083–2111, 846–847, 2112, 849–851, 53, 2122, 852–856, 2113–2114, 859–862, 864–868, 2125, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2433–2434, 2155–2156, 2429–2431, 2435
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 399, 385, 805–828, 830–836, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–868, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2427–2428, 2155–2156, 2429–2431, 2436
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 399, 385, 805–817, 2121, 818–828, 830–834, 2124, 835–836, 2083–2111, 846–847, 2112, 849–851, 53, 2122, 852–856, 2113–2114, 859–862, 864–868, 2125, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2433–2434, 2155–2156, 2429–2431, 2437
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 399, 385, 805–828, 830–836, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–868, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2427, 2438, 2155–2156, 2429, 2439–2440
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 399, 385, 805–817, 2121, 818–828, 830–834, 2124, 835–836, 2083–2111, 846–847, 2112, 849–851, 53, 2122, 852–856, 2113–2114, 859–862, 864–868, 2125, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2433, 2441, 2155–2156, 2429, 2439, 2442
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 263, 793–796, 1754–1755, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446–2450
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 399, 361, 339, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 2451, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 263, 793–796, 180, 1754–1755, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446, 2452, 2448–2449, 2453
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 2451, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 263, 793–796, 180, 1754–1755, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446, 2452, 2448, 2454–2456
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 782, 784, 892, 144, 893, 785, 261, 232, 2451, 786, 193, 787–789, 2248, 896, 190, 278, 189, 263, 793, 897–899, 180, 2250–2251, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446, 2452, 2448, 2454–2455, 2457
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 782, 144, 1752, 784–785, 261, 232, 786, 193, 787–789, 1753, 895, 792, 190, 278, 189, 263, 793–796, 1754–1755, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446–2448, 2454–2455, 2458
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2459–2464
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2459–2460, 2463, 2461–2462, 2465
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2459–2460, 2466, 2463, 2461–2462, 2467–2468
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2459–2463, 2469, 2468, 2470
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2459–2460, 2468, 2471–2473
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2459–2460, 2468, 2471–2472
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2459–2460, 2462, 384, 2474, 1343, 2475, 2463, 2476–2486
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2459–2460, 2463, 2462, 384, 2474, 1343, 2475–2485, 2487
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2459, 2471–2472, 1075, 2488, 1075, 2488, 1075, 2488
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2489–2494
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2495–2497, 2489–2491, 2498–2500
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2489–2491, 2498–2500
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2459–2462, 2468, 2501
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2459–2460, 2370, 2468, 2471–2472, 2502–2503
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 384, 2463, 2504–2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2459, 2471–2472
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2459, 2471–2472, 2506–2507
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2459, 26, 384, 2463, 2476, 2508, 339, 43–44, 2509, 54–55, 2510–2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2459, 26, 384, 2463, 2476, 2508, 339, 43–44, 2509, 54–55, 2510–2521, 2529, 2523–2527, 2530, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2459, 26, 384, 2463, 2476, 2508, 339, 43–44, 2509, 54–55, 2510–2516, 2531–2534, 2518, 2520, 2535–2536, 2523–2525, 2537–2538, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2459, 26, 384, 2463, 2476, 2508, 339, 43–44, 2509, 54–55, 2510–2516, 2531–2534, 2518, 2520, 2535, 2539, 2523–2525, 2537–2538, 2540, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2459, 26, 2508, 339, 43–44, 261, 54–55, 2474, 1343, 2476, 2510, 2541–2542, 2513–2514, 2543–2548, 2525, 2549–2550, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2459, 26, 384, 2463, 2508, 339, 43–44, 261, 54–55, 2474, 2510, 2541–2542, 2513–2514, 2543–2547, 2522, 2551, 2525, 2549, 2552, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2459, 26, 384, 2475, 2508, 339, 43–44, 261, 54–55, 2474, 2510, 2541–2542, 2513–2514, 2543–2547, 2504, 2551, 2553, 2525, 2549, 2554, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2459, 26, 384, 2508, 339, 43–44, 261, 54–55, 2510, 2541–2542, 2513–2514, 2543–2547, 2522, 2555, 2525, 2549, 2556–2557, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2459, 26, 384, 2475, 2508, 339, 43–44, 261, 54–55, 2474, 2510, 2541–2542, 2513–2514, 2543–2544, 189, 2558–2560, 2546, 2536, 2551, 2525, 2549, 2561, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2459, 26, 384, 2475, 2508, 339, 43–44, 261, 54–55, 2474, 2510, 2541–2542, 2513–2514, 2543–2544, 189, 2558–2560, 2546, 2562, 2551, 2553, 2525, 2549, 2561, 2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2459, 26, 384, 2463, 2476, 2508, 339, 43–44, 2509, 54–55, 2510–2520, 2563, 2481, 2525, 2564, 2522–2524, 2565–2566, 2528
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 2121, 2124, 2122, 2125, 2567–2568, 1982–1983, 2569–2573, 2131, 2574–2577, 2128, 2010, 2578–2581, 2133–2136, 2582–2583, 2139–2141, 2584–2586, 2145–2148, 2150, 2403, 2587, 2405, 2155–2156, 2588–2593
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 881, 805–828, 830–833, 883–884, 834, 2121, 2124, 2122, 2125, 2567, 2594, 1982–1983, 2569, 2595–2597, 2571–2572, 2598, 2018, 2599, 2575–2577, 2128, 2010, 2578–2581, 2133–2136, 2600, 2583, 2139–2141, 2601, 2585, 2602, 2145–2148, 2150, 2603–2605, 2155–2156, 2588, 2606–2610
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2611, 2133–2136, 2612–2613, 2139–2141, 2614–2616, 2145–2146, 2148, 2617–2619, 2156, 2620–2623
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2122, 2125, 2624, 2133–2136, 2625–2626, 2139–2141, 2627, 2615, 2628, 2145–2146, 2148, 2617, 2629–2630, 2156, 2620, 2631–2633
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 399, 385, 882, 2083–2100, 2217–2218, 2103–2109, 2219–2220, 846, 849, 2221, 847, 2222, 850–851, 53, 852–856, 2223–2224, 860–862, 864–865, 2225–2229, 2122, 2125, 2624, 2133–2136, 2625–2626, 2139–2141, 2627, 2615, 2628, 2145–2146, 2148, 2617, 2629–2630, 2156, 2620, 2631–2633
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2634–2636, 2005, 2568, 1982–1983, 2637, 2572, 2638, 2575–2577, 2128, 2010, 2578–2581, 2133–2136, 2582, 2639, 2139–2141, 2640–2642, 2145–2146, 2148, 2150, 2643–2644, 2156, 2588, 2645–2647
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2634, 2648, 2005, 2594, 1982–1983, 2649, 2572, 2650, 2575–2577, 2128, 2010, 2578–2581, 2133–2136, 2600, 2639, 2139–2141, 2651, 2641, 2652, 2145–2146, 2148, 2150, 2653–2654, 2156, 2588, 2655–2657
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2122, 2125, 2567–2568, 1982–1983, 2569–2573, 2131, 2574–2577, 2128, 2010, 2578–2581, 2133–2136, 2582, 2639, 2139–2141, 2640–2642, 2145–2146, 2148, 2150, 2243, 2242, 2156, 2588, 2658–2659, 2646, 2660
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 399, 385, 882, 2083–2111, 846–847, 2112, 849–851, 53, 852–856, 2113–2114, 859–862, 864–867, 2115–2116, 868, 2122, 2125, 2567, 2594, 1982–1983, 2569, 2595–2597, 2571–2572, 2598, 2018, 2599, 2575–2577, 2128, 2010, 2578–2581, 2133–2136, 2600, 2639, 2139–2141, 2651, 2641, 2652, 2145–2146, 2148, 2150, 2661–2662, 2156, 2588, 2663–2664, 2656, 2665
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 101–102, 1898, 104, 1899, 49, 57, 2667, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 1882–1888, 49, 57, 2667, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 101–102, 1898, 104, 1899, 2667, 2041, 96, 72–77, 2004, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 1882–1888, 2667, 2041, 96, 72–77, 2004, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 1882–1888, 49, 57, 2667, 2675, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 101–102, 1898, 104, 1899, 49, 57, 2676, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 1882–1888, 49, 57, 2676, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 101–102, 1898, 104, 1899, 2676, 2041, 96, 72–77, 2004, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 1882–1888, 2676, 2041, 96, 72–77, 2004, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 1882–1888, 49, 57, 2676, 2675, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1882–1888, 49, 57, 2676, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2677, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2370, 2678–2681, 2372, 2682–2695
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1343, 2696–2711, 2694–2695
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 101–102, 1880, 104, 1881, 49, 57, 2038–2041, 71–77, 1991, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 101–102, 1898, 104, 1899, 49, 57, 2038–2041, 71–77, 1991, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 123, 101–102, 1897, 2038–2041, 96, 72–77, 2004, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1882–1888, 2038–2041, 96, 72–77, 2004, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2712, 2039, 2713–2714, 1869, 74–77, 1870, 1877, 79, 2715, 81, 1994, 2716–2720, 2002, 2721, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2038–2041, 1869, 74–77, 1870, 1877, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2722–2723, 2040–2041, 1869, 74–77, 1870, 1877, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2724–2725, 2040–2041, 1869, 74–77, 1870, 1877, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2722, 2726, 2040–2041, 1869, 74–77, 1870, 1877, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2724, 2727, 2040–2041, 1869, 74–77, 1870, 1877, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 2370, 2728, 2039, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2373, 2693, 1869, 74–77, 1870, 1877, 79, 2729, 81, 1994, 2730–2734, 2002, 2735, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 49, 57, 101–102, 1880, 104, 1881, 2038–2039, 6, 2040–2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669, 2736–2737, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 49, 57, 101–102, 1898, 104, 1899, 2038–2039, 6, 2040–2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669, 2736–2737, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 123, 101–102, 1897, 2038–2039, 6, 2040–2041, 96, 72–77, 2004, 79, 2668, 81, 1993–1994, 2669, 2736–2737, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 1882–1888, 2038–2039, 6, 2040–2041, 96, 72–77, 2004, 79, 2668, 81, 1993–1994, 2669, 2736–2737, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 49, 57, 1882–1888, 2038–2039, 2675, 6, 2040–2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669, 2736–2737, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 1869, 74–77, 1870, 2740, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–274, 1980, 276, 1981–1990, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1839–1840, 1175, 45, 47, 50, 52, 61–63, 1841–1843, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 1869, 74–77, 1870, 2740, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–90, 94, 94, 1873–1874, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–276, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 273–276, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 1717, 2318, 206, 273–274, 2319, 276, 2005, 1981–1983, 2128, 2008–2014, 2313, 1986, 2320, 2315–2316, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993–1995, 2741, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 399, 385, 101–102, 1880, 104, 1881, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2738–2739, 6, 71–77, 2742, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 399, 385, 1882–1888, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 834, 883–884, 837–839, 206, 2005, 208–209, 2006, 1982–1983, 2128, 2008–2014, 2021, 2016–2017, 1986, 2018–2019, 45, 47, 50, 52, 61–63, 882, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2738–2739, 6, 96, 72–77, 2743, 79, 1992, 81, 1993, 1995, 2741, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2744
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 49, 57, 101–102, 1880, 104, 1881, 2745, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 49, 57, 123, 101–102, 1897, 2745, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 49, 57, 101–102, 1898, 104, 1899, 2745, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 881, 805–817, 1975, 819, 1976–1978, 823–832, 1979, 2666, 883–884, 837–839, 6, 49, 57, 1882–1888, 2745, 2041, 71–77, 1991, 79, 2668, 81, 1993–1994, 2669–2671, 1998, 2045, 2672–2673, 2002, 2674, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 101–102, 1880, 104, 1881, 2745, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2677, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 123, 101–102, 1897, 2745, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2677, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 101–102, 1898, 104, 1899, 2745, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2677, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 399, 385, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 1747–1748, 419–422, 588–589, 1749–1751, 846–847, 1844, 849, 841, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 1882–1888, 2745, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2677, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 881, 815–817, 2746, 2370, 2747, 49, 47, 50, 52, 48, 51, 53, 841, 55, 2748–2750, 2693, 71–77, 2751, 79, 2752, 81, 1993–1994, 2753–2755, 1998, 2732, 2756–2757, 2002, 2758–2762, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2370, 2747, 49, 47, 50, 52, 48, 51, 53, 841, 55, 2748, 2763–2764, 2693, 71–77, 2751, 79, 2729, 81, 1994, 2730, 2765, 2732–2734, 2002, 2735, 2759–2762, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2370, 2747, 2766–2767, 2372, 2682–2683, 2768–2769, 2373, 2373, 2693–2695
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 2249, 793, 897–906, 6, 79, 216, 81, 224, 800
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2248, 896, 190, 278, 189, 2249, 793, 897–899, 2250–2251, 6, 79, 216, 81, 224, 800
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2248, 896, 190, 278, 189, 262–263, 793, 897–899, 2250–2251, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799–802
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 399, 385, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 782, 784, 892, 144, 893, 785, 261, 232, 786, 193, 787–789, 2248, 896, 190, 278, 189, 262–263, 793, 897–899, 2250–2251, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 399, 385, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 782, 892, 144, 893, 784–785, 261, 232, 786, 193, 787–789, 894–896, 190, 278, 189, 262–263, 793, 897–906, 266–268, 6, 79, 216, 81, 223–224, 799, 907–908, 879–880
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 399, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 239, 2281, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2284–2285, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 399, 206, 273–276, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 399, 1717, 2318, 206, 273–274, 2319, 276, 2005, 1981–1983, 2128, 2008–2014, 2313, 1986, 2320, 2315–2316, 385, 49, 45, 47, 50, 52, 61–63, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 841, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1760–1761, 6, 71–77, 1896, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 52–53, 50–51, 1147–1150, 1924–1925, 1174, 1167, 1175, 841, 1275–1276, 62–63, 2075, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 1845–1848, 1892–1893, 66, 1852, 1894, 2057, 1760–1761, 1782, 1927, 2076, 1927, 2770, 2078–2081, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058–2059, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1174, 1167, 1175, 841, 1275–1276, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 1845–1848, 1892–1893, 66, 1852, 1894, 2057, 1760–1761, 1644–1646, 1166, 1656, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058–2059, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1174, 1167, 1175, 841, 1275–1276, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 846, 892, 847, 1891, 849, 1845–1848, 2771, 1850, 1893, 66, 1852, 1894, 2057, 2772–2773, 902–905, 2774, 1644–1646, 1166, 1656, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058, 2775, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 399, 385, 940, 47–48, 53, 841, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 1845–1848, 1892–1893, 66, 1169, 1852, 1894, 2057, 1760–1761, 2067–2071, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810, 2072, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1834, 2073, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 2074, 1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 2074, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1174, 1167, 1175, 841, 1275–1276, 55, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 588–589, 1749, 891, 1758, 846, 849, 892, 847, 1891, 1845–1848, 1892–1893, 66, 1852, 1894, 2057, 1760–1761, 1797, 1801, 2060, 1064, 2061–2063, 1644–1645, 1166, 2064, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058–2059, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 2065–2066
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 399, 385, 988, 940, 45, 989, 47–48, 53, 1174, 1167, 1175, 841, 1275–1276, 400–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 846, 892, 847, 1891, 849, 1845–1848, 2771, 1850, 1893, 66, 1852, 1894, 2057, 2772–2773, 902–905, 2774, 1797, 1801, 2060, 1064, 2061–2063, 1644–1645, 1166, 2064, 1648, 1657, 1182, 1658–1659, 1097, 1660, 1652, 1661, 1654–1655, 1662–1663, 1658–1659, 2058, 2775, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1810–1811, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1812–1817, 1813, 1818, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1824, 344, 358, 1820–1821, 1825, 1815–1817, 1813, 1818, 1826, 480–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 486, 1819–1821, 1827–1828, 1822–1824, 344, 358, 1820–1821, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1829, 479, 486–489, 314, 490–491, 344, 492–498, 496–497, 499, 344, 358, 500, 1830–1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837–1838, 1836, 504–506, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1836, 504–506, 1830–1834, 1837, 1772–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777, 1838, 1836, 504–506, 2065–2066
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 399–403, 342, 404–408, 378, 409–410, 887, 411, 888, 412–413, 889–890, 419–422, 891, 847, 1759, 2772–2773, 902–905, 2774, 1762–1766, 2776–2777, 1769–1773, 1772, 1774, 1772, 1775, 1772, 1776, 1772, 1777
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 207, 2778–2780
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2781, 2778
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2782–2783, 232–233, 2784–2798, 1808
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2799–2802, 232, 2803, 277, 2804–2805, 2790, 2806–2815, 1808
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2816–2818, 2261–2262, 2819–2823, 1808
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2799–2800, 2824–2826, 2261–2262, 2819–2821, 2827–2828, 1808
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2799–2800, 2824–2826, 2261–2262, 2819–2821, 2827–2833
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2834–2836, 2812–2813, 2819–2821, 2837, 2823, 2798, 1808
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2834–2836, 2812–2813, 2819–2821, 2837, 2823, 2829, 2838–2839, 2830–2831, 2840, 2798, 2841, 2833
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2799–2800, 2824–2825, 2842, 2812–2813, 2819–2821, 2843, 2828, 1808
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2799–2800, 2824–2825, 2842, 2812–2813, 2819–2821, 2843, 2828–2831, 2844, 2833, 2845–2847
* `Refine.StarkVerifier.FixedSource.count` — 988, 941–942, 1045, 997, 2848–2851
* `Refine.StarkVerifier.FixedSource.pairs` — 988, 941–942, 1045, 997, 2852, 1135, 2849, 2853–2854
* `Refine.StarkVerifier.FixedSource.rows` — 988, 941–942, 1045, 997, 940, 989, 1189, 2855, 1475, 2856, 1122, 2790, 2849, 2857–2862
* `Refine.StarkVerifier.FixedSource.transfer` — 988, 941–942, 1045, 997, 2863–2864, 2849, 2865–2866
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 940, 1064, 1069, 1065, 2082
* `WireBridge.FixedChild.pinned_of_domain` — 940, 1064, 1069, 1189, 1065, 2082, 2867–2868
* `WireBridge.FixedChild.pinned_of_log23` — 940, 1064, 1069, 1065, 2082, 2869
* `WireBridge.FixedChild.reject_claim_change` — 989, 940, 1064, 1069, 2870–2874
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2875–2890, 940, 1064, 1069, 1189, 2891–2893, 2867, 2894–2899
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2900–2901, 940, 1064, 1069, 1189, 2902–2911, 2867, 2894, 2912–2913, 2895, 2914

## Binder key

```text
[1] open  {fslots} : ℕ
[2] open  {slots} : ℕ
[3] open  {width} : ℕ
[4] open  {W_aux} : Type
[5] open  [inst] : Fintype W_aux
[6] open  s₀ : Cryptix.CertiFRI.P3.Digest
[7] open  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[8] open  B : Cryptix.CertiFRI.Stark.BatchBounds
[9] open  hfri : sys.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced
[10] open  hadm : sys.admissible = true
[11] open  hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true
[12] open  hpreH : ∀ (ci : ℕ), (sys.circuits.getD ci default).preprocessedHeight.log2 ≤ 23
[13] open  hC : 4 * 2 ^ 133 * (13 * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[14] open  hZ : 4 * 2 ^ 133 * (13 * Cryptix.CertiFRI.Exec.Stark.zetaBound sys + Cryptix.CertiFRI.Exec.Stark.cosetBound sys) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[15] open  hβ : 4 * 2 ^ 133 * (2 * Cryptix.CertiFRI.Exec.Stark.rowItemBound B.toBounds) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[16] open  hγ : 4 * 2 ^ 133 * (2 * Cryptix.CertiFRI.Exec.Stark.rowItemBound B.toBounds * Cryptix.CertiFRI.Exec.Stark.lenBound sys B.toBounds) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[17] open  hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[18] open  hNp : Cryptix.CertiFRI.Stark.Admissible.boundsMax sys B < Cryptix.CertiFRI.P3.Goldilocks.order
[19] open  hfslots : 32 ≤ fslots
[20] open  hslots : 59 ≤ slots
[21] open  hwidth : 32 ≤ width
[22] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[23] open  hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)
[24] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[25] open  hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[26] open  {Q} : ℕ
[27] open  {Nv} : ℕ
[28] open  hQ : Q + Nv ≤ 2 ^ 64
[29] open  hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[30] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[31] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys true (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys B.toBounds (attempt a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[32] open  hbl : sys.fri.logBlowup = 2
[33] open  hqn : 128 ≤ sys.fri.numQueries
[34] open  hqpow : sys.fri.queryPowBits = 20
[35] open  hk : Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 3) + Cryptix.CertiFRI.Fri.tensorNumChallenges (9 * sys.circuits.size) ≤ 26
[36] open  hC : 4 * 2 ^ 133 * (7 * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[37] open  hZ : 4 * 2 ^ 133 * (7 * Cryptix.CertiFRI.Exec.Stark.zetaBound sys + Cryptix.CertiFRI.Exec.Stark.cosetBound sys) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[38] open  hpin : 4 * 2 ^ 133 * (21 * B.toBounds.rows) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3
[39] open  hslots : sys.fri.numQueries + 1 ≤ slots
[40] open  hcommit : sys.fri.commitPowBits ≤ width
[41] open  hquery : sys.fri.queryPowBits ≤ width
[42] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys B.toBounds (attempt a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[43] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[44] open  {entry} : String
[45] open  {vkA} : ByteArray
[46] open  {vkV} : ByteArray
[47] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[48] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[49] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[50] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[51] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[52] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[53] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[54] open  {idx} : ℕ
[55] open  {rowCap} : ℕ
[56] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[57] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[58] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[59] open  {Qsem} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → Prop
[60] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest8), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[61] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[62] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[63] open  hsA : kA.toPinnedSystem = some sysA
[64] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[65] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[66] open  hsV : kV.toPinnedSystem = some sysV
[67] open (local)  claimsBytes : ByteArray
[68] open (local)  proofBytes : ByteArray
[69] open (local)  maxLogDeg? : Option ℕ
[70] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[71] open (local)  preparedA : Aiur.Modules.Prepared progA
[72] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[73] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[74] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[75] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[76] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[77] open (local)  κ : ℕ → ℕ → ℝ
[78] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[79] open (local)  A : Type
[80] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[81] open (local)  Q : ℕ
[82] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[83] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[84] open (local)  a : Class A adv root
[85] open (local)  W : Bool → ℕ
[86] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[87] open (local)  d : ℕ
[88] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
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
[152] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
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
[168] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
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
[179] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[180] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[181] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[182] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[183] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[184] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[185] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[186] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[187] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[188] open  key : Cryptix.CertiFRI.P3.Wire.Key
[189] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[190] open  hsys : key.toPinnedSystem = some sys
[191] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[192] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[193] open  {vkBytes} : ByteArray
[194] open  {claimsBytes} : ByteArray
[195] open  {proofBytes} : ByteArray
[196] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[197] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[198] open (local)  a : hdr ∈ pb.batch.preamble.headers
[199] open (local)  pos : ℕ
[200] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[201] open (local)  k : ℕ
[202] open (local)  a : k ∈ hdr.logDegrees
[203] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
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
[215] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[216] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[217] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[218] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[219] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[220] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[221] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[222] open (local)  compactBytes : ByteArray
[223] open (local)  W : ℕ
[224] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[225] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[226] open (local)  output : A → ByteArray × ByteArray
[227] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[228] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[229] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[230] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[231] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[232] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[233] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[234] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[235] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[236] open  hsys : k.toSystem = some sys
[237] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[238] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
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
[249] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[250] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[251] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[252] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[253] open (local)  a : k.toSystem = some sys
[254] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[255] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[256] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[257] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[258] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[259] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[260] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[261] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[262] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[263] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[264] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[265] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[266] open  hbl : key.params.logBlowup = 2
[267] open  hqn : 128 ≤ key.params.numQueries
[268] open  hqpow : key.params.queryPowBits = 20
[269] open (local)  d : Cryptix.CertiFRI.P3.Digest
[270] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[271] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[272] open (local)  output : A → ByteArray × ByteArray × ByteArray
[273] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[274] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[275] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[276] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[277] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[278] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[279] open  hsys : key.toSystem = some sys
[280] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[281] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[282] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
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
[320] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[321] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[322] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[323] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[324] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[325] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[326] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[327] open  {Pub} : Type
[328] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[329] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[330] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[331] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[332] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[333] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[334] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[335] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[336] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[337] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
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
[429] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2335
[430] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 3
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
[442] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 36338859297996800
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
[461] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[462] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[463] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[464] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[465] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[466] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[467] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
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
[623] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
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
[796] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[797] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[798] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[799] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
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
[816] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[817] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[818] open  {packageBytesF} : ByteArray
[819] open  {vkBytesF} : ByteArray
[820] open  {sourceBytesF} : ByteArray
[821] open  {pinnedPkgDigestF} : ByteArray
[822] open  {pinnedVkDigestF} : ByteArray
[823] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[824] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[825] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[826] open  hsysF : keyF.toPinnedSystem = some sysF
[827] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[828] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[829] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[830] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[831] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[832] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[833] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[834] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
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
[851] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[852] open  {packageBytesV} : ByteArray
[853] open  {vkBytesV} : ByteArray
[854] open  {sourceBytesV} : ByteArray
[855] open  {pinnedPkgDigestV} : ByteArray
[856] open  {pinnedVkDigestV} : ByteArray
[857] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[858] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[859] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[860] open  hsysV : keyV.toPinnedSystem = some sysV
[861] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[862] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[863] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[864] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[865] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[866] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[867] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[868] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[869] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[870] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[871] open  hblV : keyV.params.logBlowup = 2
[872] open  hqnV : 128 ≤ keyV.params.numQueries
[873] open  hqpowV : keyV.params.queryPowBits = 20
[874] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[875] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[876] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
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
[899] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[900] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2335
[901] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 3
[902] open  hFuel : fuelEraseMin = 4611686018427387903
[903] open  hFold : constFold = true
[904] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[905] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[906] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 36338859297996800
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
[1015] open  {mV} : Aiur.Heap MultiStark.F
[1016] open  {mA} : Aiur.Heap MultiStark.F
[1017] open  {m1} : Aiur.Heap MultiStark.F
[1018] open  {mh} : Aiur.Heap MultiStark.F
[1019] open  {mpd} : Aiur.Heap MultiStark.F
[1020] open  {m2} : Aiur.Heap MultiStark.F
[1021] open  {m3} : Aiur.Heap MultiStark.F
[1022] open  {m4} : Aiur.Heap MultiStark.F
[1023] open  {m5} : Aiur.Heap MultiStark.F
[1024] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1025] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1026] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1027] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1028] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1029] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1030] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1031] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1032] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1033] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[1034] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[1035] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[1036] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1037] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1038] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1039] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1040] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[1041] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1042] open  {B} : StarkWire.BatchProof
[1043] open  {bv} : Aiur.SourceValue MultiStark.F
[1044] open  {found} : Aiur.SourceValue MultiStark.F
[1045] open  {h'} : Aiur.Heap MultiStark.F
[1046] open  checked : Refine.Aggr.FixedBatch.check s = true
[1047] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1048] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1049] open  rep : Refine.RepBatch h B bv
[1050] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1051] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1052] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1053] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1054] open (local)  a : a ∈ bounds
[1055] open (local)  a : a ∈ budget
[1056] open (local)  a : a ∈ widths
[1057] open (local)  a : a ∈ unseg
[1058] open (local)  a : a ∈ challenges
[1059] open (local)  a : a ∈ messages
[1060] open (local)  a : a ∈ shards
[1061] open (local)  a : a ∈ zero
[1062] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1063] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1064] open  {cb} : ByteArray
[1065] open  key : WireBridge.FixedChild.checkKey kb = true
[1066] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1067] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1068] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1069] open  {pb} : ByteArray
[1070] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1071] open  {dv} : Aiur.SourceValue MultiStark.F
[1072] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1073] open (local)  name : String
[1074] open (local)  a : name ∈ Refine.retainedNames
[1075] open (local)  j : ℕ
[1076] open (local)  a : a ∈ vc
[1077] open (local)  X : StarkWire.U64ListList
[1078] open (local)  a : Refine.RepU64ListList t X found
[1079] open (local)  a : a ∈ bs
[1080] open  {d} : Refine.Aggr.B2M16.Addr64
[1081] open  {key} : Aiur.SourceValue MultiStark.F
[1082] open  {da} : Aiur.SourceValue MultiStark.F
[1083] open  {ad} : Aiur.SourceValue MultiStark.F
[1084] open  {out} : Aiur.SourceValue MultiStark.F
[1085] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[1086] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[1087] open  index : Refine.Canon idx
[1088] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1089] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1090] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1091] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1092] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1093] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1094] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1095] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1096] open (local)  a : kb.size < 2 ^ 40
[1097] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1098] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1099] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1100] open  klen : kb.size < 2 ^ 40
[1101] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1102] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1103] open  {spec} : Aiur.SourceValue MultiStark.F
[1104] open  {binding} : Aiur.SourceValue MultiStark.F
[1105] open  {cert} : Aiur.SourceValue MultiStark.F
[1106] open  ok : Refine.Aggr.FixedBinding.check s = true
[1107] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1108] open (local)  a : a ∈ calls
[1109] open  {od} : Aiur.SourceValue MultiStark.F
[1110] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1111] open (local)  a : a ∈ cl
[1112] open (local)  a : a ∈ cr
[1113] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1114] open  {kind} : Aiur.SourceValue MultiStark.F
[1115] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1116] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1117] open (local)  a : a ∈ external
[1118] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1119] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1120] open  valid : WireBridge.FixedChild.checkKey kb = true
[1121] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1122] open  {hv} : Aiur.SourceValue MultiStark.F
[1123] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1124] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1125] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1126] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1127] open  hh : Refine.RepShardHeaderList h B.headers hv
[1128] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1129] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1130] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1131] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1132] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1133] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1134] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1135] open  {mv} : Aiur.SourceValue MultiStark.F
[1136] open  {nv} : Aiur.SourceValue MultiStark.F
[1137] open  {z} : Aiur.SourceValue MultiStark.F
[1138] open  {l} : Aiur.SourceValue MultiStark.F
[1139] open  {f} : Aiur.SourceValue MultiStark.F
[1140] open  {input} : Aiur.SourceValue MultiStark.F
[1141] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1142] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1143] open  sample : Refine.Lenient.SampleBound 64 calls
[1144] open  hm : Refine.RepBatchMessageList h B.messages mv
[1145] open  hn : Refine.RepOpenedRound h B.pinned nv
[1146] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1147] open  {NA} : ℕ
[1148] open  {NV} : ℕ
[1149] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1150] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1151] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1152] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1153] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[1154] open  {dA} : Cryptix.CertiFRI.P3.Digest
[1155] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1156] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1157] open  hrA : kA.preprocessedCommit = some #[d₀]
[1158] open  hwA : kA.wireOk = true
[1159] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1160] open  hkey : node.1 = vkA
[1161] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1162] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1163] open  hne : dA ≠ d₀
[1164] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[1165] open  {ad} : StarkWire.Digest32Words
[1166] open  {od} : StarkWire.Digest32Words
[1167] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[1168] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1169] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[1170] open  hrV : kV.preprocessedCommit = some #[rootV]
[1171] open  hidxV : ap.verifyIdx = idxV
[1172] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1173] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1174] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[1175] open  {idxA} : ℕ
[1176] open  hrA : kA.preprocessedCommit = some #[rootA]
[1177] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[1178] open  hidxA : ap.aggrIdx = idxA
[1179] open  hkSize : vkA.size < 2 ^ 40
[1180] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1181] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1182] open (local)  a : a = b
[1183] open (local)  a : node.2.2.size < 2 ^ 40
[1184] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1185] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1186] open  hsize : node.2.2.size < 2 ^ 40
[1187] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1188] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1189] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[1190] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[1191] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1192] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1193] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1194] open  {m} : Aiur.Heap MultiStark.F
[1195] open  {n} : Aiur.Heap MultiStark.F
[1196] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1197] open  {v} : Aiur.SourceValue MultiStark.F
[1198] open  {a} : Aiur.Heap MultiStark.F
[1199] open  {b} : Aiur.Heap MultiStark.F
[1200] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1201] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1202] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1203] open  claims : Refine.Aggr.FixedClaims.check s = true
[1204] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1205] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1206] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1207] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1208] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1209] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1210] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1211] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1212] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1213] open  {sys} : Aiur.SourceValue MultiStark.F
[1214] open  {allowed} : Aiur.SourceValue MultiStark.F
[1215] open  {unit} : Aiur.SourceValue MultiStark.F
[1216] open  {mid} : Aiur.Heap MultiStark.F
[1217] open  {child} : Aiur.Heap MultiStark.F
[1218] open  {d} : Aiur.Heap MultiStark.F
[1219] open  {e} : Aiur.Heap MultiStark.F
[1220] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1221] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1222] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1223] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1224] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[1225] open  idx : Refine.Canon ap.aggrIdx
[1226] open  adOk : Refine.Aggr.WordsCanon ad
[1227] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[1228] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1229] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1230] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1231] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1232] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1233] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1234] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1235] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1236] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1237] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1238] open (local)  a : pb.size < 2 ^ 40
[1239] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1240] open  ok : Refine.Aggr.FixedComp.check s = true
[1241] open  steps : Refine.Aggr.FixedComp.Steps s
[1242] open  {c} : StarkWire.SysCircuit
[1243] open  {row} : Array ℕ
[1244] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1245] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1246] open  hw : Refine.StarkVerifier.CircuitWf c
[1247] open  {ctx} : CompressWrapPure.EvalCtx
[1248] open  {lch} : StarkWire.ExtGl
[1249] open  {fch} : StarkWire.ExtGl
[1250] open  {accp} : StarkWire.ExtGl
[1251] open  {naccp} : StarkWire.ExtGl
[1252] open  {alpha} : StarkWire.ExtGl
[1253] open  {inorm} : ℕ
[1254] open  {vm} : Aiur.SourceValue MultiStark.F
[1255] open  {vmn} : Aiur.SourceValue MultiStark.F
[1256] open  {vp} : Aiur.SourceValue MultiStark.F
[1257] open  {vpn} : Aiur.SourceValue MultiStark.F
[1258] open  {vs2} : Aiur.SourceValue MultiStark.F
[1259] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1260] open  {vpub} : Aiur.SourceValue MultiStark.F
[1261] open  {vf} : Aiur.SourceValue MultiStark.F
[1262] open  {vl} : Aiur.SourceValue MultiStark.F
[1263] open  {vt} : Aiur.SourceValue MultiStark.F
[1264] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1265] open  hfch : Refine.ExtOk fch
[1266] open  halpha : Refine.ExtOk alpha
[1267] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1268] open  code : Refine.Aggr.FixedDispatch.check s = true
[1269] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1270] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1271] open (local)  a : a ∈ child
[1272] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1273] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1274] open  sample : Refine.Lenient.SampleBound 64 cs
[1275] open  {blob} : List UInt8
[1276] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1277] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[1278] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1279] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1280] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1281] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1282] open  hfalse : ¬ExtStmt od
[1283] open (local)  kind : Bool
[1284] open (local)  d : StarkWire.Digest32Words
[1285] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1286] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1287] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1288] open  {shape} : ℕ
[1289] open  hlo : 2 ≤ shape
[1290] open  hhi : shape ≤ 9
[1291] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[1292] open  ok : Refine.Aggr.FixedEntry.check s = true
[1293] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1294] open  {base} : ℕ
[1295] open  {ns} : StarkWire.SysNodeList
[1296] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1297] open  ok : Refine.Aggr.FixedEval.check s = true
[1298] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1299] open  i : ℕ
[1300] open  {f} : ℕ
[1301] open  hi : i < StarkWire.sysNodeListLen ns
[1302] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1303] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1304] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1305] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1306] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1307] open  samples : Refine.Lenient.SampleBound 64 cs
[1308] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1309] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1310] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1311] open  {start} : ℕ
[1312] open  {args} : StarkWire.NatList
[1313] open  {gv} : CompressWrapPure.ExtTriple
[1314] open  {vg0} : Aiur.SourceValue MultiStark.F
[1315] open  {vg1} : Aiur.SourceValue MultiStark.F
[1316] open  {vg2} : Aiur.SourceValue MultiStark.F
[1317] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1318] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1319] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1320] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1321] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1322] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1323] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1324] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1325] open  {i} : ℕ
[1326] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1327] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1328] open  hb : base < 2 ^ 32
[1329] open  hi : Refine.Canon i
[1330] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1331] open  {a} : Refine.Aggr.B2M16.Addr64
[1332] open  {expected} : Refine.Aggr.B2M16.Addr64
[1333] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1334] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[1335] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[1336] open  {tl} : StarkWire.U64List
[1337] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1338] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1339] open  {aA} : Refine.Aggr.B2M16.Addr64
[1340] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[1341] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1342] open  {lcount} : ℕ
[1343] open  {k} : ℕ
[1344] open  {inj} : CompressWrapPure.ExtTriple
[1345] open  {bv} : CompressWrapPure.ExtTriple
[1346] open  ok : Refine.Aggr.FixedLogup.check s = true
[1347] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1348] open  hlc : lcount < 2 ^ 16
[1349] open  hk1 : 1 ≤ k
[1350] open  hk : k ≤ 8
[1351] open  hgv : Refine.StarkVerifier.TripOk gv
[1352] open  lks : StarkWire.SysLookupList
[1353] open  {acc} : StarkWire.ExtGl
[1354] open  {j} : ℕ
[1355] open  {g} : ℕ
[1356] open  {rem} : ℕ
[1357] open  {p0} : StarkWire.ExtGl
[1358] open  {p1} : StarkWire.ExtGl
[1359] open  {p2} : StarkWire.ExtGl
[1360] open  {r0} : StarkWire.ExtGl
[1361] open  {r1} : StarkWire.ExtGl
[1362] open  {r2} : StarkWire.ExtGl
[1363] open  hacc : Refine.ExtOk acc
[1364] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1365] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1366] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1367] open  hg : g ≤ j
[1368] open  hr1 : 1 ≤ rem
[1369] open  hrk : rem ≤ k
[1370] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
  (have x :=
    have x :=
      have x := [vs2n, vpub, vf, vl, vt];
      vmn :: vp :: vpn :: vs2 :: x;
    have x := Refine.extV gv.e1 :: Refine.extV gv.e2 :: Refine.natV base :: vm :: x;
    Refine.extV bv.e0 :: Refine.extV bv.e1 :: Refine.extV bv.e2 :: Refine.extV gv.e0 :: x;
  have x :=
    have x := Refine.extV r1 :: Refine.extV r2 :: Refine.extV inj.e0 :: Refine.extV inj.e1 :: Refine.extV inj.e2 :: x;
    Refine.extV p0 :: Refine.extV p1 :: Refine.extV p2 :: Refine.extV r0 :: x;
  have x := Refine.natV lcount :: Refine.natV g :: Refine.natV rem :: Refine.natV k :: x;
  Refine.extV acc :: Refine.extV alpha :: Refine.natV start :: Refine.natV j :: x)
  h r h' cs
[1371] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1372] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1373] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1374] open  hi : i < tbl.circuits.size
[1375] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1376] open  {base} : Aiur.SourceValue MultiStark.F
[1377] open  {zeros} : Aiur.SourceValue MultiStark.F
[1378] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1379] open  {md} : Aiur.SourceValue MultiStark.F
[1380] open  {lookup} : Aiur.SourceValue MultiStark.F
[1381] open  {nlk} : Aiur.SourceValue MultiStark.F
[1382] open  {k} : Aiur.SourceValue MultiStark.F
[1383] open  {mw} : Aiur.SourceValue MultiStark.F
[1384] open  {pw} : Aiur.SourceValue MultiStark.F
[1385] open  {ph} : Aiur.SourceValue MultiStark.F
[1386] open  {s2w} : Aiur.SourceValue MultiStark.F
[1387] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1388] open  atCircuit : C.toL[i]? = some c
[1389] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1390] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1391] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1392] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1393] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1394] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1395] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1396] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1397] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1398] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1399] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1400] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1401] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1402] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1403] open  a : i < StarkWire.sysNodeListLen ns
[1404] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1405] open  {S} : StarkWire.SysKey
[1406] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1407] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1408] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1409] open  {ids} : StarkWire.NatList
[1410] open  {circs} : StarkWire.SysCircuitList
[1411] open  {pis} : StarkWire.OptIdxList
[1412] open  {lds} : StarkWire.NatList
[1413] open  {accs} : StarkWire.ExtGlList
[1414] open  {s1} : StarkWire.OpenedRound
[1415] open  {s2} : StarkWire.OpenedRound
[1416] open  {q} : StarkWire.OpenedRound
[1417] open  {po} : StarkWire.PreprocessedOpt
[1418] open  {zeta} : StarkWire.ExtGl
[1419] open  {vc} : Aiur.SourceValue MultiStark.F
[1420] open  {va} : Aiur.SourceValue MultiStark.F
[1421] open  {v1} : Aiur.SourceValue MultiStark.F
[1422] open  {v2} : Aiur.SourceValue MultiStark.F
[1423] open  {vpo} : Aiur.SourceValue MultiStark.F
[1424] open  {vq} : Aiur.SourceValue MultiStark.F
[1425] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1426] open  {vlch} : Aiur.SourceValue MultiStark.F
[1427] open  {vfch} : Aiur.SourceValue MultiStark.F
[1428] open  {valpha} : Aiur.SourceValue MultiStark.F
[1429] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1430] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1431] open  _hc : Refine.RepNatList h ids vc
[1432] open  _hp : Refine.RepOptIdxList h pis vp
[1433] open  _hl : Refine.RepNatList h lds vl
[1434] open  _ha : Refine.RepExtList h accs va
[1435] open  _h1 : Refine.RepOpenedRound h s1 v1
[1436] open  _h2 : Refine.RepOpenedRound h s2 v2
[1437] open  _hpo : Refine.RepPrepOpt h po vpo
[1438] open  _hq : Refine.RepOpenedRound h q vq
[1439] open  _haccp : Refine.RepExt h accp vaccp
[1440] open  _hlch : Refine.RepExt h lch vlch
[1441] open  _hfch : Refine.RepExt h fch vfch
[1442] open  _halpha : Refine.RepExt h alpha valpha
[1443] open  _hzeta : Refine.RepExt h zeta vzeta
[1444] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1445] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1446] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1447] open  {lk} : Aiur.SourceValue MultiStark.F
[1448] open  {rk} : Aiur.SourceValue MultiStark.F
[1449] open  ok : Refine.Aggr.FixedPair.check s = true
[1450] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1451] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1452] open  {out} : StarkWire.Digest32Words
[1453] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1454] open (local)  a : child = Refine.Aggr.wordsV d
[1455] open (local)  a : Refine.Aggr.WordsCanon d
[1456] open (local)  a : Refine.Aggr.WordsCanon out
[1457] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1458] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[1459] open  vi : Refine.Canon ap.verifyIdx
[1460] open  ai : Refine.Canon ap.aggrIdx
[1461] open  auth : Refine.Aggr.WordsCanon ad
[1462] open  recursive : Bool
[1463] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1464] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[1465] open  hc : c.QueryBound Q
[1466] open  code : Refine.Aggr.FixedParent.check s = true
[1467] open  output : Refine.Aggr.WordsCanon od
[1468] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1469] open (local)  a : shape < 10
[1470] open (local)  a : 10 ≤ shape
[1471] open (local)  a : shape ≤ 12
[1472] open (local)  a : 13 ≤ shape
[1473] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1474] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1475] open  {H} : StarkWire.ShardHeaderList
[1476] open  {P} : StarkWire.OpenedRound
[1477] open  {pv} : Aiur.SourceValue MultiStark.F
[1478] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1479] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1480] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1481] open  hP : Refine.StarkVerifier.RepRound h P pv
[1482] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1483] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1484] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1485] open  {pins} : StarkWire.ExtGlListList
[1486] open  a : Refine.RepNatList h A av
[1487] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1488] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1489] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1490] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1491] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1492] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1493] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1494] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1495] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1496] open  {c} : StarkWire.DigestBytesList
[1497] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1498] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1499] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1500] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1501] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1502] open (local)  a : a ∈ lc
[1503] open (local)  a : a ∈ rc
[1504] open  {vk} : Refine.Aggr.B2M16.Addr64
[1505] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1506] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[1507] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[1508] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1509] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1510] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1511] open  {out} : StarkWire.ByteList
[1512] open  {pb} : StarkWire.ByteList
[1513] open  {pre} : Refine.Range.Preamble
[1514] open  {c} : Aiur.Heap MultiStark.F
[1515] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1516] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1517] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[1518] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1519] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1520] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1521] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1522] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1523] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1524] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[1525] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1526] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[1527] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1528] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1529] open (local)  a : k.size < 2 ^ 40
[1530] open (local)  a : p.size < 2 ^ 40
[1531] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1532] open (local)  {l} : StarkWire.ByteList
[1533] open (local)  {r} : StarkWire.ByteList
[1534] open (local)  {ls} : List StarkWire.ByteList
[1535] open (local)  {rs} : List StarkWire.ByteList
[1536] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[1537] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[1538] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1539] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1540] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1541] open  {bytes} : List StarkWire.ByteList
[1542] open  {xs} : List StarkWire.ByteList
[1543] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1544] open  nc : ¬Refine.Range.Collision64 xs
[1545] open  sub : bytes ⊆ xs
[1546] open (local)  {pb} : StarkWire.ByteList
[1547] open (local)  {pre} : Refine.Range.Preamble
[1548] open (local)  a : pb ∈ xs
[1549] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1550] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1551] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1552] open (local)  {out} : StarkWire.ByteList
[1553] open (local)  {bytes} : List StarkWire.ByteList
[1554] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[1555] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1556] open  {c} : StarkWire.U64List
[1557] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1558] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1559] open  width : StarkWire.u64ListLen c = 18
[1560] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1561] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1562] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1563] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1564] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1565] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1566] open  baseOk : base < 2 ^ 32
[1567] open  canon : Refine.Canon i
[1568] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1569] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1570] open  hit : tbl.circuits[i]? = some row
[1571] open  {zs} : StarkWire.NatList
[1572] open  ok : Refine.Aggr.FixedRoots.check s = true
[1573] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1574] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1575] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1576] open  hacc : Refine.RepExt h acc va
[1577] open  halpha : Refine.RepExt h alpha valpha
[1578] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1579] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1580] open  {st} : CompressWrapPure.ChallengerState
[1581] open  {ip} : Aiur.SourceValue MultiStark.F
[1582] open  {op} : Aiur.SourceValue MultiStark.F
[1583] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1584] open  a : ∀ c ∈ cs', c ∈ cs
[1585] open  a : Refine.Transcript.ChRep h st ip op
[1586] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1587] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1588] open (local)  a : j < k
[1589] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1590] open (local)  a : j ≤ k
[1591] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1592] open  {hd} : StarkWire.ShardHeader
[1593] open  {shard} : ℕ
[1594] open  {q} : StarkWire.ShardProof
[1595] open  {inp} : StarkWire.ByteList
[1596] open  {z0} : StarkWire.ExtGl
[1597] open  {qv} : Aiur.SourceValue MultiStark.F
[1598] open  {iv} : Aiur.SourceValue MultiStark.F
[1599] open  {lv} : Aiur.SourceValue MultiStark.F
[1600] open  {fv} : Aiur.SourceValue MultiStark.F
[1601] open  {zv} : Aiur.SourceValue MultiStark.F
[1602] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1603] open  ood : Refine.Aggr.FixedShard.Ood s S
[1604] open  hSok : Refine.StarkVerifier.SysOk S
[1605] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1606] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1607] open  hHd : Refine.RepShardHeader h hd hv
[1608] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1609] open  hShard : shard < 2 ^ 32
[1610] open  hQ : Refine.RepProof h q qv
[1611] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1612] open  hInp : Refine.RepBytes h inp iv
[1613] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1614] open  hLch : Refine.RepExt h lch lv
[1615] open  hFch : Refine.RepExt h fch fv
[1616] open  hZ0 : Refine.RepExt h z0 zv
[1617] open  hPins : Refine.RepExtListList h pins nv
[1618] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1619] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1620] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1621] open  hb : Refine.StarkVerifier.Bounded cs
[1622] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1623] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1624] open  {acc} : Aiur.SourceValue MultiStark.F
[1625] open  a : calls ⊆ cs
[1626] open  a : Refine.RepShardHeaderList h B.headers hv
[1627] open  a : Refine.RepProofList h B.proofs pv
[1628] open  a : Refine.RepOpenedRound h B.pinned nv
[1629] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1630] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1631] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1632] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1633] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1634] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1635] open  {active} : StarkWire.SysCircuitList
[1636] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1637] open  ha : Refine.RepNatList h ids idv
[1638] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1639] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1640] open  hp : Refine.RepExtListList h pins pv
[1641] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1642] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1643] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1644] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1645] open  {d} : ℕ
[1646] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1647] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1648] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1649] open (local)  a : cs ∈ traces
[1650] open (local)  ⦃a⦄ : StarkWire.ByteList
[1651] open (local)  a : a ∈ bytes
[1652] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1653] open (local)  a : rn ∈ recNodes
[1654] open (local)  a : rn.2.2.size < 2 ^ 40
[1655] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1656] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1657] open (local)  a : cs ∈ sum.traces
[1658] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1659] open (local)  a : lf ∈ sum.leaves
[1660] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1661] open (local)  a : rn ∈ sum.recNodes
[1662] open (local)  ex : StarkWire.Digest32Words
[1663] open (local)  a : ex ∈ sum.externals
[1664] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1665] open  hsome : read n = some step
[1666] open  hne : step.od ≠ od
[1667] open  hnone : read n = none
[1668] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1669] open  vkA : ByteArray
[1670] open  blob : List UInt8
[1671] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1672] open  od : StarkWire.Digest32Words
[1673] open  hread : read n = some step
[1674] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[1675] open  hod : step.od = od
[1676] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[1677] open (local)  a : blob' = blob
[1678] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1679] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[1680] open (local)  a : nL.1 = vkA
[1681] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1682] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[1683] open (local)  a : nR.1 = vkA
[1684] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[1685] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[1686] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1687] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1688] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1689] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[1690] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[1691] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[1692] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1693] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[1694] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1695] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1696] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1697] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1698] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1699] open  {cd} : StarkWire.Digest32Words
[1700] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[1701] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1702] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1703] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[1704] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[1705] open  hs : kA.toPinnedSystem = some sysA
[1706] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1707] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1708] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1709] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1710] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1711] open (local)  a : c ∈ cs
[1712] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1713] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1714] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1715] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1716] open  {P} : Cryptix.CertiFRI.Stark.Profile
[1717] open  {balance} : Bool
[1718] open  {plain} : Bool
[1719] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[1720] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1721] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1722] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1723] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1724] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1725] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1726] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1727] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1728] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1729] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1730] open  a : i < 65536
[1731] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1732] open  a : Refine.RepShardHeader h hd hv
[1733] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1734] open  a : Refine.RepProof h q pv
[1735] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1736] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1737] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1738] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1739] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1740] open  a : Refine.RepExtListList h pins nv
[1741] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1742] open  ok : Refine.Aggr.FixedWeights.check s = true
[1743] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1744] open  count : Refine.Canon tbl.circuits.size
[1745] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1746] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1747] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[1748] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1749] open  {maxDepth} : ℕ
[1750] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1751] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1752] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1753] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1754] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1755] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1756] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1757] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1758] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1759] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1760] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1761] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1762] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1763] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1764] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1765] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1766] open (local)  a : rom.Valid
[1767] open (local)  a : rom.entries.length ≤ rowCap
[1768] open (local)  a : rows.length ≤ rowCap
[1769] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1770] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1771] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1772] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1773] open (local)  a : kv ∈ p.consts
[1774] open (local)  a : kv ∈ p.blobs
[1775] open (local)  a : kv ∈ p.roles
[1776] open (local)  a : kv ∈ p.trees
[1777] open (local)  a : kv ∈ p.advice
[1778] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1779] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[1780] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1781] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1782] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1783] open (local)  {ap} : AggregatePure.AllowedParams
[1784] open (local)  {w} : AggregatePure.ChildProofWitness
[1785] open (local)  {dig} : StarkWire.Digest32Words
[1786] open (local)  a : AggregateSpec.TreeUsesChild t w
[1787] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1788] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1789] open  {blob} : ByteArray
[1790] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1791] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1792] open  {allow} : StarkWire.ByteList
[1793] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1794] open  canonical : CompressWrapSpec.ValidBytes allow
[1795] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1796] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1797] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1798] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1799] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1800] open  {ko} : Cryptix.CertiFRI.P3.Digest
[1801] open  {cp} : ByteArray × ByteArray
[1802] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1803] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1804] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1805] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1806] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1807] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1808] open (local)  a : cb.size < 2 ^ 35
[1809] open (local)  a : n.2.1.size < 2 ^ 35
[1810] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1811] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1812] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1813] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1814] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1815] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1816] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1817] open (local)  a : evalLeaves = []
[1818] open (local)  a : pCtx.hasAxioms = true
[1819] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1820] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1821] open (local)  a : c₀ ∈ block
[1822] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[1823] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1824] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1825] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1826] open (local)  a : seeds = []
[1827] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[1828] open (local)  a : a ∈ seeds
[1829] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1830] open (local)  refClaim : ByteArray
[1831] open (local)  refRoleBytes : ByteArray
[1832] open (local)  refConstBytes : ByteArray
[1833] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1834] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[1835] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1836] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1837] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1838] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.Addr64), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1839] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1840] open  {entryA} : String
[1841] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1842] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1843] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1844] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1845] open  {pkgBytesV} : ByteArray
[1846] open  {srcBytesV} : ByteArray
[1847] open  {pinnedPkgV} : ByteArray
[1848] open  {pinnedVkV} : ByteArray
[1849] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1850] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1851] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1852] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1853] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1854] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1855] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1856] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1857] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1858] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1859] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1860] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1861] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1862] open (local)  {tbl} : List ByteArray
[1863] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1864] open (local)  t : AggregatePure.AggrTreeWitness
[1865] open (local)  a : t.rootStep = w
[1866] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1867] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1868] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1869] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1870] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1871] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1872] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1873] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1874] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1875] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1876] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1877] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1878] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1879] open (local)  tbl : List ByteArray
[1880] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1881] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1882] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1883] open  view : IxVM.Refinement.View
[1884] open  hashedBlobs : List ByteArray
[1885] open  refs : List ByteArray
[1886] open  b₀ : Address
[1887] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1888] open  Dep : Address → Address → Prop
[1889] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1890] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1891] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1892] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1893] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1894] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1895] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1896] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1897] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1898] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1899] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1900] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1901] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1902] open  {ap} : AggregatePure.AllowedParams
[1903] open  {root} : Cryptix.CertiFRI.P3.Digest
[1904] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1905] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[1906] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[1907] open  hr : k.preprocessedCommit = some #[root]
[1908] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1909] open (local)  a : kind = 1
[1910] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1911] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1912] open  {s} : AggregatePure.AggrStepWitness
[1913] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1914] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1915] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1916] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1917] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1918] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1919] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1920] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1921] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1922] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1923] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1924] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1925] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1926] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1927] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1928] open (local)  s : AggregatePure.AggrStepWitness
[1929] open (local)  a : raw m = some s
[1930] open (local)  idxV : ℕ
[1931] open (local)  blob : ByteArray
[1932] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1933] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1934] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[1935] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[1936] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[1937] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[1938] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[1939] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[1940] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1941] open  {entryV} : String
[1942] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[1943] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[1944] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1945] open  {ι} : Type
[1946] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[1947] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1948] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1949] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[1950] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1951] open  {κ} : ℕ → ℕ → ℝ
[1952] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1953] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1954] open  {A} : Type
[1955] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1956] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1957] open  {W} : ι → ℕ
[1958] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1959] open  hcl : Class A adv root
[1960] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1961] open  depth : ℕ
[1962] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1963] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1964] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[1965] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[1966] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1967] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1968] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1969] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1970] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1971] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[1972] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[1973] open (local)  i : Bool
[1974] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[1975] open  {pkgBytesF} : ByteArray
[1976] open  {srcBytesF} : ByteArray
[1977] open  {pinnedPkgF} : ByteArray
[1978] open  {pinnedVkF} : ByteArray
[1979] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[1980] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[1981] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[1982] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1983] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1984] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1985] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[1986] open  hsysO : keyO.toSystem = some sysO
[1987] open  hckO : keyO.check = true
[1988] open  hwO : keyO.wireOk = true
[1989] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[1990] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[1991] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1992] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1993] open (local)  WF : ℕ
[1994] open (local)  WO : ℕ
[1995] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[1996] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[1997] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[1998] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[1999] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2000] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2001] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[2002] open (local)  WI : Bool → ℕ
[2003] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2004] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2005] open  {vkBytesO} : ByteArray
[2006] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2007] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2008] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2009] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2010] open  hsrcO : LO.base.source = prepO.environment.source
[2011] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2012] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2013] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2014] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2015] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2016] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2017] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[2018] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[2019] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2020] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2021] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2022] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2023] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2024] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2025] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2026] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2027] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2028] open  vkDigest : Address
[2029] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2030] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2031] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2032] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2033] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2034] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2035] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2036] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2037] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2038] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2039] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2040] open (local)  i : Fin 7
[2041] open (local)  i : Fin (7 + 1)
[2042] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2043] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2044] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2045] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2046] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2047] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2048] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2049] open  {Node} : Type
[2050] open  {NS} : ℕ
[2051] open  hS : setup.QueryBound NS
[2052] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[2053] open  root : K × A → Node
[2054] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2055] open  hcol : Refine.Range.Collision64 xs
[2056] open (local)  a : e₁.fst = e₂.fst
[2057] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2058] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2059] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2060] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2061] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2062] open  hlen : cb.size < 2 ^ 35
[2063] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2064] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2065] open (local)  a : x = vkA
[2066] open (local)  a : x = cb
[2067] open  {leafOd} : StarkWire.Digest32Words
[2068] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2069] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2070] open  hfit : leafNode.2.2.size < 2 ^ 40
[2071] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2072] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2073] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2074] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2075] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2076] open (local)  a : (read m).isSome = true
[2077] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2078] open (local)  {d} : ℕ
[2079] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2080] open (local)  {od} : StarkWire.Digest32Words
[2081] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2082] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2083] open  {bytesV} : ByteArray
[2084] open  {equationsV} : Json
[2085] open  {rootsV} : List String
[2086] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2087] open  {limitsV} : Ix.Kernel.Admission.Limits
[2088] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2089] open  {frV} : IxCC.AiurBackend.Driver.Front
[2090] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2091] open  {envV?} : Option IxCC.Ixon.V3.Env
[2092] open  {rootIdxV} : ℕ
[2093] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2094] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2095] open  {fuelEraseV} : Bool
[2096] open  {fuelEraseMinV} : ℕ
[2097] open  {deadFieldEraseV} : Bool
[2098] open  {constFoldV} : Bool
[2099] open  {partialEvalTargetedV} : Bool
[2100] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2101] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[2102] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2103] open  {manifestRootV} : IxCC.Src.CId
[2104] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2105] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2106] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2107] open  {bindSlopeV} : ℕ
[2108] open  {bindSlackV} : ℕ
[2109] open  {maxDepthV} : ℕ
[2110] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2111] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2112] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2113] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2114] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2115] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2116] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2117] open  hsysA : kA.toPinnedSystem = some sysA
[2118] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2119] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[2120] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[2121] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[2122] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[2123] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[2124] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2125] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2126] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2127] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[2128] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2129] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2130] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[2131] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[2132] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2133] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[2134] open (local)  {fslots} : ℕ
[2135] open (local)  {slots} : ℕ
[2136] open (local)  {width} : ℕ
[2137] open (local)  _hfslots : 32 ≤ fslots
[2138] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2139] open (local)  _hwidth : 32 ≤ width
[2140] open (local)  {W_aux} : Type
[2141] open (local)  [inst] : Fintype W_aux
[2142] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2143] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2144] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2145] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[2146] open (local)  {Q} : ℕ
[2147] open (local)  {NvF} : ℕ
[2148] open (local)  {NvV} : ℕ
[2149] open (local)  {NvA} : ℕ
[2150] open (local)  {NvO} : ℕ
[2151] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2152] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2153] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2154] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2155] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2156] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2157] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2158] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2159] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2160] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2161] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2162] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2163] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2164] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2165] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2166] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2167] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2168] open (local)  m : ℕ
[2169] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2170] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2171] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2172] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2173] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2174] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2175] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[2176] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2177] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2178] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2179] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2180] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2181] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2182] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2183] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2184] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2185] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2186] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2187] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2188] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2189] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2190] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2191] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2192] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2193] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2194] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2195] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2196] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2197] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2198] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2199] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2200] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2201] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2202] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2203] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2204] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2205] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2206] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2207] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2208] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2209] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2210] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2211] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2212] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2213] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2214] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2215] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2216] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2217] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[2218] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2219] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2220] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2221] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2222] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2223] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2224] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2225] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2226] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2227] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2228] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2229] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2230] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2231] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2232] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[2233] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2234] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2235] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2236] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2237] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2238] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2239] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2240] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2241] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2242] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2243] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2244] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2245] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2246] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2247] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2248] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2249] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2250] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2251] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2252] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2253] open  {rA} : Cryptix.CertiFRI.P3.Digest
[2254] open  hkey : kA.preprocessedCommit = some #[rA]
[2255] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2256] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2257] open (local)  a : x = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[2258] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2259] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2260] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2261] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2262] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2263] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2264] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2265] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2266] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2267] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2268] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[2269] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2270] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2271] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2272] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2273] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[2274] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2275] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2276] open  hwO : keyO.key.wireOk = true
[2277] open  hrwO : keyO.randomizerWidth < 65536
[2278] open  hmlO : keyO.minLogDegree < 65536
[2279] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2280] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[2281] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2282] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2283] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[2284] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2285] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2286] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2287] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[2288] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2289] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2290] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[2291] open (local)  a : keyO.toSystem = some sysO
[2292] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2293] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2294] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2295] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2296] open  Vview : IxVM.Refinement.View
[2297] open  seeds : List Address
[2298] open  AxHolds : Address → Address → Prop
[2299] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2300] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2301] open  LiteralClassOf : Address → Address → Prop
[2302] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2303] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2304] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2305] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2306] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2307] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2308] open  shardCount : ℕ → ℕ
[2309] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2310] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2311] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2312] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2313] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[2314] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2315] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2316] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[2317] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2318] open  {rejectInactive} : Bool
[2319] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2320] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2321] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2322] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2323] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2324] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2325] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2326] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2327] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2328] open  {view} : IxVM.Refinement.View
[2329] open  {hashedBlobs} : List ByteArray
[2330] open  {refs} : List ByteArray
[2331] open  {b₀} : Address
[2332] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2333] open  {Dep} : Address → Address → Prop
[2334] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[2335] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2336] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2337] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2338] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2339] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2340] open (local)  i : Fin 0
[2341] open (local)  predKey : ByteArray
[2342] open (local)  hsz : predKey.size < 2 ^ 64
[2343] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2344] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2345] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2346] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2347] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2348] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2349] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2350] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2351] open (local)  cb : Fin (0 + 1) → ByteArray
[2352] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2353] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2354] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2355] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2356] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2357] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2358] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2359] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2360] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2361] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2362] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2363] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2364] open (local)  cb : Fin (7 + 1) → ByteArray
[2365] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2366] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2367] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2368] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2369] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2370] open  {m} : ℕ
[2371] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2372] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2373] open (local)  i : Fin m
[2374] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2375] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2376] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2377] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2378] open (local)  vkDig : Fin (m + 1) → ByteArray
[2379] open (local)  cb : Fin (m + 1) → ByteArray
[2380] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2381] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2382] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2383] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2384] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2385] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2386] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2387] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2388] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2389] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2390] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2391] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2392] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2393] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2394] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2395] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2396] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2397] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2398] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2399] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2400] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2401] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2402] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2403] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2404] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2405] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2406] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2407] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2408] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2409] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2410] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2411] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2412] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2413] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2414] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2415] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2416] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2417] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2418] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2419] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2420] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2421] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2422] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2423] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2424] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2425] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2426] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2427] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2428] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2429] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2430] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2431] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2432] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2433] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2434] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2435] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2436] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2437] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2438] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2439] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2440] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2441] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2442] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2443] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2444] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2445] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2446] open (local)  {Nv} : ℕ
[2447] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2448] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2449] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2450] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2451] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[2452] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2453] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2454] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2455] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2456] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2457] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2458] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2459] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2460] open  {q} : ℕ
[2461] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2462] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2463] open  {δ} : ℝ
[2464] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2465] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[2466] open  {q'} : ℕ
[2467] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2468] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2469] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2470] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2471] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2472] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2473] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2474] open  {budget} : ℕ
[2475] open  {κ} : ℝ
[2476] open  {ε} : ℝ
[2477] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2478] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2479] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2480] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2481] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2482] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2483] open  cost : c.total q ≤ n
[2484] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2485] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2486] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2487] open  loss : δ + ε ≤ κ
[2488] open (local)  a : j ≥ i
[2489] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[2490] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2491] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2492] open (local)  q' : ℕ
[2493] open (local)  δ : ℝ
[2494] open (local)  a : δ < 1
[2495] open  m : ℕ
[2496] open  hm2 : 2 ≤ m
[2497] open  hdvd : m ∣ 2 ^ 32
[2498] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2499] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2500] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2501] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2502] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2503] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2504] open  queries : n ^ 2 ≤ 2 ^ 125
[2505] open  err : δ < 1 / 512
[2506] open (local)  q : ℕ
[2507] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2508] open  V : Type u_1
[2509] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[2510] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2511] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2512] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2513] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2514] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2515] open  fixed : cL.sys.FixedOk
[2516] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[2517] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2518] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2519] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2520] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2521] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2522] open  cap : n ≤ 2 ^ 64
[2523] open  costL : cL.total Q ≤ n
[2524] open  costO : cO.total Q ≤ n
[2525] open  d : Ix.Cert.IxVMBridge.Digest8
[2526] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2527] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2528] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2529] open  queries : n ^ 2 ≤ 2 ^ 127
[2530] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2531] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2532] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2533] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2534] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2535] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2536] open  cap : n ^ 2 ≤ 2 ^ 123
[2537] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2538] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2539] open  queries : n ≤ 2 ^ 61
[2540] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2541] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2542] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2543] open  fixed : c.sys.FixedOk
[2544] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[2545] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2546] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2547] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2548] open  fit : c.Fits budget
[2549] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2550] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2551] open  cost : c.total budget ≤ n
[2552] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2553] open  err : κ < 1 / 512
[2554] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2555] open  cost : c.total Q ≤ n
[2556] open  {tot} : ℝ
[2557] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2558] open  hsys : key.toPinnedSystem = some c.sys
[2559] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2560] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2561] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2562] open  queries : n ≤ 2 ^ 60
[2563] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2564] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2565] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2566] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2567] open  PO : Cryptix.CertiFRI.Stark.Profile
[2568] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[2569] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[2570] open  hwO : kO.wireOk = true
[2571] open  hckO : kO.check = true
[2572] open  hksO : kO.toSystem = some sysO
[2573] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2574] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2575] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2576] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2577] open  hmO : outerProg.Matches prepO
[2578] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2579] open  hfindO : prepO.find? outerProg.entry = some selO
[2580] open  hresO : selO.resolved.name = outerProg.entry
[2581] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2582] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2583] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2584] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2585] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2586] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2587] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2588] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2589] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2590] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2591] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2592] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2593] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2594] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2595] open  hwO : kO.key.wireOk = true
[2596] open  hrwO : kO.randomizerWidth < 65536
[2597] open  hmlO : kO.minLogDegree < 65536
[2598] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2599] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2600] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[2601] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2602] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2603] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2604] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2605] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2606] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2607] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2608] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2609] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2610] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2611] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2612] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2613] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2614] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2615] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2616] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2617] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2618] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2619] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2620] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2621] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2622] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2623] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2624] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2625] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2626] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2627] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2628] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2629] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2630] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2631] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2632] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2633] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2634] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[2635] open  preO : Cryptix.CertiFRI.Stark.Preset
[2636] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[2637] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[2638] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2639] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2640] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2641] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2642] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2643] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2644] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2645] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2646] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2647] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2648] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[2649] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[2650] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2651] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2652] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2653] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2654] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2655] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2656] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2657] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2658] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2659] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2660] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2661] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2662] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2663] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2664] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2665] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2666] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2667] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2668] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2669] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2670] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2671] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2672] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2673] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2674] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2675] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2676] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2677] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2678] open  {extNames} : Fin (m + 1) → String
[2679] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2680] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2681] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2682] open  vkDig : Fin (m + 1) → ByteArray
[2683] open  cb : Fin (m + 1) → ByteArray
[2684] open  hvk0 : (vkDig 0).size = 32
[2685] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2686] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2687] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2688] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2689] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2690] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2691] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2692] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2693] open (local)  i : Fin (m + 1)
[2694] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (AddressV05.blake3Pure (cb i)).hash
[2695] open (local)  a : cb = cb✝ i
[2696] open  {fuels} : Fin k → ℕ
[2697] open  {extNames} : Fin k → String
[2698] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2699] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2700] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2701] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2702] open  vkDig : Fin k → ByteArray
[2703] open  cb : Fin k → ByteArray
[2704] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2705] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2706] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2707] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2708] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2709] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2710] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[2711] open (local)  i : Fin k
[2712] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2713] open (local)  i : Fin 3
[2714] open (local)  i : Fin (3 + 1)
[2715] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2716] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2717] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2718] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2719] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2720] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2721] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2722] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2723] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2724] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2725] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2726] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2727] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2728] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2729] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2730] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2731] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2732] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2733] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2734] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2735] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2736] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2737] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2738] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2739] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2740] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2741] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2742] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2743] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2744] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2745] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2746] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2747] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2748] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2749] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[2750] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2751] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2752] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2753] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2754] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2755] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2756] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2757] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2758] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2759] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2760] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[2761] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[2762] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2763] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[2764] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2765] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2766] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2767] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2768] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2769] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2770] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2771] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2772] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2335
[2773] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 3
[2774] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 36338859297996800
[2775] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2776] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2777] open (local)  a : rows.length ≤ 2 ^ 39
[2778] open  hsz : key.size < 2 ^ 64
[2779] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2780] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2781] open  key : ByteArray
[2782] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2783] open  hm : Refine.Outer.NarrowCW.Matches prep
[2784] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2785] open  hsrc : LO.base.source = prep.environment.source
[2786] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2787] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2788] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2789] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2790] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2791] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2792] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2793] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2794] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2795] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2796] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2797] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2798] open (local)  i : Fin 8
[2799] open  {predKey} : ByteArray
[2800] open  hsz : predKey.size < 2 ^ 64
[2801] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2802] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2803] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2804] open  hsrc : L.base.source = prep.environment.source
[2805] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2806] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2807] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2808] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2809] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2810] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2811] open  hname : R.name = sel.resolved.name
[2812] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2813] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2814] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2815] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2816] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2817] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2818] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2819] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2820] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2821] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2822] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2823] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2824] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2825] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2826] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2827] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2828] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2829] open  h64 : Refine.Lenient.SampleBound 64 calls
[2830] open  cb₀ : ByteArray
[2831] open  hcb₀ : cb₀.size < 2 ^ 35
[2832] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[2833] open (local)  a : cb = cb₀
[2834] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2835] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2836] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2837] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2838] open  vkDig₀ : ByteArray
[2839] open  hvk32 : vkDig₀.size = 32
[2840] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[2841] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash
[2842] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2843] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2844] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2845] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2846] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2847] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2848] open  {x} : MultiStark.F
[2849] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2850] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2851] open (local)  a : ZMod.val x = 0
[2852] open  {ms} : StarkWire.BatchMessageList
[2853] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2854] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2855] open  {ws} : StarkWire.NatList
[2856] open  {wv} : Aiur.SourceValue MultiStark.F
[2857] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2858] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2859] open  weights : Refine.RepNatList h ws wv
[2860] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2861] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2862] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2863] open  {name} : String
[2864] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2865] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2866] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2867] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[2868] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2869] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2870] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2871] open  {kb'} : ByteArray
[2872] open  {cb'} : ByteArray
[2873] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2874] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[2875] open  {r0} : ℕ
[2876] open  {r1} : ℕ
[2877] open  {r2} : ℕ
[2878] open  {r3} : ℕ
[2879] open  {r4} : ℕ
[2880] open  {r5} : ℕ
[2881] open  {r6} : ℕ
[2882] open  {r7} : ℕ
[2883] open  {s0} : ℕ
[2884] open  {s1} : ℕ
[2885] open  {s2} : ℕ
[2886] open  {s3} : ℕ
[2887] open  {s4} : ℕ
[2888] open  {s5} : ℕ
[2889] open  {s6} : ℕ
[2890] open  {s7} : ℕ
[2891] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2892] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2893] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2894] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2895] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2896] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[2897] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2898] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[2899] open (local)  a : k.toPinnedSystem = some S
[2900] open  {dV} : StarkWire.Digest32Words
[2901] open  {dA} : StarkWire.Digest32Words
[2902] open  {len} : ℕ
[2903] open  {rowsK} : ℕ
[2904] open  {rowsP} : ℕ
[2905] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2906] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2907] open  hkb : kb.size ≤ 8 * rowsK + 7
[2908] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2909] open  hpb : pb.size ≤ 8 * rowsP + 7
[2910] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2911] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2912] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2913] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2914] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
