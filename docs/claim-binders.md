# Claim binder inventory

507 theorems, 44745 binder occurrences.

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
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 239, 244, 241, 245, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 221, 67, 222, 79, 216, 81, 223–226
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 246, 232–233, 189, 247–250, 182, 251–253, 6, 254, 67–69, 255, 79, 216, 81, 223–224, 256–257
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 206, 258–261, 193, 246, 232–233, 262–267, 79, 216, 81, 223–226
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 206, 193, 208–210, 246, 232–233, 268–270, 263–264, 271, 79, 216, 81, 223–226
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 272–296, 290–291, 297–300, 287–288, 301–303
* `Ix.Cert.Security.guardedArity_soundness_133` — 304–305, 232–233, 306–311, 182, 6, 79, 216, 81, 224, 257
* `Ix.Cert.Security.guardedField_soundness_133` — 304–305, 232–233, 306–310, 182, 6, 79, 216, 81, 224, 257
* `Ix.Cert.Security.guardedMemo_soundness_133` — 304–305, 232–233, 43–44, 54, 312–315, 306–310, 182, 6, 79, 216, 81, 224, 257
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 304–305, 232–233, 306–311, 182, 6, 79, 216, 81, 224, 257
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 304–305, 232–233, 306–311, 182, 6, 79, 216, 81, 224, 257
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 188, 7, 189–190, 19, 39, 21, 316, 23, 317, 25–27, 318–321
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 179, 8, 180–182, 19, 39–41, 21, 183–184, 24–27, 185, 29, 186, 322
* `Ix.HostAdmission.Checked.no_empty_type` — 323–330, 299–300, 331–333
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 323–328
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 334, 324, 335–337, 327, 338–342, 329, 343, 299–300, 331, 344, 333
* `Ix.Kernel.model_exists` — 345–346, 324, 347–350
* `Ix.Kernel.model_exists_cfg` — 345–346, 324, 347–348, 351, 349, 352
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 353–371, 327, 372–383
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 384, 370, 385–388, 327, 389–393, 363, 394–455, 454, 456, 454, 457, 454, 458–460, 454, 461, 459–460, 462–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 481–482, 484, 486–491
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 384, 370, 385–388, 327, 389–393, 363, 394–398, 492–493, 401–423, 494, 425–455, 454, 456, 454, 457, 454, 458–460, 454, 461, 459–460, 462–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 481–482, 484, 486–491
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 370, 495–510, 363–364, 511, 422, 512, 144, 513–516, 139–141, 145, 517–538, 393, 539–545, 428–437, 159, 546–559, 150, 560–576, 55, 577–592, 442–453, 593–598, 454–455, 454, 456, 454, 457, 454, 458–460, 454, 461, 459–460, 462–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 481–482, 484, 486–491
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 346, 324, 599, 135, 600–610
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 611–615, 510, 616–618, 364, 619–656
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 398, 657, 54, 628–630, 658–661, 638–640, 662–663, 530, 664–670, 668, 671–676, 670, 677–684
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 611–613, 615, 510, 616–618, 364, 619–630, 685, 632–640, 686–687, 643, 688–691, 648–652, 692–694
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 398, 695–707, 705–706, 708–709, 696–707, 705–706, 708–709
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 398, 657, 54, 628–630, 658–659, 695, 661, 638–640, 662–663, 530, 664–667, 686, 710, 643, 711–712, 690–691, 648, 713–719
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 611–613, 615, 510, 616, 720, 356, 525, 369, 628–629, 721–732
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 398, 733, 696–707, 705–706, 708–709, 696–707, 705–706, 708–709
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 734–738, 327, 739–749, 746, 750–753, 294–295, 742–747, 754–760, 294–295, 761, 299–300
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 762, 54, 763, 575–576, 764–765, 144, 766–768, 246, 232, 769, 193, 770–775, 190, 263, 189, 247–248, 776–781, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 55, 762, 54, 763, 575–576, 764–765, 144, 766–768, 246, 232, 769, 193, 770–775, 190, 263, 189, 247–248, 776–779, 786–787, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 370, 788–834, 53, 835–856, 6, 79, 857, 81, 223, 858–863
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 370, 864–865, 788–817, 866–867, 820–834, 53, 835–851, 868–869, 854–856, 6, 79, 857, 81, 223, 858–863
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–783
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 660, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–783
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–783
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 660, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–783
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–783
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 660, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–783
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 660, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 660, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 660, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 346, 324, 55, 892, 762, 54, 893–894, 575–576, 764–765, 767, 875, 144, 895, 768, 246, 232, 769, 193, 770–772, 896, 879, 190, 263, 189, 247–248, 776, 880–882, 897–898, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891
* `IxVM.Refinement.Endpoint.circuitComposed` — 144, 899–901, 141, 902–903, 145, 904–921, 176, 922, 178
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 144, 899–901, 141, 902–903, 145, 904–921, 176, 922, 178
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 144, 899–901, 141, 902–903, 145, 904–921, 176, 922, 178
* `Refine.Aggr.ChildObserved.single` — 923–925, 657, 926–933, 932, 934–938, 935–940, 937, 941, 937, 941–943, 932, 944–946, 932, 947–949, 937, 950–954, 935, 955, 937–938, 956–961, 945, 962, 956, 963, 945, 964–966, 960, 967, 945, 962, 965, 968, 960, 967, 945, 962, 965, 969, 960, 967, 945, 962, 965, 970, 960, 967, 945, 962
* `Refine.Aggr.FixedActive.result` — 971–978, 925, 979–983
* `Refine.Aggr.FixedAllowed.entry_blob` — 984–1001, 925, 1002–1032
* `Refine.Aggr.FixedBatch.body` — 971, 1033–1035, 925, 1036, 980, 1037–1045, 1044, 1046, 1044, 1047, 1044, 1048, 1044, 1049, 1044, 1050, 1044, 1051, 1044, 1052
* `Refine.Aggr.FixedBatch.calculations` — 971, 923, 1033, 925, 979–980, 1053–1054
* `Refine.Aggr.FixedBatch.canonical` — 923, 1055, 1033, 1056–1059
* `Refine.Aggr.FixedBatch.canonical_size` — 1060, 1033, 1061
* `Refine.Aggr.FixedBatch.entry` — 971, 1062, 924, 1055, 925, 1036, 980, 1037–1038, 1063, 930–933, 932, 934–938, 935–940, 937, 941, 937, 941–943, 932, 944–946, 932, 947–949, 937, 950–954, 935, 955, 937–938, 956–961, 945, 962, 956, 963, 945, 964–966, 960, 967, 945, 962, 965, 968, 960, 967, 945, 962, 965, 969, 960, 967, 945, 962, 965, 970, 960, 967, 945, 962, 1064–1066, 1044, 1067–1069, 1044, 1070
* `Refine.Aggr.FixedBatch.extract` — 971, 923, 1071, 54, 1072–1073, 985, 1074–1075, 925, 1036, 980, 1076–1080, 1044–1045, 1044, 1046, 1044, 1047, 1044, 1048, 1044, 1049, 1044, 1050, 1044, 1051, 1044, 1052, 1044, 1067, 1064–1066, 1081–1083, 1044, 1070, 1084–1088
* `Refine.Aggr.FixedBatch.pinned` — 923, 1055, 1033, 972, 1056–1059, 1089–1092
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 923, 972, 1093–1094
* `Refine.Aggr.FixedBinding.bridge` — 971, 1062, 1073, 984–985, 1074, 924–925, 979–980, 1095–1099, 1080, 1044, 1100
* `Refine.Aggr.FixedBinding.catalog` — 971, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1098, 1102, 1080, 1044, 1103, 1044, 1104
* `Refine.Aggr.FixedBinding.cross` — 971, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1098, 1105, 1080, 1044, 1103, 1044, 1104
* `Refine.Aggr.FixedBinding.discharge` — 971, 1106, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1098, 1107, 1080, 1044, 1103, 1044, 1104
* `Refine.Aggr.FixedBinding.dynamic` — 971, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1098, 1108, 1080, 1044, 1109, 1044, 1100, 1044, 1100
* `Refine.Aggr.FixedBinding.eval` — 971, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1098, 1110, 1080, 1044, 1103, 1044, 1104
* `Refine.Aggr.FixedBudget.extract` — 971, 923, 972, 1071, 54, 1072–1073, 985, 1074–1075, 925, 1036, 980, 1111–1112, 1089, 1091, 1077–1080, 1044–1045, 1044, 1046, 1044, 1047, 1044, 1048, 1044, 1049, 1044, 1050, 1044, 1051, 1044, 1052, 1044, 1067, 1064–1066, 1113, 1088
* `Refine.Aggr.FixedBudget.result` — 971, 923, 972, 1033, 925, 979, 1114, 980, 1115–1116, 1112, 1089, 1117, 1041, 1118–1120
* `Refine.Aggr.FixedChallenge.transcript` — 923, 1055, 972, 1033, 971, 1121, 1112, 1089, 1057, 1122, 1058, 1118, 1123–1126, 925, 979, 1114, 1127–1135, 1119, 1136–1138
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1139–1144, 45, 1145–1148, 61, 1149–1155
* `Refine.Aggr.FixedChildBridge.of_leaf` — 923, 1156–1158, 47–48, 1159, 824, 1160–1164, 1088, 1165
* `Refine.Aggr.FixedChildBridge.of_recursive` — 923, 45, 1156–1158, 47–48, 1166–1167, 1160, 61, 1168–1176
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1139–1144, 1167, 45, 1157–1158, 1147–1148, 1177–1180
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 304, 1055, 1060, 1181–1184
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 304, 1055, 1060, 1181–1183, 1185
* `Refine.Aggr.FixedClaims.leaf` — 925, 1186–1187, 1036, 980, 1188, 924, 1189, 971, 54, 1055, 1075, 1190–1195, 1078, 1196–1204
* `Refine.Aggr.FixedClaims.recursive` — 925, 1186–1187, 1036, 980, 1188, 924, 1189, 971, 1156–1157, 1205, 1072, 1206–1207, 1075, 1208–1209, 1190–1191, 1210–1213, 1192–1193, 1214–1215, 1194, 1038, 1195, 1216–1221, 1201, 1222–1229, 1087, 1230–1231
* `Refine.Aggr.FixedComp.result` — 971, 1232–1233, 925, 1036, 980, 1234–1255, 924, 1256–1259
* `Refine.Aggr.FixedDispatch.leaf` — 971, 1062, 1072, 925, 1036, 980, 54, 1073, 985, 1074–1075, 1260–1261, 1195, 1078, 1262–1263, 1044, 1264, 1064–1066, 1044, 1070
* `Refine.Aggr.FixedDispatch.recursive` — 971, 1156–1157, 1072, 1075, 925, 1036, 980, 1260, 1038, 1195, 1216–1218, 1265–1267, 1087, 1230–1231
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268, 1158, 980, 1269–1270, 1044, 1109, 1044, 1100
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 971, 923, 45, 1156–1158, 980, 47–48, 1166, 1159, 1167, 824, 1160, 61, 1161, 1168, 1162, 1169–1170, 1163, 1171–1172, 1271–1272, 1174, 1088, 1165, 1175–1176
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 971, 1158, 980, 1273–1275, 1044, 1109, 1044, 1100, 1276–1277
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1278–1280
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268, 1158, 1281, 1269, 1282–1284
* `Refine.Aggr.FixedEntry.result` — 971, 1074, 1101, 924–925, 979–980, 1285–1286, 1044, 1100
* `Refine.Aggr.FixedEval.result` — 971, 1287–1288, 1239, 1289–1293, 924–925, 1036, 980, 1294–1297
* `Refine.Aggr.FixedExecution.calls` — 971, 923, 1055, 972, 1033, 980, 1298, 1112, 1089, 1299, 1118, 1080, 1300–1301
* `Refine.Aggr.FixedExecution.extract` — 971, 923, 972, 1071, 54, 1072–1073, 985, 1074–1075, 925, 1036, 980, 1298, 1112, 1089, 1091, 1077–1080, 1044–1045, 1044, 1046, 1044, 1047, 1044, 1048, 1044, 1049, 1044, 1050, 1044, 1051, 1044, 1052, 1044, 1067, 1064–1066, 1302–1303, 1088
* `Refine.Aggr.FixedFingerprint.result` — 971, 1288, 1239, 1289, 1304, 1287, 657, 1305–1309, 924–925, 979–980, 1310–1313, 1296, 1314–1317
* `Refine.Aggr.FixedInputs.pull` — 971–972, 1287, 1318, 925, 979, 1075, 980, 1319–1323
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 971, 925, 1036, 1133, 924, 1071, 1324–1327
* `Refine.Aggr.FixedLimbs.result` — 971, 1328, 925, 979, 1075, 980, 1329–1330
* `Refine.Aggr.FixedLoader.load_sys_one` — 1062, 1073, 924–925, 1036, 980, 1331, 1263, 1332–1333
* `Refine.Aggr.FixedLogup.result` — 971, 1287, 1304, 657, 1334–1335, 1288, 1239, 1244, 1336–1337, 1306, 925, 1246–1255, 1338, 1291, 1339, 1256, 1340–1354, 924, 1036, 980, 1355–1362
* `Refine.Aggr.FixedLookup.lookup` — 971–972, 1287, 1318, 925, 979, 1075, 980, 1363, 1321–1322, 1364
* `Refine.Aggr.FixedMaps.circuit` — 971, 925, 979, 1075, 980, 1318, 972, 1365–1367
* `Refine.Aggr.FixedMeta.read` — 971–973, 1318, 1234, 925, 979–980, 1075, 1368–1380, 1367, 1381–1391
* `Refine.Aggr.FixedNode.circuit` — 971–973, 1318, 1234, 925, 979, 1075, 980, 1392, 1380, 1367
* `Refine.Aggr.FixedNode.reads` — 971–972, 1287–1288, 1393–1394, 1318, 925, 979, 1075, 980, 1395–1396
* `Refine.Aggr.FixedOodLoop.result` — 971–972, 1397–1409, 1242, 1240–1241, 1244, 1410–1411, 1248, 1254, 1412–1421, 924–925, 1036, 1133, 1422–1438
* `Refine.Aggr.FixedPair.pair` — 971, 1439–1440, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1441–1442, 1080, 1044, 1103, 1044, 1104
* `Refine.Aggr.FixedPair.structural` — 971, 1439–1440, 1062, 1073, 984–985, 1074, 1101, 924–925, 979–980, 1441, 1443, 1080, 1044, 1103, 1044, 1104
* `Refine.Aggr.FixedPair.wrap` — 971, 1106, 1062, 1073, 984–985, 1074, 924–925, 979–980, 1444, 1441, 1445, 1044, 1100, 1277, 1446–1448
* `Refine.Aggr.FixedParent.child` — 971, 923, 972, 1156–1157, 1072, 1075, 925, 979–980, 1449, 1112, 1089, 1091, 1450–1456, 1080, 1300
* `Refine.Aggr.FixedParent.covered_miss_le` — 121, 1457, 26, 1458
* `Refine.Aggr.FixedParent.extract` — 971, 923, 972, 1157–1158, 925, 979–980, 924, 1459, 1449, 1112, 1089, 1091, 1454, 1460–1461, 1080, 1300, 1044, 1100, 1462–1465
* `Refine.Aggr.FixedParent.of_replay` — 971, 923, 972, 1157–1158, 925, 979, 924, 980, 1466–1467, 1044, 1100, 1462–1465
* `Refine.Aggr.FixedPinLoop.result` — 971, 973–974, 1468–1469, 1114, 1470, 924–925, 979–980, 1471–1476
* `Refine.Aggr.FixedPinRows.result` — 971–974, 1477, 975, 1478, 976, 1128, 925, 979–980, 1479–1482
* `Refine.Aggr.FixedPolicy.extract` — 971, 923, 972, 1071, 54, 1072–1073, 985, 1074–1075, 925, 1036, 980, 1483, 1112, 1089, 1091, 1077–1080, 1044–1045, 1044, 1046, 1044, 1047, 1044, 1048, 1044, 1049, 1044, 1050, 1044, 1051, 1044, 1052, 1044, 1067, 1064–1066, 1082, 1484, 1088
* `Refine.Aggr.FixedPolicy.tableFacts` — 971–972, 980, 1033, 925, 979, 923, 1485, 1038, 1056, 1089, 1486, 1053
* `Refine.Aggr.FixedPolicy.widths` — 971–972, 980, 1033, 925, 979, 1487, 1041, 1053, 1488
* `Refine.Aggr.FixedPrep.merkle` — 971, 925, 979, 1189, 980, 1489–1491
* `Refine.Aggr.FixedPrep.result` — 971, 925, 979, 1189, 980, 1489–1491
* `Refine.Aggr.FixedRangeEntry.child` — 971, 1156–1157, 925, 979, 924, 980, 1072, 1492, 1216–1218, 1493, 1266–1267, 1044, 1100, 1087, 1230–1231
* `Refine.Aggr.FixedRangeEntry.join` — 971, 1156–1157, 925, 979, 924, 1101, 980, 1492, 1216–1218, 1494, 1266–1267, 1044, 1495, 1044, 1496, 1044, 1100, 1087, 1230–1231, 1044, 1100, 1087, 1230–1231, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100
* `Refine.Aggr.FixedRangeEntry.leaf` — 971, 925, 979, 924, 1101, 980, 1497–1498, 1324, 1492, 1499–1501, 1266, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100
* `Refine.Aggr.FixedRangeEntry.output` — 971, 925, 979, 924, 1101, 980, 1492, 1502, 1080
* `Refine.Aggr.FixedRangeEntry.root` — 971, 1156–1157, 925, 979, 924, 1101, 980, 1324, 1492, 1499, 1503, 1216–1218, 1504, 1266–1267, 1044, 1495, 1044, 1100, 1087, 1230–1231, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100, 1044, 1100
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 121, 1457, 26, 1458
* `Refine.Aggr.FixedRangeExecution.extract` — 971, 923, 972, 1157–1158, 925, 979, 924, 980, 1505, 1466, 1300, 1044, 1100, 1462–1465
* `Refine.Aggr.FixedRangeExecution.of_replay` — 971, 923, 972, 1157–1158, 925, 979, 924, 980, 1505, 1466–1467, 1044, 1100, 1462–1465
* `Refine.Aggr.FixedRangeLeaf.verify` — 971, 923, 972, 980, 979, 1506–1508, 1191, 1509, 1114, 1127, 1470, 1129–1132, 1510–1511, 1112, 1089, 1512–1519, 1080, 1300, 1520–1522, 1044, 1100, 1044, 1100
* `Refine.Aggr.FixedRangeTree.join` — 923, 972, 1156–1158, 1523–1526, 1524–1534
* `Refine.Aggr.FixedRangeTree.leaf` — 923, 972, 1156–1158, 1535
* `Refine.Aggr.FixedRangeTree.reconstruct` — 923, 972, 1156–1157, 1506, 1536–1545, 1520–1521
* `Refine.Aggr.FixedRangeTree.result` — 923, 972, 1156–1158, 1112, 1089, 1057, 1091, 1546, 1524–1526, 1547–1550, 1174, 1088
* `Refine.Aggr.FixedRecursive.extract_lenient` — 971, 1062, 1205, 1072, 924, 1551, 925, 1208, 1036, 1212–1213, 1552, 1038, 1553–1555, 1227–1228, 1556–1557, 930–933, 932, 934–938, 935–940, 937, 941, 937, 941–943, 932, 944–946, 932, 947–949, 937, 950–954, 935, 955, 937–938, 956–961, 945, 962, 956, 963, 945, 964–966, 960, 967, 945, 962, 965, 968, 960, 967, 945, 962, 965, 969, 960, 967, 945, 962, 965, 970, 960, 967, 945, 962
* `Refine.Aggr.FixedRecursive.extract_pinned` — 971, 1062, 1205, 1072, 924, 1551, 925, 1208, 1036, 1212–1213, 1552, 1038, 1553–1555, 1227–1229, 1556–1558, 1087, 1230
* `Refine.Aggr.FixedRecursive.result` — 971, 1205, 1072, 924–925, 1208, 1036, 1212–1213, 1552, 1156–1157, 1038, 1216, 1219, 1555, 1227–1229, 1556–1557, 1559–1561, 1087, 1230–1231
* `Refine.Aggr.FixedRomPull.result` — 971–972, 1287, 1318, 925, 979, 1075, 980, 1562–1567
* `Refine.Aggr.FixedRoots.facts` — 971–972, 1318, 973, 1234–1235, 1568, 1380, 1569
* `Refine.Aggr.FixedRoots.result` — 971, 1287, 1304, 657, 1288, 1570, 1239, 1289, 1345, 1244, 1412, 1420, 924–925, 979–980, 1571–1572, 1339, 1573–1576, 1296, 1577
* `Refine.Aggr.FixedSamples.bound` — 980, 1578–1581, 924–925, 1036, 1582–1585
* `Refine.Aggr.FixedSamples.covered_failure_le` — 121, 1457, 26, 1458
* `Refine.Aggr.FixedSamples.failure` — 980, 1586, 1066, 1587–1588, 1066, 1589
* `Refine.Aggr.FixedSamples.twoRejected` — 1147, 980, 1590, 1586
* `Refine.Aggr.FixedShard.result` — 657, 971–972, 1397, 1591–1594, 1240–1241, 1595, 1478, 1114, 1596–1600, 1128, 924–925, 1036, 980, 1601–1621
* `Refine.Aggr.FixedShardLoop.shards` — 971, 923, 1055, 1033, 980, 1622, 1299, 1301, 925, 979, 1114, 1470, 1128, 1132, 1129–1131, 1623, 1075, 1133, 1624–1633
* `Refine.Aggr.FixedSplit.result` — 971–973, 1634, 1401, 974, 1478, 925, 979, 977–978, 1470, 1599, 1127, 980, 1635–1641
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 971, 923, 45, 972, 1167, 824, 1268, 1642
* `Refine.Aggr.FixedTraversal.extract_range` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268–1269, 1643–1645, 1158, 1646–1648, 1174, 1649–1654
* `Refine.Aggr.FixedTraversal.extract_tree` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268–1269, 1643–1645, 1158, 1655, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1663–1665
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1666
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 971, 923, 972, 1167, 1667–1671
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1663, 1672–1675, 1044, 1100, 1676, 1520–1521, 1524–1526, 1524–1526, 1677–1682
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268–1269, 1643–1644, 1158, 1683–1684, 1647–1648, 1174, 1088, 1685, 1651–1654
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1663, 1672–1674, 1686–1688, 1044, 1100, 1676
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 923, 47–48, 824, 1158, 1148, 1153
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268–1269, 1643–1645, 1506, 1689–1690
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1663, 1672, 1691–1692
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1663, 1672, 1693
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1167, 1157–1158, 1148, 1694
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1167, 824, 1695, 1157–1158, 1148, 1696
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 971, 923, 45, 972, 1167, 1268, 1643–1645, 1158, 1663, 1672, 1697
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 971, 923, 45, 972, 47–48, 1166, 1159, 1167, 824, 1268–1269, 1643–1644, 1698–1700, 1174
* `Refine.Aggr.FixedVerifiedNode.extract` — 1701, 923, 972, 54, 47–48, 52–53, 50–51, 1139–1144, 1147, 45, 1645, 1702–1705, 1505, 1449, 1112, 1089, 1091, 1706–1707, 594, 1708, 596–598, 1709–1711, 178, 1712–1713, 1044, 1100, 1462–1465
* `Refine.Aggr.FixedVerifier.acceptance` — 971, 923, 1055, 972, 1033, 980, 925, 979, 1298, 1112, 1089, 1091, 1299, 1118, 1080, 1053, 1714, 1300–1301, 1088
* `Refine.Aggr.FixedVerifier.extract` — 971, 923, 972, 1071, 54, 1072–1073, 985, 1074–1075, 925, 1036, 980, 1449, 1112, 1089, 1091, 1077–1080, 1044–1045, 1044, 1046, 1044, 1047, 1044, 1048, 1044, 1049, 1044, 1050, 1044, 1051, 1044, 1052, 1044, 1067, 1064–1066, 1302, 1088
* `Refine.Aggr.FixedVerifier.gates` — 971, 923, 972, 1071, 54, 1072–1073, 985, 1074–1075, 925, 1036, 980, 1449, 1112, 1089, 1091, 1077–1080, 1267, 1715, 233, 1716–1718, 1088, 1719
* `Refine.Aggr.FixedVerifier.ood` — 971–972, 1397, 1720, 1401–1409, 1242, 1240–1241, 1244, 1410–1411, 1248, 1254, 1412–1421, 924–925, 1036, 1133, 1422–1438
* `Refine.Aggr.FixedVerifier.output` — 923, 1055, 1033, 54, 1552, 1075, 1299, 1721–1724
* `Refine.Aggr.FixedVerifier.shards` — 971, 923, 1055, 972, 1033, 980, 925, 979, 1725–1726, 1112, 1089, 1299, 1118, 1080, 1300, 1053, 1727, 1591, 1318, 1593, 1478, 1114, 1470, 1597, 1600, 1598–1599, 1128, 924–925, 979, 1133, 1728, 1624, 1729–1739, 1481, 1740
* `Refine.Aggr.FixedWeights.weights` — 971–972, 980, 925, 1036, 1075, 1741–1745
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1753–1754, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1753–1754, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1753–1754, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 384, 346, 324, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1753–1754, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891, 862–863
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1753–1754, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891, 862–863
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1753–1754, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891, 862–863
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 384, 346, 324, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 247–248, 776–779, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891, 862–863
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 384, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 830, 1758–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1167, 824, 1645, 1157, 1777, 1644, 43–44, 1160, 1778–1786
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1167, 824, 1645, 1787, 1644, 43–44, 1788–1790, 1781–1786
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1167, 824, 1791, 1645, 1787, 1644, 43–44, 1792–1793, 1790, 1794
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1167, 824, 1645, 1147, 1644, 1795–1801, 1160, 1802, 1778, 1803–1807, 1804–1806, 1808, 1782–1786, 1782–1786, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 384, 370, 101–102, 1878, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1861, 1864, 1879, 1865–1868, 1174, 1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1864, 1879, 1865–1868, 1174, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 384, 370, 101–102, 1878, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1861, 1864, 1879, 1865–1868, 1174, 1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1864, 1879, 1865–1868, 1174, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 384, 370, 101–102, 1880, 104, 1881, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1858–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 384, 370, 1882–1888, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1858–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 384, 370, 1882–1888, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1858–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 384, 370, 1882–1888, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1858–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 384, 346, 324, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809, 1889, 464, 471–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 384, 346, 324, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809, 1889, 464, 471–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 1869, 74–77, 1870–1871, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 384, 370, 101–102, 1880, 104, 1881, 49, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 71–77, 1890, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1880, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1897, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 123, 101–102, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 384, 370, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1898, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 384, 370, 1882–1888, 49, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 71–77, 1890, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 1882–1888, 67–70, 67–69, 1857, 71–77, 1896, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 384, 370, 101–102, 1880, 104, 1881, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1880, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 123, 101–102, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 384, 370, 101–102, 1898, 104, 1899, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1898, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 384, 370, 1882–1888, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 1882–1888, 67–70, 67–69, 1857, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1645, 1156–1157, 1181, 1902–1908
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1645, 1909
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1645, 47–48, 52–53, 50–51, 1139–1144, 1147, 45, 1702–1704, 1910
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1645, 43–44, 1157–1158, 1911–1916
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1645, 47–48, 52–53, 50–51, 1139–1144, 1147, 45, 43–44, 1702–1704, 1917–1919, 1910, 1920–1922, 1916
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1139–1142, 45, 43–44, 1923–1924, 1702–1704, 1917–1919, 1925–1926, 1926–1928, 1920–1922, 1916, 1929–1930, 87, 1931–1932, 1782–1786
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1157–1158, 1911
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1167, 824, 1157–1158, 43–44, 1933, 1147, 1934, 1644, 1935–1938, 1782–1786
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1167, 43–44, 370, 55, 1939–1940, 829, 832, 875, 830, 1941–1942, 824, 46, 48, 53, 1845–1848, 1943, 1893, 66, 64, 1852, 1894–1895, 495, 1944–1954, 26, 1955–1960, 88–90, 1872, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1645, 1157–1158, 1911
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1645, 1961, 47–48, 1962–1968, 1147, 1969–1973
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1645, 1961, 47–48, 1962, 1969–1970
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 6, 71–77, 1990, 79, 1991, 81, 1992–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 384, 370, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 6, 96, 72–77, 2003, 79, 1991, 81, 1992–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 6, 71–77, 1990, 79, 1991, 81, 1992, 1994–1995, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 6, 96, 72–77, 2003, 79, 1991, 81, 1992, 1994–1995, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1898, 104, 1899, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 6, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1990, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1897, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 6, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 2003, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2027, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 6, 2028–2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 71–77, 1990, 79, 1991, 81, 1992, 1994–1995, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2027, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 6, 2028–2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 96, 72–77, 2003, 79, 1991, 81, 1992, 1994–1995, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2027, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 2037–2038, 2028–2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2039–2040, 71–77, 1990, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2027, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2037–2038, 2028–2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2033, 594, 2034, 596–598, 2035–2036, 2039–2040, 96, 72–77, 2003, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 495, 1953, 2048, 1945, 2049–2051, 1954, 26, 1955, 2052
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 121, 1457, 26, 1458
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 121, 1457, 26, 1458
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 121, 1457, 26, 1458
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1147, 1537, 2053–2055
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 971, 923, 45, 972, 47–48, 53, 1166, 1159, 1167, 824, 1268, 370, 1269, 55, 1939–1940, 829, 832, 875, 830, 1941–1942, 1845–1848, 1943, 1893, 66, 1852, 1894, 2056, 1643–1645, 1158, 1655, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057–2058, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 971, 923, 45, 972, 47–48, 53, 1166, 1159, 1167, 824, 1268, 370, 1269, 55, 1939–1940, 829, 832, 875, 830, 1941–1942, 1845–1848, 1943, 1893, 66, 1852, 1894, 2056, 1796, 1800, 2059, 1055, 2060–2062, 1643–1644, 1158, 2063, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057–2058, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 2064–2065
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 923, 47–48, 53, 824, 370, 55, 1939–1940, 829, 832, 875, 830, 1941–1942, 1845–1848, 1943, 1893, 66, 1161, 1852, 1894, 2056, 2066–2070, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809, 2071, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1834, 2072, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 2073, 1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 2073, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 971, 923, 45, 972, 47–48, 52–53, 50–51, 1139–1142, 1166, 1159, 1167, 824, 1268, 1923–1924, 1269, 62–63, 2074, 1925–1926, 2075, 1926, 2076–2080, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 923, 1055, 1060, 54, 1715, 233, 1716–1717, 1056, 2081, 1721, 1718–1719
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 864, 788–811, 813–816, 866–867, 817, 2120–2125, 1981–1982, 2126–2127, 2007–2013, 2128–2130, 101–102, 1880, 104, 2131–2162
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2120–2125, 2128, 101–102, 1880, 104, 2131–2161, 2163
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2120–2125, 2128, 123, 101–102, 1897, 2132–2161, 2164
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2120–2125, 2128, 101–102, 1898, 104, 2165, 2132–2161, 2166
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2120–2125, 2128, 2132–2149, 2167, 2150, 2168, 2152–2158, 2169, 2160–2161, 2170–2171
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2121, 2124, 2172–2175, 2007–2008, 2176, 2010–2012, 2177–2180, 2132–2136, 2181, 2138–2140, 2182–2184, 2144–2145, 2147, 2185–2187, 2155, 2188–2191
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 2122, 2121, 2125, 2124, 2172–2175, 2007–2008, 2176, 2010–2012, 2177–2180, 101–102, 1880, 104, 2131–2136, 2192, 2138–2140, 2193–2195, 2144–2145, 2148, 2147, 2185, 2196–2198, 2156, 2155, 2188, 2199–2202
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 2122, 2121, 2125, 2124, 2172–2175, 2007–2008, 2176, 2010–2012, 2177–2180, 123, 101–102, 1897, 2132–2136, 2192, 2138–2140, 2193–2195, 2144–2145, 2148, 2147, 2185, 2196–2198, 2156, 2155, 2188, 2199–2201, 2203
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 2122, 2121, 2125, 2124, 2172–2175, 2007–2008, 2176, 2010–2012, 2177–2180, 101–102, 1898, 104, 2165, 2132–2136, 2192, 2138–2140, 2193–2195, 2144–2145, 2148, 2147, 2185, 2196–2198, 2156, 2155, 2188, 2199–2201, 2204
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 2122, 2121, 2125, 2124, 1981–1982, 2126–2127, 2007–2013, 2128–2130, 2132–2136, 2192, 2138–2140, 2205–2207, 2144–2145, 2148, 2147, 2149, 2167, 2208–2210, 2156, 2155, 2157, 2211–2215
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 384, 370, 865, 2082–2099, 2216–2217, 2102–2108, 2218–2219, 829, 832, 2220, 830, 2221, 833–834, 53, 835–839, 2222–2223, 843–845, 847–848, 2224–2228, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 2122, 2121, 2125, 2124, 1981–1982, 2126–2127, 2007–2013, 2128–2130, 2132–2136, 2192, 2138–2140, 2205–2207, 2144–2145, 2148, 2147, 2149, 2167, 2208–2210, 2156, 2155, 2157, 2211–2215
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2121, 2124, 2132–2136, 2229, 2138–2140, 2230–2232, 2144–2145, 2147, 2167, 2233, 2155, 2234–2236
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2121, 2124, 1981–1982, 2126–2127, 2007–2013, 2128–2130, 2132–2136, 2237, 2138–2140, 2238–2240, 2144–2145, 2149, 2147, 2241–2242, 2157, 2155, 2243–2246
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 384, 346, 324, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 765, 767, 875, 144, 876, 768, 246, 232, 769, 193, 770–772, 2247, 879, 190, 263, 189, 2248, 776, 880–882, 2249–2250, 6, 79, 216, 81, 224, 783
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1795–1796, 47–48, 1167, 824, 1797–1800, 1644, 1147, 2251–2253, 1055, 2061, 2254–2255, 1782–1786, 1782–1786, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 2256, 2065
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1167, 824, 1157–1158, 1911, 2257–2258
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1167, 2259, 1918–1919, 1645, 2260–2262
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 370, 206, 258–259, 1979, 261, 1980–1989, 43–44, 47, 1167, 55, 1939–1940, 829, 832, 875, 830, 1941–1942, 824, 46, 48, 53, 1845–1848, 1943, 1893, 66, 64, 1852, 1894–1895, 2263–2265, 77, 2266, 79, 216, 81, 1993, 224, 2267, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 370, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 43–44, 47, 1167, 55, 1939–1940, 829, 832, 875, 830, 1941–1942, 824, 46, 48, 53, 1845–1848, 1943, 1893, 66, 64, 1852, 1894–1895, 2263–2265, 77, 2266, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 239, 2280, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 1869, 74–77, 2281, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 1869, 74–77, 2281, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2283–2284, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 239, 2285, 241, 2286–2288, 242, 2289–2292, 1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 239, 2280, 241, 2286–2288, 242, 2289–2291, 2293, 1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 384, 370, 2294–2295, 1884–1886, 2296, 1888, 2297–2310, 102, 206, 258–259, 1979, 261, 1980–1989, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1858–1862, 2311, 1864–1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862, 2311, 1864–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 206, 258–259, 1979, 261, 1980–1989, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1979, 261, 1980–1989, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1880, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 258–259, 1979, 261, 1980–1989, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1979, 261, 1980–1989, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 1882–1888, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 206, 258–259, 1979, 261, 1980–1989, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1979, 261, 1980–1989, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1880, 96, 72–77, 1901, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 258–259, 1979, 261, 1980–1989, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1979, 261, 1980–1989, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 1882–1888, 96, 72–77, 1901, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 384, 370, 101–102, 206, 258–259, 1979, 261, 1980–1989, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258–259, 1979, 261, 1980–1989, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1858–1869, 74–77, 1870, 1877, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 71–77, 1896, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 96, 72–77, 1901, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1880, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 1882–1888, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1896, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 101–102, 1880, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 1882–1888, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1901, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 384, 370, 101–102, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1856, 6, 67–70, 67–69, 1857–1869, 74–77, 1870–1871, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 67–70, 67–69, 1857–1869, 74–77, 1870, 1877, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258–261, 2004, 1980–1982, 2006–2013, 2312, 1985, 2313–2315, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258–261, 2004, 1980–1982, 2006, 2316, 2312, 1985, 2313–2315, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1716, 2317, 206, 258–259, 2318, 261, 2004, 1980–1982, 2127, 2007–2013, 2312, 1985, 2319, 2314–2315, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2004, 208–210, 1980–1982, 2127, 2320–2322, 2312, 1985, 2323, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2004, 208–209, 2005, 1981–1982, 2006, 2316, 2014–2016, 1985, 2017–2018, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2004, 208–209, 2005, 1981–1982, 2127, 2007–2013, 2020, 2015–2016, 1985, 2017–2018, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2004, 208–209, 2005, 1981–1982, 2127, 2320, 2020, 2015–2016, 1985, 2017–2018, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1869, 74–77, 1870, 1877, 79, 2022, 81, 2023, 1998, 2024–2025, 2001, 2026, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 258–259, 1979, 261, 1980–1989, 101–102, 1880, 104, 1881, 49, 57, 2324, 71–73, 2263–2265, 77, 2325, 79, 216, 81, 1993, 224, 2267, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 258–259, 1979, 261, 1980–1989, 2326–2332, 49, 57, 2324, 71–73, 2263–2265, 77, 2325, 79, 216, 81, 1993, 224, 2267, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 384, 370, 206, 258–259, 1979, 261, 1980–1989, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 48, 53, 1849–1851, 66, 1853, 1875–1876, 49, 2333, 2324, 71–73, 2263–2265, 77, 2325, 79, 216, 81, 1993, 224, 2267, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 258–259, 1979, 261, 1980–1989, 101–102, 1880, 104, 1881, 2334, 96, 72–73, 2263–2265, 77, 2325, 79, 216, 81, 1993, 224, 2267, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 258–259, 1979, 261, 1980–1989, 2326–2332, 2334, 96, 72–73, 2263–2265, 77, 2325, 79, 216, 81, 1993, 224, 2267, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 384, 370, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 48, 53, 1849–1851, 66, 1853, 1875–1876, 49, 2333, 2324, 71–73, 2263–2265, 77, 2335, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 384, 370, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 47, 2334, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 48, 53, 1849–1851, 66, 1853, 1875–1876, 96, 72–73, 2263–2265, 77, 2335, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 101–102, 1880, 104, 1881, 49, 57, 2324, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2263–2265, 77, 2335, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 2326–2332, 49, 57, 2324, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2263–2265, 77, 2335, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 101–102, 1880, 104, 1881, 2334, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2263–2265, 77, 2335, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 206, 2004, 208–209, 2005, 1981–1982, 2019, 1984, 2020, 2015–2016, 1985, 2017–2018, 2326–2332, 2334, 213–218, 88, 2021, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2263–2265, 77, 2335, 79, 216, 81, 224, 226, 2268, 87–88, 2269, 90, 2270, 88, 2269, 92–93, 2270, 88, 2269, 2271
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 101–102, 1880, 104, 1881, 49, 57, 2324, 2336–2339, 2339–2342, 2339–2341, 2343, 71–73, 2344–2346, 77, 2347, 79, 216, 81, 1993, 224, 2267, 226, 2348–2351, 87–88, 2352, 90, 2353, 88, 2352, 92–93, 2353, 88, 2352, 2354–2355
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 101–102, 1898, 104, 1899, 49, 57, 2324, 2336–2339, 2339–2342, 2339–2341, 2343, 71–73, 2344–2346, 77, 2347, 79, 216, 81, 1993, 224, 2267, 226, 2348–2351, 87–88, 2352, 90, 2353, 88, 2352, 92–93, 2353, 88, 2352, 2354–2355
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 2326–2332, 49, 57, 2324, 2336–2339, 2339–2342, 2339–2341, 2343, 71–73, 2344–2346, 77, 2347, 79, 216, 81, 1993, 224, 2267, 226, 2348–2351, 87–88, 2352, 90, 2353, 88, 2352, 92–93, 2353, 88, 2352, 2354–2355
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 101–102, 1880, 104, 1881, 2334, 2336–2339, 2339–2342, 2339–2341, 2343, 96, 72–73, 2344–2346, 77, 2347, 79, 216, 81, 1993, 224, 2267, 226, 2348–2351, 87–88, 2352, 90, 2353, 88, 2352, 92–93, 2353, 88, 2352, 2354–2355
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 2326–2332, 2334, 2336–2339, 2339–2342, 2339–2341, 2343, 96, 72–73, 2344–2346, 77, 2347, 79, 216, 81, 1993, 224, 2267, 226, 2348–2351, 87–88, 2352, 90, 2353, 88, 2352, 92–93, 2353, 88, 2352, 2354–2355
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 48, 53, 1849–1851, 66, 1853, 1875–1876, 49, 2333, 2324, 2356–2357, 2338, 2039, 2039, 2340–2342, 2039, 2340–2341, 2343, 71–73, 2358–2360, 77, 2361, 79, 216, 81, 1993, 224, 2267, 226, 2348, 2362–2364, 87–88, 2365, 90, 2366, 88, 2365, 92–93, 2366, 88, 2365, 2367–2368
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 48, 53, 1849–1851, 66, 1853, 1875–1876, 101–102, 1898, 104, 1899, 49, 2333, 2324, 2369–2371, 2338, 2372, 2372, 2340–2342, 2372, 2340–2341, 2343, 71–73, 2373–2375, 77, 2376, 79, 216, 81, 1993, 224, 2267, 226, 2348, 2377–2379, 87–88, 2380, 90, 2381, 88, 2380, 92–93, 2381, 88, 2380, 2382–2383
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 48, 53, 1849–1851, 66, 1853, 1875–1876, 2326–2332, 49, 2333, 2324, 2369–2371, 2338, 2372, 2372, 2340–2342, 2372, 2340–2341, 2343, 71–73, 2373–2375, 77, 2376, 79, 216, 81, 1993, 224, 2267, 226, 2348, 2377–2379, 87–88, 2380, 90, 2381, 88, 2380, 92–93, 2381, 88, 2380, 2382–2383
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 864, 788–811, 813–816, 866–867, 817, 101–102, 1880, 104, 2131–2136, 2384, 2138–2140, 2385, 2206, 2386, 2144–2148, 2387–2389, 2154–2156, 2390–2393
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 864, 788–811, 813–816, 866–867, 817, 123, 101–102, 1897, 2132–2136, 2384, 2138–2140, 2385, 2206, 2386, 2144–2148, 2387–2389, 2154–2156, 2390–2392, 2394
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 864, 788–811, 813–816, 866–867, 817, 101–102, 1898, 104, 2395, 2132–2136, 2384, 2138–2140, 2385, 2206, 2386, 2144–2148, 2387–2389, 2154–2156, 2390–2392, 2396
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 2120–2121, 2126, 2123–2124, 1980–1983, 2397–2398, 2129–2130, 2132–2136, 2399, 2138–2140, 2400, 2206, 2401, 2144–2147, 2149, 2402–2404, 2154–2155, 2157, 2405–2408
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 2120–2121, 2126, 2123–2124, 1981–1982, 2127, 2007–2013, 2128–2130, 2132–2136, 2399, 2138–2140, 2400, 2206, 2401, 2144–2147, 2149, 2402–2404, 2154–2155, 2157, 2405–2407, 2409
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2122, 2121, 2125, 2124, 2128, 101–102, 1880, 104, 2131–2136, 2192, 2138–2140, 2205–2207, 2144–2145, 2148, 2147, 2149, 2208, 2410, 2210, 2156, 2155, 2157, 2211, 2411, 2213, 2412
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 384, 370, 865, 2082–2099, 2216–2217, 2102–2108, 2218–2219, 829, 832, 2220, 830, 2221, 833–834, 53, 835–839, 2222–2223, 843–845, 847–848, 2224–2228, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2122, 2121, 2125, 2124, 2128, 101–102, 1880, 104, 2131–2136, 2192, 2138–2140, 2205–2207, 2144–2145, 2148, 2147, 2149, 2208, 2410, 2210, 2156, 2155, 2157, 2211, 2411, 2213, 2412
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2122, 2121, 2125, 2124, 2128, 123, 101–102, 1897, 2132–2136, 2192, 2138–2140, 2205–2207, 2144–2145, 2148, 2147, 2149, 2208, 2410, 2210, 2156, 2155, 2157, 2211, 2411, 2213, 2413
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1839–1840, 47, 52, 50, 1167, 1841–1843, 2116–2119, 1981–1982, 2126–2127, 2007–2013, 2129–2130, 2122, 2121, 2125, 2124, 2128, 101–102, 1898, 104, 2395, 2132–2136, 2192, 2138–2140, 2205–2207, 2144–2145, 2148, 2147, 2149, 2208, 2410, 2210, 2156, 2155, 2157, 2211, 2411, 2213, 2414
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1981–1982, 2126, 2006–2013, 2415, 2129–2130, 2121, 2124, 2132–2136, 2237, 2138–2140, 2238–2240, 2144–2145, 2149, 2147, 2241, 2416, 2157, 2155, 2243, 2417–2418
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1981–1982, 2126–2127, 2007–2013, 2128–2130, 2121, 2124, 2132–2136, 2237, 2138–2140, 2238–2240, 2144–2145, 2149, 2147, 2241, 2416, 2157, 2155, 2243, 2417, 2419
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 1981–1982, 2126–2127, 2007–2013, 2128–2130, 2121, 2124, 2132–2136, 2237, 2138–2140, 2238–2240, 2144–2145, 2149, 2147, 2241–2242, 2157, 2155, 2243–2245, 2420
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 384, 370, 788–811, 813–819, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–851, 2421–2422, 2132–2136, 2423, 2138–2140, 2424, 2239, 2425, 2144–2147, 2426–2427, 2154–2155, 2428–2431
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 384, 370, 788–800, 2120, 801–811, 813–817, 2123, 818–819, 2082–2110, 829–830, 2111, 832–834, 53, 2121, 835–839, 2112–2113, 842–845, 847–851, 2124, 2421–2422, 2132–2136, 2423, 2138–2140, 2424, 2239, 2425, 2144–2147, 2432–2433, 2154–2155, 2428–2430, 2434
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 384, 370, 788–811, 813–819, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–851, 2421–2422, 2132–2136, 2423, 2138–2140, 2424, 2239, 2425, 2144–2147, 2426–2427, 2154–2155, 2428–2430, 2435
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 384, 370, 788–800, 2120, 801–811, 813–817, 2123, 818–819, 2082–2110, 829–830, 2111, 832–834, 53, 2121, 835–839, 2112–2113, 842–845, 847–851, 2124, 2421–2422, 2132–2136, 2423, 2138–2140, 2424, 2239, 2425, 2144–2147, 2432–2433, 2154–2155, 2428–2430, 2436
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 384, 370, 788–811, 813–819, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–851, 2421–2422, 2132–2136, 2423, 2138–2140, 2424, 2239, 2425, 2144–2147, 2426, 2437, 2154–2155, 2428, 2438–2439
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 384, 370, 788–800, 2120, 801–811, 813–817, 2123, 818–819, 2082–2110, 829–830, 2111, 832–834, 53, 2121, 835–839, 2112–2113, 842–845, 847–851, 2124, 2421–2422, 2132–2136, 2423, 2138–2140, 2424, 2239, 2425, 2144–2147, 2432, 2440, 2154–2155, 2428, 2438, 2441
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 248, 776–779, 1753–1754, 2132–2136, 2442, 2138–2140, 2443, 2231, 2444, 2144–2145, 2445–2449
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 2450, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 248, 776–779, 180, 1753–1754, 2132–2136, 2442, 2138–2140, 2443, 2231, 2444, 2144–2145, 2445, 2451, 2447–2448, 2452
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 2450, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 248, 776–779, 180, 1753–1754, 2132–2136, 2442, 2138–2140, 2443, 2231, 2444, 2144–2145, 2445, 2451, 2447, 2453–2455
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 765, 767, 875, 144, 876, 768, 246, 232, 2450, 769, 193, 770–772, 2247, 879, 190, 263, 189, 248, 776, 880–882, 180, 2249–2250, 2132–2136, 2442, 2138–2140, 2443, 2231, 2444, 2144–2145, 2445, 2451, 2447, 2453–2454, 2456
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 765, 144, 1751, 767–768, 246, 232, 769, 193, 770–772, 1752, 878, 775, 190, 263, 189, 248, 776–779, 1753–1754, 2132–2136, 2442, 2138–2140, 2443, 2231, 2444, 2144–2145, 2445–2447, 2453–2454, 2457
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2458–2463
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2458–2459, 2462, 2460–2461, 2464
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2458–2459, 2465, 2462, 2460–2461, 2466–2467
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2458–2462, 2468, 2467, 2469
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2458–2459, 2467, 2470–2472
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2458–2459, 2467, 2470–2471
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2458–2459, 2461, 369, 2473, 1335, 2474, 2462, 2475–2485
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2458–2459, 2462, 2461, 369, 2473, 1335, 2474–2484, 2486
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2458, 2470–2471
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2487–2492
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2493–2495, 2487–2489, 2496–2498
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2487–2489, 2496–2498
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2458–2461, 2467, 2499
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2458–2459, 2369, 2467, 2470–2471, 2500–2501
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 369, 2462, 2502–2503
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2458, 2470–2471
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2458, 2470–2471, 2504–2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2458, 26, 369, 2462, 2475, 2506, 324, 43–44, 2507, 54–55, 2508–2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2458, 26, 369, 2462, 2475, 2506, 324, 43–44, 2507, 54–55, 2508–2519, 2527, 2521–2525, 2528, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2458, 26, 369, 2462, 2475, 2506, 324, 43–44, 2507, 54–55, 2508–2514, 2529–2532, 2516, 2518, 2533–2534, 2521–2523, 2535–2536, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2458, 26, 369, 2462, 2475, 2506, 324, 43–44, 2507, 54–55, 2508–2514, 2529–2532, 2516, 2518, 2533, 2537, 2521–2523, 2535–2536, 2538, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2458, 26, 2506, 324, 43–44, 246, 54–55, 2473, 1335, 2475, 2508, 2539–2540, 2511–2512, 2541–2546, 2523, 2547–2548, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2458, 26, 369, 2462, 2506, 324, 43–44, 246, 54–55, 2473, 2508, 2539–2540, 2511–2512, 2541–2545, 2520, 2549, 2523, 2547, 2550, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2458, 26, 369, 2474, 2506, 324, 43–44, 246, 54–55, 2473, 2508, 2539–2540, 2511–2512, 2541–2545, 2502, 2549, 2551, 2523, 2547, 2552, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2458, 26, 369, 2506, 324, 43–44, 246, 54–55, 2508, 2539–2540, 2511–2512, 2541–2545, 2520, 2553, 2523, 2547, 2554–2555, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2458, 26, 369, 2474, 2506, 324, 43–44, 246, 54–55, 2473, 2508, 2539–2540, 2511–2512, 2541–2542, 189, 2556–2558, 2544, 2534, 2549, 2523, 2547, 2559, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2458, 26, 369, 2474, 2506, 324, 43–44, 246, 54–55, 2473, 2508, 2539–2540, 2511–2512, 2541–2542, 189, 2556–2558, 2544, 2560, 2549, 2551, 2523, 2547, 2559, 2526
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2458, 26, 369, 2462, 2475, 2506, 324, 43–44, 2507, 54–55, 2508–2518, 2561, 2480, 2523, 2562, 2520–2522, 2563–2564, 2526
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 2120, 2123, 2121, 2124, 2565–2566, 1981–1982, 2567–2571, 2130, 2572–2575, 2127, 2009, 2576–2579, 2132–2135, 2580–2581, 2138–2140, 2582–2584, 2144–2147, 2149, 2402, 2585, 2404, 2154–2155, 2586–2591
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 864, 788–811, 813–816, 866–867, 817, 2120, 2123, 2121, 2124, 2565, 2592, 1981–1982, 2567, 2593–2595, 2569–2570, 2596, 2017, 2597, 2573–2575, 2127, 2009, 2576–2579, 2132–2135, 2598, 2581, 2138–2140, 2599, 2583, 2600, 2144–2147, 2149, 2601–2603, 2154–2155, 2586, 2604–2608
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2609, 2132–2135, 2610–2611, 2138–2140, 2612–2614, 2144–2145, 2147, 2615–2617, 2155, 2618–2621
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2121, 2124, 2622, 2132–2135, 2623–2624, 2138–2140, 2625, 2613, 2626, 2144–2145, 2147, 2615, 2627–2628, 2155, 2618, 2629–2631
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 384, 370, 865, 2082–2099, 2216–2217, 2102–2108, 2218–2219, 829, 832, 2220, 830, 2221, 833–834, 53, 835–839, 2222–2223, 843–845, 847–848, 2224–2228, 2121, 2124, 2622, 2132–2135, 2623–2624, 2138–2140, 2625, 2613, 2626, 2144–2145, 2147, 2615, 2627–2628, 2155, 2618, 2629–2631
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2632–2634, 2004, 2566, 1981–1982, 2635, 2570, 2636, 2573–2575, 2127, 2009, 2576–2579, 2132–2135, 2580, 2637, 2138–2140, 2638–2640, 2144–2145, 2147, 2149, 2641–2642, 2155, 2586, 2643–2645
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2632, 2646, 2004, 2592, 1981–1982, 2647, 2570, 2648, 2573–2575, 2127, 2009, 2576–2579, 2132–2135, 2598, 2637, 2138–2140, 2649, 2639, 2650, 2144–2145, 2147, 2149, 2651–2652, 2155, 2586, 2653–2655
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2121, 2124, 2565–2566, 1981–1982, 2567–2571, 2130, 2572–2575, 2127, 2009, 2576–2579, 2132–2135, 2580, 2637, 2138–2140, 2638–2640, 2144–2145, 2147, 2149, 2242, 2241, 2155, 2586, 2656–2657, 2644, 2658
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 384, 370, 865, 2082–2110, 829–830, 2111, 832–834, 53, 835–839, 2112–2113, 842–845, 847–850, 2114–2115, 851, 2121, 2124, 2565, 2592, 1981–1982, 2567, 2593–2595, 2569–2570, 2596, 2017, 2597, 2573–2575, 2127, 2009, 2576–2579, 2132–2135, 2598, 2637, 2138–2140, 2649, 2639, 2650, 2144–2145, 2147, 2149, 2659–2660, 2155, 2586, 2661–2662, 2654, 2663
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 101–102, 1898, 104, 1899, 49, 57, 2665, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 1882–1888, 49, 57, 2665, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 101–102, 1898, 104, 1899, 2665, 2040, 96, 72–77, 2003, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 1882–1888, 2665, 2040, 96, 72–77, 2003, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 1882–1888, 49, 57, 2665, 2673, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 101–102, 1898, 104, 1899, 49, 57, 2674, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 1882–1888, 49, 57, 2674, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 101–102, 1898, 104, 1899, 2674, 2040, 96, 72–77, 2003, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 1882–1888, 2674, 2040, 96, 72–77, 2003, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 1882–1888, 49, 57, 2674, 2673, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1882–1888, 49, 57, 2674, 2040, 71–77, 1990, 79, 2041, 81, 1993, 2042, 2675, 2044–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2369, 2676–2679, 2371, 2680–2693
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1335, 2694–2709, 2692–2693
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 101–102, 1880, 104, 1881, 49, 57, 2037–2040, 71–77, 1990, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 101–102, 1898, 104, 1899, 49, 57, 2037–2040, 71–77, 1990, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 123, 101–102, 1897, 2037–2040, 96, 72–77, 2003, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 1882–1888, 2037–2040, 96, 72–77, 2003, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2710, 2038, 2711–2712, 1869, 74–77, 1870, 1877, 79, 2713, 81, 1993, 2714–2718, 2001, 2719, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2037–2040, 1869, 74–77, 1870, 1877, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2720–2721, 2039–2040, 1869, 74–77, 1870, 1877, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2722–2723, 2039–2040, 1869, 74–77, 1870, 1877, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2720, 2724, 2039–2040, 1869, 74–77, 1870, 1877, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2722, 2725, 2039–2040, 1869, 74–77, 1870, 1877, 79, 2041, 81, 1993, 2042–2046, 2001, 2047, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 2369, 2726, 2038, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 2372, 2691, 1869, 74–77, 1870, 1877, 79, 2727, 81, 1993, 2728–2732, 2001, 2733, 87–91, 88–90, 1872, 1862–1868, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 49, 57, 101–102, 1880, 104, 1881, 2037–2038, 6, 2039–2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667, 2734–2735, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 49, 57, 101–102, 1898, 104, 1899, 2037–2038, 6, 2039–2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667, 2734–2735, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 123, 101–102, 1897, 2037–2038, 6, 2039–2040, 96, 72–77, 2003, 79, 2666, 81, 1992–1993, 2667, 2734–2735, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 1882–1888, 2037–2038, 6, 2039–2040, 96, 72–77, 2003, 79, 2666, 81, 1992–1993, 2667, 2734–2735, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 49, 57, 1882–1888, 2037–2038, 2673, 6, 2039–2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667, 2734–2735, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 1869, 74–77, 1870, 2738, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–259, 1979, 261, 1980–1989, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 1839–1840, 1167, 45, 47, 50, 52, 61–63, 1841–1843, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 1869, 74–77, 1870, 2738, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–90, 94, 94, 1873–1874, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258, 2272–2274, 2005, 1981–1982, 2019, 1984–1986, 2275–2279, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–261, 2004, 1980–1982, 2006–2013, 2312, 1985, 2313–2315, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 258–261, 2004, 1980–1982, 2006–2013, 2312, 1985, 2313–2315, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 1716, 2317, 206, 258–259, 2318, 261, 2004, 1980–1982, 2127, 2007–2013, 2312, 1985, 2319, 2314–2315, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992–1994, 2739, 1996–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1880, 104, 1881, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2006–2016, 1985, 2017–2018, 49, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1848, 57, 1849–1851, 66, 64, 1852–1854, 2736–2737, 6, 71–77, 2740, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1882–1888, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 817, 866–867, 820–822, 206, 2004, 208–209, 2005, 1981–1982, 2127, 2007–2013, 2020, 2015–2016, 1985, 2017–2018, 45, 47, 50, 52, 61–63, 865, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 2736–2737, 6, 96, 72–77, 2741, 79, 1991, 81, 1992, 1994, 2739, 1997–2002, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2742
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 49, 57, 101–102, 1880, 104, 1881, 2743, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 49, 57, 123, 101–102, 1897, 2743, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 49, 57, 101–102, 1898, 104, 1899, 2743, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 864, 788–800, 1974, 802, 1975–1977, 806–815, 1978, 2664, 866–867, 820–822, 6, 49, 57, 1882–1888, 2743, 2040, 71–77, 1990, 79, 2666, 81, 1992–1993, 2667–2669, 1997, 2044, 2670–2671, 2001, 2672, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 101–102, 1880, 104, 1881, 2743, 2040, 71–77, 1990, 79, 2041, 81, 1993, 2042, 2675, 2044–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 123, 101–102, 1897, 2743, 2040, 71–77, 1990, 79, 2041, 81, 1993, 2042, 2675, 2044–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 101–102, 1898, 104, 1899, 2743, 2040, 71–77, 1990, 79, 2041, 81, 1993, 2042, 2675, 2044–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 1746–1747, 404–407, 573–574, 1748–1750, 829–830, 1844, 832, 824, 46, 48, 53, 1845–1851, 66, 64, 1852–1854, 1875–1876, 6, 49, 57, 1882–1888, 2743, 2040, 71–77, 1990, 79, 2041, 81, 1993, 2042, 2675, 2044–2046, 2001, 2047, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 864, 798–800, 2744, 2369, 2745, 49, 47, 50, 52, 48, 51, 53, 824, 55, 2746–2748, 2691, 71–77, 2749, 79, 2750, 81, 1992–1993, 2751–2753, 1997, 2730, 2754–2755, 2001, 2756–2760, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2369, 2745, 49, 47, 50, 52, 48, 51, 53, 824, 55, 2746, 2761–2762, 2691, 71–77, 2749, 79, 2727, 81, 1993, 2728, 2763, 2730–2732, 2001, 2733, 2757–2760, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2369, 2745, 2764–2765, 2371, 2680–2681, 2766–2767, 2372, 2372, 2691–2693
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 2248, 776, 880–889, 6, 79, 216, 81, 224, 783
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 765, 767, 875, 144, 876, 768, 246, 232, 769, 193, 770–772, 2247, 879, 190, 263, 189, 2248, 776, 880–882, 2249–2250, 6, 79, 216, 81, 224, 783
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 765, 767, 875, 144, 876, 768, 246, 232, 769, 193, 770–772, 2247, 879, 190, 263, 189, 247–248, 776, 880–882, 2249–2250, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782–785
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 765, 767, 875, 144, 876, 768, 246, 232, 769, 193, 770–772, 2247, 879, 190, 263, 189, 247–248, 776, 880–882, 2249–2250, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891, 862–863
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 765, 875, 144, 876, 767–768, 246, 232, 769, 193, 770–772, 877–879, 190, 263, 189, 247–248, 776, 880–889, 251–253, 6, 79, 216, 81, 223–224, 782, 890–891, 862–863
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 239, 2280, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2283–2284, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 384, 206, 258–261, 2004, 1980–1982, 2006–2013, 2312, 1985, 2313–2315, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 384, 1716, 2317, 206, 258–259, 2318, 261, 2004, 1980–1982, 2127, 2007–2013, 2312, 1985, 2319, 2314–2315, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 824, 46, 48, 53, 1845–1848, 57, 1892–1893, 66, 64, 1852, 1894–1895, 1759–1760, 6, 71–77, 1896, 79, 2022, 81, 1993, 2023, 2282, 1998, 2024–2025, 2001, 2026, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 384, 370, 971, 923, 45, 972, 47–48, 52–53, 50–51, 1139–1142, 1923–1924, 1166, 1159, 1167, 824, 1268–1269, 62–63, 2074, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 1845–1848, 1892–1893, 66, 1852, 1894, 2056, 1759–1760, 1781, 1926, 2075, 1926, 2768, 2077–2080, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057–2058, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 384, 370, 971, 923, 45, 972, 47–48, 53, 1166, 1159, 1167, 824, 1268–1269, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 1845–1848, 1892–1893, 66, 1852, 1894, 2056, 1759–1760, 1643–1645, 1158, 1655, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057–2058, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 384, 370, 971, 923, 45, 972, 47–48, 53, 1166, 1159, 1167, 824, 1268–1269, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 829, 875, 830, 1891, 832, 1845–1848, 2769, 1850, 1893, 66, 1852, 1894, 2056, 2770–2771, 885–888, 2772, 1643–1645, 1158, 1655, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057, 2773, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 384, 370, 923, 47–48, 53, 824, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 1845–1848, 1892–1893, 66, 1161, 1852, 1894, 2056, 1759–1760, 2066–2070, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809, 2071, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1834, 2072, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 2073, 1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 2073, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 384, 370, 971, 923, 45, 972, 47–48, 53, 1166, 1159, 1167, 824, 1268–1269, 55, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 573–574, 1748, 874, 1757, 829, 832, 875, 830, 1891, 1845–1848, 1892–1893, 66, 1852, 1894, 2056, 1759–1760, 1796, 1800, 2059, 1055, 2060–2062, 1643–1644, 1158, 2063, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057–2058, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 2064–2065
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 384, 370, 971, 923, 45, 972, 47–48, 53, 1166, 1159, 1167, 824, 1268–1269, 385–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 829, 875, 830, 1891, 832, 1845–1848, 2769, 1850, 1893, 66, 1852, 1894, 2056, 2770–2771, 885–888, 2772, 1796, 1800, 2059, 1055, 2060–2062, 1643–1644, 1158, 2063, 1647, 1656, 1174, 1657–1658, 1088, 1659, 1651, 1660, 1653–1654, 1661–1662, 1657–1658, 2057, 2773, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1809–1810, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1811–1816, 1812, 1817, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1824, 329, 343, 1819–1820, 1825, 1814–1816, 1812, 1817, 1826, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1818–1820, 1827–1828, 1821–1824, 329, 343, 1819–1820, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1829, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1830–1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837–1838, 1836, 489–491, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1836, 489–491, 1830–1834, 1837, 1771–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776, 1838, 1836, 489–491, 2064–2065
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 384–388, 327, 389–393, 363, 394–395, 870, 396, 871, 397–398, 872–873, 404–407, 874, 830, 1758, 2770–2771, 885–888, 2772, 1761–1765, 2774–2775, 1768–1772, 1771, 1773, 1771, 1774, 1771, 1775, 1771, 1776
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 207, 2776–2778
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2779, 2776
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2780–2781, 232–233, 2782–2796, 1807
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2797–2800, 232, 2801, 262, 2802–2803, 2788, 2804–2813, 1807
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2814–2816, 2260–2261, 2817–2821, 1807
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2797–2798, 2822–2824, 2260–2261, 2817–2819, 2825–2826, 1807
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2797–2798, 2822–2824, 2260–2261, 2817–2819, 2825–2831
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2832–2834, 2810–2811, 2817–2819, 2835, 2821, 2796, 1807
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2832–2834, 2810–2811, 2817–2819, 2835, 2821, 2827, 2836–2837, 2828–2829, 2838, 2796, 2839, 2831
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2797–2798, 2822–2823, 2840, 2810–2811, 2817–2819, 2841, 2826, 1807
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2797–2798, 2822–2823, 2840, 2810–2811, 2817–2819, 2841, 2826–2829, 2842, 2831, 2843–2845
* `Refine.StarkVerifier.FixedSource.count` — 971, 924–925, 1036, 980, 2846–2849
* `Refine.StarkVerifier.FixedSource.pairs` — 971, 924–925, 1036, 980, 2850, 1127, 2847, 2851–2852
* `Refine.StarkVerifier.FixedSource.rows` — 971, 924–925, 1036, 980, 923, 972, 1181, 2853, 1468, 2854, 1114, 2788, 2847, 2855–2860
* `Refine.StarkVerifier.FixedSource.transfer` — 971, 924–925, 1036, 980, 2861–2862, 2847, 2863–2864
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 923, 1055, 1060, 1056, 2081
* `WireBridge.FixedChild.pinned_of_domain` — 923, 1055, 1060, 1181, 1056, 2081, 2865–2866
* `WireBridge.FixedChild.pinned_of_log23` — 923, 1055, 1060, 1056, 2081, 2867
* `WireBridge.FixedChild.reject_claim_change` — 972, 923, 1055, 1060, 2868–2872
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2873–2888, 923, 1055, 1060, 1181, 2889–2891, 2865, 2892–2897
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2898–2899, 923, 1055, 1060, 1181, 2900–2909, 2865, 2892, 2910–2911, 2893, 2912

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
[244] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[245] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[246] open  {key} : CertiFri.P3.Wire.Key
[247] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[248] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[249] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[250] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[251] open  hbl : key.params.logBlowup = 2
[252] open  hqn : 128 ≤ key.params.numQueries
[253] open  hqpow : key.params.queryPowBits = 20
[254] open (local)  d : CertiFri.P3.Digest
[255] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[256] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[257] open (local)  output : A → ByteArray × ByteArray × ByteArray
[258] open  {Pf} : CertiFri.Stark.Profile
[259] open  {pre} : CertiFri.Stark.Preset
[260] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[261] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[262] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[263] open  hdec : CertiFri.P3.Wire.decodeKey vkBytes = some key
[264] open  hsys : key.toSystem = some sys
[265] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[266] open  hT : CertiFri.Stark.KeyChecks.fixedTraceOk sys T = true
[267] open  hRoot : key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T]
[268] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[269] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[270] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[271] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[272] open  env : Ix.Environment
[273] open  roots : List Ix.Name
[274] open  sub : Ix.Environment
[275] open  ixe : Ixon.Env
[276] open  failures : Ix.Cert.Failures
[277] open  t : Ix.Kernel.RoleTable
[278] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[279] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[280] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[281] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[282] open  a : Ix.Cert.NoFailure failures sub
[283] open  a : Ix.Cert.PublishedRolesBound t ixe
[284] open  a : Ix.Cert.PublishedAgree ixe
[285] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[286] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[287] open (local)  n : Ix.Name
[288] open (local)  ci : Ix.ConstantInfo
[289] open (local)  a : sub.consts.get? n = some ci
[290] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[291] open (local)  a : c ∈ envQ.consts
[292] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[293] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[294] open (local)  V : Type w
[295] open (local)  [inst] : Ix.Kernel.SetTheory V
[296] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[297] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[298] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[299] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[300] open (local)  ρ : Ix.Kernel.BVarIdx → V
[301] open (local)  a : (n, ci) ∈ sub.consts.toList
[302] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[303] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[304] open  {vk} : ByteArray
[305] open  {k₀} : CertiFri.P3.Wire.Key
[306] open  hk₀ : CertiFri.P3.Wire.decodeKey vk = some k₀
[307] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[308] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[309] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[310] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[311] open  hw : CertiFri.Stark.Model.keyWeight sys ≤ 32768
[312] open  {Pub} : Type
[313] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[314] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[315] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[316] open  {advU} : ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[317] open  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[318] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[319] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[320] open  attempt : CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[321] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel sys false (CertiFri.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬CertiFri.Qrom.BatchHasWitness CertiFri.P3.GoldilocksExt3.starkModel sys (attempt a)
[322] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ CertiFri.Stark.Model.statementOk sys (CertiFri.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬CertiFri.Exec.Stark.BatchStatementHoldsBase CertiFri.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[323] open  V : Type u
[324] open  [inst] : Ix.Kernel.SetTheory V
[325] open  {statement} : Ix.HostAdmission.Statement
[326] open  {artifact} : Ixon.Env
[327] open  {limits} : Ix.Kernel.Admission.Limits
[328] open  checked : Ix.HostAdmission.Checked statement artifact limits
[329] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[330] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[331] open (local)  T : V
[332] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[333] open (local)  a : T = Ix.Kernel.SetTheory.empty
[334] open  V : Type v
[335] open  {hash} : ByteArray → Address
[336] open  {binding} : Ix.Kernel.Admission.Binding
[337] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[338] open  {records} : Ix.Kernel.Admission.Records
[339] open  {blobs} : Ix.Kernel.Ingress.Blobs
[340] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[341] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[342] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[343] open (local)  a : ci ∈ env.consts
[344] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[345] open  {md} : Ix.Kernel.Mode
[346] open  V : Type w
[347] open  ev : Ix.Kernel.Evidences md
[348] open  ds : Array (Ix.Kernel.Declaration md)
[349] open  env : Ix.Kernel.Env md
[350] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[351] open  cfg : Ix.Kernel.Cached.FoldConfig
[352] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[353] open  {cfg} : IxCC.Recheck.Config
[354] open  {c} : IxCC.Recheck.Cert
[355] open  {f} : IxCC.Recheck.FrontFir
[356] open  {g} : IxCC.Fir.FunId
[357] open  {view} : IxCC.Correct.View
[358] open  {target} : IxCC.Ixon.Address
[359] open  {rootC} : IxCC.Src.CId
[360] open  {abi} : IxCC.Correct.Abi
[361] open  {shapes} : IxCC.SrcShape.Cert
[362] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[363] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[364] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[365] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[366] open  {prepared} : Aiur.Modules.Prepared modProg
[367] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[368] open  {ns} : List ℕ
[369] open  {n} : ℕ
[370] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[371] open  {env} : IxCC.Ixon.V3.Env
[372] open  {inp} : IxCC.Recheck.Input
[373] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[374] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[375] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[376] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[377] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[378] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[379] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[380] open  hlen : ns.length = abi.arity
[381] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[382] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[383] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[384] open  {profileRows} : Std.HashMap String ℕ
[385] open  {bytes} : ByteArray
[386] open  {equations} : Json
[387] open  {roots} : List String
[388] open  {noInlineAddrs} : List IxCC.Ixon.Address
[389] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[390] open  {fr} : IxCC.AiurBackend.Driver.Front
[391] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[392] open  {env?} : Option IxCC.Ixon.V3.Env
[393] open  {rootIdx} : ℕ
[394] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[395] open  {fuelErase} : Bool
[396] open  {deadFieldErase} : Bool
[397] open  {partialEvalTargeted} : Bool
[398] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[399] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[400] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[401] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[402] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[403] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[404] open  {manifestRoot} : IxCC.Src.CId
[405] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[406] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[407] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[408] open  {compCfg} : Aiur.Optimized.Config
[409] open  {perChipDegreeBudget} : Bool
[410] open  {logBlowup} : ℕ
[411] open  {extDegree} : ℕ
[412] open  {isZk} : Bool
[413] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[414] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2519
[415] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[416] open  {finalGroups} : List (String × List String)
[417] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[418] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[419] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[420] open  {trace} : ByteArray
[421] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[422] open  {bindings} : List (IxCC.Fir.FunId × String)
[423] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[424] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[425] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[426] open  valid : rom.Valid
[427] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 47520892552478720
[428] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[429] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[430] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[431] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[432] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[433] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[434] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[435] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[436] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[437] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[438] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[439] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[440] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[441] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[442] open  {refClaim} : ByteArray
[443] open  {refRoleBytes} : ByteArray
[444] open  {refConstBytes} : ByteArray
[445] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[446] open  {falseAddr} : IxCCAiur.IxVM.Wire.DigestWords
[447] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[448] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[449] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[450] open  hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[451] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[452] open  hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[453] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[454] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × List UInt8
[455] open (local)  a : x ∈ p.consts
[456] open (local)  a : x ∈ p.blobs
[457] open (local)  a : x ∈ p.roles
[458] open (local)  a : x ∈ p.trees
[459] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × ℕ
[460] open (local)  a : x ∈ p.hints
[461] open (local)  a : x ∈ p.advice
[462] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[463] open (local)  a : IxCCAiur.IxVM.claimStoreFrontier (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).index (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w0 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w1 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w2 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w3 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w4 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w5 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w6 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w7 = none
[464] open (local)  a : env.consts = []
[465] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[466] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[467] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[468] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[469] open (local)  a : caps.eta = true
[470] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[471] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[472] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[473] open (local)  hint : Ix.Kernel.ReducibilityHint
[474] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[475] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[476] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[477] open (local)  a : env.find? n = some ci
[478] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[479] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[480] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[481] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[482] open (local)  a : c ∈ env.consts
[483] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[484] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[485] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[486] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[487] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim
[488] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim = refClaim
[489] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw = refRoleBytes
[490] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw' = refConstBytes
[491] open (local)  a : image = refConstBytes
[492] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[493] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[494] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[495] open  {K} : Type
[496] open  [inst] : Field K
[497] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[498] open  β : K
[499] open  γ : K
[500] open  {P0} : IxCC.Fir.Program
[501] open  {P1} : IxCC.Fir.Program
[502] open  {P2} : IxCC.Fir.Program
[503] open  {P3} : IxCC.Fir.Program
[504] open  {P4} : IxCC.Fir.Program
[505] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[506] open  {minFuel} : ℕ
[507] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[508] open  {origOf} : Array IxCC.Fir.FunId
[509] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[510] open  {cert} : IxCC.Fir.Shape.ShapeCert
[511] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[512] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[513] open  prepared : Aiur.Modules.Prepared moduleProg
[514] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[515] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[516] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[517] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[518] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[519] open  {external} : String
[520] open  {entryNm} : String
[521] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[522] open  selected : prepared.find? external = some entry
[523] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[524] open  {root} : IxCC.Fir.FunId
[525] open  {fd} : IxCC.Fir.Fun
[526] open  hfun : P4.fun? root = some fd
[527] open  hsz : root < P4.size
[528] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[529] open  hexp0 : root ∈ P0.exports
[530] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[531] open  hdesc : desc.matches P4 cert root = true
[532] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[533] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[534] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[535] open  {recheckCfg} : IxCC.Recheck.Config
[536] open  {Psrc} : IxCC.Src.Program
[537] open  {recheckCert} : IxCC.Recheck.Cert
[538] open  {front} : IxCC.Recheck.FrontFir
[539] open  {rootAddr} : IxCC.Ixon.Address
[540] open  {srcRoot} : IxCC.Src.CId
[541] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[542] open  hP0 : front.fir = P0
[543] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[544] open  hexpFront : front.fir.exports[rootIdx]? = some root
[545] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[546] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[547] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[548] open  outside : rootMsg.channel ∉ cfg.names
[549] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[550] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[551] open  callableId : String → ℕ
[552] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[553] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[554] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[555] open  romWidths : List ℕ
[556] open  hndRom : romWidths.Nodup
[557] open  logBlowup : ℕ
[558] open  extDegree : ℕ
[559] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[560] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[561] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[562] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[563] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[564] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[565] open  acc : ℕ → ℕ → ℕ → K
[566] open  accInitial : ℕ → K
[567] open  accFinal : ℕ → K
[568] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[569] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[570] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[571] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[572] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[573] open  {bindSlope} : ℕ
[574] open  {bindSlack} : ℕ
[575] open  {ptrSlope} : ℕ
[576] open  {ptrSlack} : ℕ
[577] open  {romDepth} : ℕ
[578] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[579] open  hRowCap : rowCap ≤ 2 ^ 39
[580] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[581] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[582] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[583] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[584] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[585] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[586] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[587] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[588] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[589] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[590] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[591] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[592] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[593] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[594] open (local)  a : a ∈ rom.entries
[595] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[596] open (local)  a : b ∈ rom.entries
[597] open (local)  a : a.1 = b.1
[598] open (local)  a : a.2.length = b.2.length
[599] open  {pB} : IxCCAiur.IxVM.VerifyParams
[600] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[601] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[602] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[603] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[604] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[605] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[606] open  preB : Bool
[607] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[608] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.DigestWords × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[609] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[610] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[611] open  {F} : Type
[612] open  [inst] : Field F
[613] open  [inst] : DecidableEq F
[614] open  {encoder} : IxCC.Fir.FunId
[615] open  {P} : IxCC.Fir.Program
[616] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[617] open  {s} : Aiur.Generic.Source F
[618] open  {skip} : List String
[619] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[620] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[621] open  {ids} : List IxCC.Fir.FunId
[622] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[623] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[624] open  {closed} : List String
[625] open  {extSet} : List String
[626] open  {sub} : List String
[627] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[628] open  {slope} : ℕ
[629] open  {slack} : ℕ
[630] open  {cap} : ℕ
[631] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[632] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[633] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[634] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[635] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[636] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[637] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[638] open  hs : 63 ≤ slope
[639] open  ht : 139 ≤ slack
[640] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[641] open  g : IxCC.Fir.FunId
[642] open  a : g ∈ ids
[643] open  fd : IxCC.Fir.Fun
[644] open  a : P.fun? g = some fd
[645] open  a : g < P.size
[646] open  n : ℕ
[647] open  a : n < cap
[648] open  vs : List IxCC.Fir.Val
[649] open  ws : List (Aiur.SourceValue F)
[650] open  h : Aiur.Heap F
[651] open  r : Aiur.SourceValue F
[652] open  h' : Aiur.Heap F
[653] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[654] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[655] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[656] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[657] open  {fuel} : ℕ
[658] open  {front} : Option IxCC.AiurBackend.Driver.Front
[659] open  {fold} : Bool
[660] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[661] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[662] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[663] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[664] open  a : l.loweredRaw? = some lp
[665] open  a : l.loweredPreFuse? = some run
[666] open  a : l.paramsDesc? = some desc
[667] open  a : l.bigNatPlan.isEmpty = false
[668] open (local)  f : IxCC.Fir.FunId
[669] open (local)  a : f ∉ l.boundFunIds
[670] open (local)  vs : List IxCC.Fir.Val
[671] open (local)  a : f ∈ l.boundFunIds
[672] open (local)  fd : IxCC.Fir.Fun
[673] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[674] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[675] open (local)  d' : ℕ
[676] open (local)  a : d' < cap
[677] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[678] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[679] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[680] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[681] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[682] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[683] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[684] open (local)  a : guard.allowed f vs
[685] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[686] open  f : IxCC.Fir.FunId
[687] open  a : f ∈ ids
[688] open  a : P.fun? f = some fd
[689] open  a : f < P.size
[690] open  d' : ℕ
[691] open  a : d' < cap
[692] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[693] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[694] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[695] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[696] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[697] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[698] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[699] open (local)  a : l.loweredRaw? = some lp
[700] open (local)  a : l.loweredPreFuse? = some run
[701] open (local)  a : l.paramsDesc? = some desc
[702] open (local)  a : l.bigNatPlan.isEmpty = false
[703] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[704] open (local)  a : sp ∈ w.2.2.2.2.2
[705] open (local)  g : IxCC.Fir.FunId
[706] open (local)  a : g ∈ l.boundFunIds
[707] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[708] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[709] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[710] open  a : f ∈ l.boundFunIds
[711] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[712] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[713] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[714] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[715] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[716] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[717] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[718] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[719] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[720] open  {w} : Aiur.Generic.SourceSemantics.World F
[721] open  {vs} : List IxCC.Fir.Val
[722] open  {ws} : List (Aiur.SourceValue F)
[723] open  {h} : Aiur.Heap F
[724] open  {h'} : Aiur.Heap F
[725] open  {r} : Aiur.SourceValue F
[726] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[727] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[728] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[729] open  hf : P.fun? g = some fd
[730] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[731] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[732] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[733] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[734] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[735] open  {exe} : ByteArray
[736] open  {bin} : ByteArray
[737] open  {thm} : ByteArray
[738] open  {eqs} : Option ByteArray
[739] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[740] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[741] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[742] open (local)  args : List (List ℕ)
[743] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[744] open (local)  s₀ : IxCC.X86.ByteEval.State
[745] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[746] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[747] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[748] open (local)  e : IxCC.X86.Exe.Process.Sys
[749] open (local)  a : e ∈ σ
[750] open (local)  s : IxCC.X86.ByteEval.State
[751] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[752] open (local)  a : IxCC.X86.Word
[753] open (local)  a : ¬IxCC.Correct.Writable exe a
[754] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[755] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[756] open (local)  fd : IxCC.X86.Word
[757] open (local)  b : List UInt8
[758] open (local)  r : IxCC.X86.Word
[759] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[760] open (local)  a : fd = 0
[761] open (local)  N : Ix.Kernel.Model V out.t.kenv
[762] open  {front} : IxCC.AiurBackend.Driver.Front
[763] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[764] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[765] open  {groups} : List (String × List String)
[766] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[767] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[768] open  {entryIdx} : ℕ
[769] open  {packageBytes} : ByteArray
[770] open  {sourceBytes} : ByteArray
[771] open  {pinnedPkgDigest} : ByteArray
[772] open  {pinnedVkDigest} : ByteArray
[773] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[774] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[775] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[776] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[777] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[778] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[779] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[780] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[781] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[782] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[783] open (local)  out : A → ByteArray × ByteArray × ByteArray
[784] open (local)  a : work ≤ 2 ^ 60
[785] open (local)  a : work ≤ 2 ^ 80
[786] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[787] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[788] open  {frontF} : IxCC.AiurBackend.Driver.Front
[789] open  {idxF} : ℕ
[790] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[791] open  {ptrSlopeF} : ℕ
[792] open  {ptrSlackF} : ℕ
[793] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[794] open  {groupsF} : List (String × List String)
[795] open  {idF} : String → Except String ℕ
[796] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[797] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[798] open  {entryIdxF} : ℕ
[799] open  {keyF} : CertiFri.P3.Wire.Key
[800] open  {sysF} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[801] open  {packageBytesF} : ByteArray
[802] open  {vkBytesF} : ByteArray
[803] open  {sourceBytesF} : ByteArray
[804] open  {pinnedPkgDigestF} : ByteArray
[805] open  {pinnedVkDigestF} : ByteArray
[806] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[807] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[808] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[809] open  hsysF : keyF.toPinnedSystem = some sysF
[810] open  hdecF : CertiFri.P3.Wire.decodeKey vkBytesF = some keyF
[811] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[812] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[813] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[814] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[815] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[816] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[817] open  hTF : CertiFri.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[818] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[819] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[820] open  hblF : keyF.params.logBlowup = 2
[821] open  hqnF : 128 ≤ keyF.params.numQueries
[822] open  hqpowF : keyF.params.queryPowBits = 20
[823] open  {frontV} : IxCC.AiurBackend.Driver.Front
[824] open  {idxV} : ℕ
[825] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[826] open  {ptrSlopeV} : ℕ
[827] open  {ptrSlackV} : ℕ
[828] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[829] open  {groupsV} : List (String × List String)
[830] open  {idV} : String → Except String ℕ
[831] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[832] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[833] open  {entryIdxV} : ℕ
[834] open  {keyV} : CertiFri.P3.Wire.Key
[835] open  {packageBytesV} : ByteArray
[836] open  {vkBytesV} : ByteArray
[837] open  {sourceBytesV} : ByteArray
[838] open  {pinnedPkgDigestV} : ByteArray
[839] open  {pinnedVkDigestV} : ByteArray
[840] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[841] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[842] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[843] open  hsysV : keyV.toPinnedSystem = some sysV
[844] open  hdecV : CertiFri.P3.Wire.decodeKey vkBytesV = some keyV
[845] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[846] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[847] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[848] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[849] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[850] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[851] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[852] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[853] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[854] open  hblV : keyV.params.logBlowup = 2
[855] open  hqnV : 128 ≤ keyV.params.numQueries
[856] open  hqpowV : keyV.params.queryPowBits = 20
[857] open (local)  adv : ByteArray × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[858] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[859] open (local)  a : ∀ (vks : ByteArray × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[860] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[861] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[862] open (local)  a : work2 ≤ 2 ^ 60
[863] open (local)  a : work2 ≤ 2 ^ 80
[864] open  {rowCapF} : ℕ
[865] open  {rowCapV} : ℕ
[866] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[867] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[868] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[869] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[870] open  {fuelEraseMin} : ℕ
[871] open  {constFold} : Bool
[872] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[873] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[874] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[875] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[876] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[877] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[878] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[879] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[880] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[881] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[882] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[883] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2519
[884] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[885] open  hFuel : fuelEraseMin = 4611686018427387903
[886] open  hFold : constFold = true
[887] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[888] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[889] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 47520892552478720
[890] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[891] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[892] open  {u32D} : ℕ
[893] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[894] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[895] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[896] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[897] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[898] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[899] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[900] open  compiled : Aiur.Optimized.GenericArtifact specialized
[901] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[902] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[903] open  a : cfg.bits ≤ 24
[904] open  a : plan.WellFormedActivation
[905] open  {rom} : Aiur.WidthROM IxVM_A.F
[906] open  a : rom.Valid
[907] open  a : rom.entries.length ≤ 2 ^ 39
[908] open  d : IxVM.Refinement.Digest
[909] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[910] open  {output} : Aiur.WireValue IxVM_A.F
[911] open  {result} : Aiur.Value IxVM_A.F
[912] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[913] open  {root} : Aiur.Circuit.Message IxVM_A.F
[914] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[915] open  a : root.channel ∉ cfg.names
[916] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[917] open  a : rows.length ≤ 2 ^ 39
[918] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[919] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[920] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[921] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[922] open (local)  v : Aiur.SourceValue IxVM_A.F
[923] open  {kb} : ByteArray
[924] open  {r} : Aiur.SourceValue MultiStark.F
[925] open  {h} : Aiur.Heap MultiStark.F
[926] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[927] open (local)  c : StarkWire.U64List
[928] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[929] open (local)  a : StarkWire.u64ListLen c ≤ 18
[930] open (local)  hd : StarkWire.ShardHeader
[931] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[932] open (local)  b : ℕ
[933] open (local)  a : b ∈ hd.active.toL
[934] open (local)  a : b ∈ hd.logDegrees.toL
[935] open (local)  xs : StarkWire.U64List
[936] open (local)  a : xs ∈ hd.claims.toL
[937] open (local)  x : StarkWire.U64Bytes
[938] open (local)  a : x ∈ xs.toL
[939] open (local)  m : StarkWire.BatchMessage
[940] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[941] open (local)  a : x ∈ m.args.toL
[942] open (local)  p : StarkWire.ShardProof
[943] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[944] open (local)  a : b ∈ p.active.toL
[945] open (local)  e : StarkWire.ExtGl
[946] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[947] open (local)  a : b ∈ p.logDegrees.toL
[948] open (local)  c : StarkWire.DigestBytesList
[949] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[950] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[951] open (local)  bo : StarkWire.BatchMultiOpening
[952] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[953] open (local)  xss : StarkWire.U64ListList
[954] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[955] open (local)  a : xs ∈ xss.toL
[956] open (local)  d : StarkWire.DigestBytes
[957] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[958] open (local)  st : StarkWire.CommitPhaseMultiStep
[959] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[960] open (local)  es : StarkWire.ExtGlList
[961] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[962] open (local)  a : e ∈ Refine.ProofDes.extsL es
[963] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[964] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[965] open (local)  ess : StarkWire.ExtGlListList
[966] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[967] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[968] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[969] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[970] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[971] open  {s} : Aiur.Generic.Source MultiStark.F
[972] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[973] open  {C} : StarkWire.SysCircuitList
[974] open  {I} : StarkWire.OptIdxList
[975] open  {A} : StarkWire.NatList
[976] open  {av} : Aiur.SourceValue MultiStark.F
[977] open  {idv} : Aiur.SourceValue MultiStark.F
[978] open  {prv} : Aiur.SourceValue MultiStark.F
[979] open  {t} : Aiur.Heap MultiStark.F
[980] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[981] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[982] open  ha : Refine.RepNatList h A av
[983] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[984] open  {vi} : Aiur.SourceValue MultiStark.F
[985] open  {ai} : Aiur.SourceValue MultiStark.F
[986] open  {aidx} : Aiur.SourceValue MultiStark.F
[987] open  {vb} : Aiur.SourceValue MultiStark.F
[988] open  {dh} : Aiur.SourceValue MultiStark.F
[989] open  {vpd} : Aiur.SourceValue MultiStark.F
[990] open  {addr1} : Aiur.SourceValue MultiStark.F
[991] open  {as1} : Aiur.SourceValue MultiStark.F
[992] open  {w1} : Aiur.SourceValue MultiStark.F
[993] open  {as2} : Aiur.SourceValue MultiStark.F
[994] open  {addr2} : Aiur.SourceValue MultiStark.F
[995] open  {as3} : Aiur.SourceValue MultiStark.F
[996] open  {w2} : Aiur.SourceValue MultiStark.F
[997] open  {astop} : Aiur.SourceValue MultiStark.F
[998] open  {vP} : Aiur.SourceValue MultiStark.F
[999] open  {sP} : Aiur.SourceValue MultiStark.F
[1000] open  {mV} : Aiur.Heap MultiStark.F
[1001] open  {mA} : Aiur.Heap MultiStark.F
[1002] open  {m1} : Aiur.Heap MultiStark.F
[1003] open  {mh} : Aiur.Heap MultiStark.F
[1004] open  {mpd} : Aiur.Heap MultiStark.F
[1005] open  {m2} : Aiur.Heap MultiStark.F
[1006] open  {m3} : Aiur.Heap MultiStark.F
[1007] open  {m4} : Aiur.Heap MultiStark.F
[1008] open  {m5} : Aiur.Heap MultiStark.F
[1009] open  {mP} : Aiur.Heap MultiStark.F
[1010] open  {mS} : Aiur.Heap MultiStark.F
[1011] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1012] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1013] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1014] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1015] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1016] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1017] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1018] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1019] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1020] open  {cP} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1021] open  {cS} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1022] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 80] h vb m1 cs1
[1023] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [vb] m1 dh mh csh
[1024] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh] mh vpd mpd cspd
[1025] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1026] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1027] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1028] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1029] open  epa1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP
[1030] open  epa2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS
[1031] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] mS vi mV cV
[1032] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1033] open  {B} : StarkWire.BatchProof
[1034] open  {bv} : Aiur.SourceValue MultiStark.F
[1035] open  {found} : Aiur.SourceValue MultiStark.F
[1036] open  {h'} : Aiur.Heap MultiStark.F
[1037] open  checked : Refine.Aggr.FixedBatch.check s = true
[1038] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1039] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1040] open  rep : Refine.RepBatch h B bv
[1041] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1042] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1043] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1044] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1045] open (local)  a : a ∈ bounds
[1046] open (local)  a : a ∈ budget
[1047] open (local)  a : a ∈ widths
[1048] open (local)  a : a ∈ unseg
[1049] open (local)  a : a ∈ challenges
[1050] open (local)  a : a ∈ messages
[1051] open (local)  a : a ∈ shards
[1052] open (local)  a : a ∈ zero
[1053] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1054] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1055] open  {cb} : ByteArray
[1056] open  key : WireBridge.FixedChild.checkKey kb = true
[1057] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1058] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1059] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1060] open  {pb} : ByteArray
[1061] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1062] open  {dv} : Aiur.SourceValue MultiStark.F
[1063] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1064] open (local)  name : String
[1065] open (local)  a : name ∈ Refine.retainedNames
[1066] open (local)  j : ℕ
[1067] open (local)  a : a ∈ vc
[1068] open (local)  X : StarkWire.U64ListList
[1069] open (local)  a : Refine.RepU64ListList t X found
[1070] open (local)  a : a ∈ bs
[1071] open  {d} : StarkWire.Digest32Words
[1072] open  {key} : Aiur.SourceValue MultiStark.F
[1073] open  {da} : Aiur.SourceValue MultiStark.F
[1074] open  {ad} : Aiur.SourceValue MultiStark.F
[1075] open  {out} : Aiur.SourceValue MultiStark.F
[1076] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.keyDigest kb.data.toList) = true
[1077] open  canon : Refine.Aggr.WordsCanon d
[1078] open  index : Refine.Canon idx
[1079] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, Refine.Aggr.wordsV d, da, Refine.natV idx, ai, ad] h out h' cs
[1080] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1081] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1082] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1083] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1084] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1085] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1086] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1087] open (local)  a : kb.size < 2 ^ 40
[1088] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1089] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1090] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1091] open  klen : kb.size < 2 ^ 40
[1092] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1093] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1094] open  bound : kb.size < 2 ^ 64
[1095] open  {spec} : Aiur.SourceValue MultiStark.F
[1096] open  {binding} : Aiur.SourceValue MultiStark.F
[1097] open  {cert} : Aiur.SourceValue MultiStark.F
[1098] open  ok : Refine.Aggr.FixedBinding.check s = true
[1099] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1100] open (local)  a : a ∈ calls
[1101] open  {od} : Aiur.SourceValue MultiStark.F
[1102] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1103] open (local)  a : a ∈ cl
[1104] open (local)  a : a ∈ cr
[1105] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1106] open  {kind} : Aiur.SourceValue MultiStark.F
[1107] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1108] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1109] open (local)  a : a ∈ external
[1110] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1111] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1112] open  valid : WireBridge.FixedChild.checkKey kb = true
[1113] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1114] open  {hv} : Aiur.SourceValue MultiStark.F
[1115] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1116] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1117] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1118] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1119] open  hh : Refine.RepShardHeaderList h B.headers hv
[1120] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1121] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1122] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1123] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1124] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1125] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1126] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1127] open  {mv} : Aiur.SourceValue MultiStark.F
[1128] open  {nv} : Aiur.SourceValue MultiStark.F
[1129] open  {z} : Aiur.SourceValue MultiStark.F
[1130] open  {l} : Aiur.SourceValue MultiStark.F
[1131] open  {f} : Aiur.SourceValue MultiStark.F
[1132] open  {input} : Aiur.SourceValue MultiStark.F
[1133] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1134] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1135] open  sample : Refine.Lenient.SampleBound 64 calls
[1136] open  hm : Refine.RepBatchMessageList h B.messages mv
[1137] open  hn : Refine.RepOpenedRound h B.pinned nv
[1138] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1139] open  {NA} : ℕ
[1140] open  {NV} : ℕ
[1141] open  {vA} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1142] open  {vV} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1143] open  {hvA} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1144] open  {hvV} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1145] open  {d₀} : CertiFri.P3.Digest
[1146] open  {dA} : CertiFri.P3.Digest
[1147] open  {l} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1148] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1149] open  hrA : kA.preprocessedCommit = some #[d₀]
[1150] open  hwA : kA.wireOk = true
[1151] open  hckA : (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1152] open  hkey : node.1 = vkA
[1153] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1154] open  hroot : ∀ (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest), (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → CertiFri.Merkle.root (CertiFri.P3.ByteOracle.baseHasherOf CertiFri.P3.DomainSep.v6Batch G) (CertiFri.Exec.Stark.fixedMatsF CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1155] open  hne : dA ≠ d₀
[1156] open  {ap} : AggregatePure.AllowedParams
[1157] open  {ad} : StarkWire.Digest32Words
[1158] open  {od} : StarkWire.Digest32Words
[1159] open  {rootV} : CertiFri.P3.Digest
[1160] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1161] open  hdecV : CertiFri.P3.Wire.decodeKey kb = some kV
[1162] open  hrV : kV.preprocessedCommit = some #[rootV]
[1163] open  hidxV : ap.verifyIdx = idxV
[1164] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1165] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1166] open  {rootA} : CertiFri.P3.Digest
[1167] open  {idxA} : ℕ
[1168] open  hrA : kA.preprocessedCommit = some #[rootA]
[1169] open  hpinA : ap.selfVkDigest = Refine.Aggr.keyDigest vkA.data.toList
[1170] open  hidxA : ap.aggrIdx = idxA
[1171] open  hkSize : vkA.size < 2 ^ 40
[1172] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1173] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1174] open (local)  a : a = b
[1175] open (local)  a : node.2.2.size < 2 ^ 40
[1176] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1177] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1178] open  hsize : node.2.2.size < 2 ^ 40
[1179] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1180] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1181] open  {k} : CertiFri.P3.Wire.Key
[1182] open  hd : CertiFri.P3.Wire.decodeKey vk = some k
[1183] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1184] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1185] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1186] open  {m} : Aiur.Heap MultiStark.F
[1187] open  {n} : Aiur.Heap MultiStark.F
[1188] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1189] open  {v} : Aiur.SourceValue MultiStark.F
[1190] open  {a} : Aiur.Heap MultiStark.F
[1191] open  {b} : Aiur.Heap MultiStark.F
[1192] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1193] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1194] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1195] open  claims : Refine.Aggr.FixedClaims.check s = true
[1196] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1197] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1198] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1199] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1200] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1201] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1202] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1203] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1204] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1205] open  {sys} : Aiur.SourceValue MultiStark.F
[1206] open  {allowed} : Aiur.SourceValue MultiStark.F
[1207] open  {unit} : Aiur.SourceValue MultiStark.F
[1208] open  {mid} : Aiur.Heap MultiStark.F
[1209] open  {child} : Aiur.Heap MultiStark.F
[1210] open  {d} : Aiur.Heap MultiStark.F
[1211] open  {e} : Aiur.Heap MultiStark.F
[1212] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1213] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1214] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1215] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1216] open  canon : Refine.Aggr.WordsCanon ap.selfVkDigest
[1217] open  idx : Refine.Canon ap.aggrIdx
[1218] open  adOk : Refine.Aggr.WordsCanon ad
[1219] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest] h sys mid loadCalls
[1220] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1221] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1222] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1223] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1224] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1225] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1226] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1227] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1228] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1229] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1230] open (local)  a : pb.size < 2 ^ 40
[1231] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey (kb, cb, pb).1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1232] open  ok : Refine.Aggr.FixedComp.check s = true
[1233] open  steps : Refine.Aggr.FixedComp.Steps s
[1234] open  {c} : StarkWire.SysCircuit
[1235] open  {row} : Array ℕ
[1236] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1237] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1238] open  hw : Refine.StarkVerifier.CircuitWf c
[1239] open  {ctx} : CompressWrapPure.EvalCtx
[1240] open  {lch} : StarkWire.ExtGl
[1241] open  {fch} : StarkWire.ExtGl
[1242] open  {accp} : StarkWire.ExtGl
[1243] open  {naccp} : StarkWire.ExtGl
[1244] open  {alpha} : StarkWire.ExtGl
[1245] open  {inorm} : ℕ
[1246] open  {vm} : Aiur.SourceValue MultiStark.F
[1247] open  {vmn} : Aiur.SourceValue MultiStark.F
[1248] open  {vp} : Aiur.SourceValue MultiStark.F
[1249] open  {vpn} : Aiur.SourceValue MultiStark.F
[1250] open  {vs2} : Aiur.SourceValue MultiStark.F
[1251] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1252] open  {vpub} : Aiur.SourceValue MultiStark.F
[1253] open  {vf} : Aiur.SourceValue MultiStark.F
[1254] open  {vl} : Aiur.SourceValue MultiStark.F
[1255] open  {vt} : Aiur.SourceValue MultiStark.F
[1256] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1257] open  hfch : Refine.ExtOk fch
[1258] open  halpha : Refine.ExtOk alpha
[1259] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1260] open  code : Refine.Aggr.FixedDispatch.check s = true
[1261] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1262] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1263] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1264] open (local)  a : a ∈ child
[1265] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1266] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1267] open  sample : Refine.Lenient.SampleBound 64 cs
[1268] open  {blob} : List UInt8
[1269] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1270] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od cs 17
[1271] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1272] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1273] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1274] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1275] open  hfalse : ¬ExtStmt od
[1276] open (local)  kind : Bool
[1277] open (local)  d : StarkWire.Digest32Words
[1278] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1279] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1280] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1281] open  {shape} : ℕ
[1282] open  hlo : 2 ≤ shape
[1283] open  hhi : shape ≤ 9
[1284] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od shape
[1285] open  ok : Refine.Aggr.FixedEntry.check s = true
[1286] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1287] open  {base} : ℕ
[1288] open  {ns} : StarkWire.SysNodeList
[1289] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1290] open  ok : Refine.Aggr.FixedEval.check s = true
[1291] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1292] open  i : ℕ
[1293] open  {f} : ℕ
[1294] open  hi : i < StarkWire.sysNodeListLen ns
[1295] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1296] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1297] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1298] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1299] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1300] open  samples : Refine.Lenient.SampleBound 64 cs
[1301] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1302] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1303] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1304] open  {start} : ℕ
[1305] open  {args} : StarkWire.NatList
[1306] open  {gv} : CompressWrapPure.ExtTriple
[1307] open  {vg0} : Aiur.SourceValue MultiStark.F
[1308] open  {vg1} : Aiur.SourceValue MultiStark.F
[1309] open  {vg2} : Aiur.SourceValue MultiStark.F
[1310] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1311] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1312] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1313] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1314] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1315] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1316] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1317] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1318] open  {i} : ℕ
[1319] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1320] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1321] open  hb : base < 2 ^ 32
[1322] open  hi : Refine.Canon i
[1323] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1324] open  {expected} : StarkWire.Digest32Words
[1325] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1326] open  hd : Refine.Aggr.WordsCanon d
[1327] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [Refine.Aggr.wordsV d] h r h' calls
[1328] open  {tl} : StarkWire.U64List
[1329] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1330] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1331] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1332] open (local)  i : ℕ
[1333] open (local)  a : i < 8
[1334] open  {lcount} : ℕ
[1335] open  {k} : ℕ
[1336] open  {inj} : CompressWrapPure.ExtTriple
[1337] open  {bv} : CompressWrapPure.ExtTriple
[1338] open  ok : Refine.Aggr.FixedLogup.check s = true
[1339] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1340] open  hlc : lcount < 2 ^ 16
[1341] open  hk1 : 1 ≤ k
[1342] open  hk : k ≤ 8
[1343] open  hgv : Refine.StarkVerifier.TripOk gv
[1344] open  lks : StarkWire.SysLookupList
[1345] open  {acc} : StarkWire.ExtGl
[1346] open  {j} : ℕ
[1347] open  {g} : ℕ
[1348] open  {rem} : ℕ
[1349] open  {p0} : StarkWire.ExtGl
[1350] open  {p1} : StarkWire.ExtGl
[1351] open  {p2} : StarkWire.ExtGl
[1352] open  {r0} : StarkWire.ExtGl
[1353] open  {r1} : StarkWire.ExtGl
[1354] open  {r2} : StarkWire.ExtGl
[1355] open  hacc : Refine.ExtOk acc
[1356] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1357] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1358] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1359] open  hg : g ≤ j
[1360] open  hr1 : 1 ≤ rem
[1361] open  hrk : rem ≤ k
[1362] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1363] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1364] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1365] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1366] open  hi : i < tbl.circuits.size
[1367] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1368] open  {base} : Aiur.SourceValue MultiStark.F
[1369] open  {zeros} : Aiur.SourceValue MultiStark.F
[1370] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1371] open  {md} : Aiur.SourceValue MultiStark.F
[1372] open  {lookup} : Aiur.SourceValue MultiStark.F
[1373] open  {nlk} : Aiur.SourceValue MultiStark.F
[1374] open  {k} : Aiur.SourceValue MultiStark.F
[1375] open  {mw} : Aiur.SourceValue MultiStark.F
[1376] open  {pw} : Aiur.SourceValue MultiStark.F
[1377] open  {ph} : Aiur.SourceValue MultiStark.F
[1378] open  {s2w} : Aiur.SourceValue MultiStark.F
[1379] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1380] open  atCircuit : C.toL[i]? = some c
[1381] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1382] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1383] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1384] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1385] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1386] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1387] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1388] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1389] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1390] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1391] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1392] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1393] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1394] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1395] open  a : i < StarkWire.sysNodeListLen ns
[1396] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1397] open  {S} : StarkWire.SysKey
[1398] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1399] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1400] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1401] open  {ids} : StarkWire.NatList
[1402] open  {circs} : StarkWire.SysCircuitList
[1403] open  {pis} : StarkWire.OptIdxList
[1404] open  {lds} : StarkWire.NatList
[1405] open  {accs} : StarkWire.ExtGlList
[1406] open  {s1} : StarkWire.OpenedRound
[1407] open  {s2} : StarkWire.OpenedRound
[1408] open  {q} : StarkWire.OpenedRound
[1409] open  {po} : StarkWire.PreprocessedOpt
[1410] open  {zeta} : StarkWire.ExtGl
[1411] open  {vc} : Aiur.SourceValue MultiStark.F
[1412] open  {va} : Aiur.SourceValue MultiStark.F
[1413] open  {v1} : Aiur.SourceValue MultiStark.F
[1414] open  {v2} : Aiur.SourceValue MultiStark.F
[1415] open  {vpo} : Aiur.SourceValue MultiStark.F
[1416] open  {vq} : Aiur.SourceValue MultiStark.F
[1417] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1418] open  {vlch} : Aiur.SourceValue MultiStark.F
[1419] open  {vfch} : Aiur.SourceValue MultiStark.F
[1420] open  {valpha} : Aiur.SourceValue MultiStark.F
[1421] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1422] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1423] open  _hc : Refine.RepNatList h ids vc
[1424] open  _hp : Refine.RepOptIdxList h pis vp
[1425] open  _hl : Refine.RepNatList h lds vl
[1426] open  _ha : Refine.RepExtList h accs va
[1427] open  _h1 : Refine.RepOpenedRound h s1 v1
[1428] open  _h2 : Refine.RepOpenedRound h s2 v2
[1429] open  _hpo : Refine.RepPrepOpt h po vpo
[1430] open  _hq : Refine.RepOpenedRound h q vq
[1431] open  _haccp : Refine.RepExt h accp vaccp
[1432] open  _hlch : Refine.RepExt h lch vlch
[1433] open  _hfch : Refine.RepExt h fch vfch
[1434] open  _halpha : Refine.RepExt h alpha valpha
[1435] open  _hzeta : Refine.RepExt h zeta vzeta
[1436] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1437] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1438] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1439] open  {lk} : Aiur.SourceValue MultiStark.F
[1440] open  {rk} : Aiur.SourceValue MultiStark.F
[1441] open  ok : Refine.Aggr.FixedPair.check s = true
[1442] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1443] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1444] open  {out} : StarkWire.Digest32Words
[1445] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1446] open (local)  a : child = Refine.Aggr.wordsV d
[1447] open (local)  a : Refine.Aggr.WordsCanon d
[1448] open (local)  a : Refine.Aggr.WordsCanon out
[1449] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1450] open  dv : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1451] open  da : Refine.Aggr.WordsCanon ap.selfVkDigest
[1452] open  vi : Refine.Canon ap.verifyIdx
[1453] open  ai : Refine.Canon ap.aggrIdx
[1454] open  auth : Refine.Aggr.WordsCanon ad
[1455] open  recursive : Bool
[1456] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1457] open  {c} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns α
[1458] open  hc : c.QueryBound Q
[1459] open  code : Refine.Aggr.FixedParent.check s = true
[1460] open  output : Refine.Aggr.WordsCanon od
[1461] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1462] open (local)  a : shape < 10
[1463] open (local)  a : 10 ≤ shape
[1464] open (local)  a : shape ≤ 12
[1465] open (local)  a : 13 ≤ shape
[1466] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1467] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1468] open  {H} : StarkWire.ShardHeaderList
[1469] open  {P} : StarkWire.OpenedRound
[1470] open  {pv} : Aiur.SourceValue MultiStark.F
[1471] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1472] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1473] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1474] open  hP : Refine.StarkVerifier.RepRound h P pv
[1475] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1476] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1477] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1478] open  {pins} : StarkWire.ExtGlListList
[1479] open  a : Refine.RepNatList h A av
[1480] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1481] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1482] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1483] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1484] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1485] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1486] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1487] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1488] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1489] open  {c} : StarkWire.DigestBytesList
[1490] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1491] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1492] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1493] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1494] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1495] open (local)  a : a ∈ lc
[1496] open (local)  a : a ∈ rc
[1497] open  {vk} : StarkWire.Digest32Words
[1498] open  {selfVk} : StarkWire.Digest32Words
[1499] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1500] open  canon : Refine.Aggr.WordsCanon vk
[1501] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [Refine.Aggr.wordsV vk, Refine.Aggr.wordsV selfVk, od] h r t cs
[1502] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1503] open  vk : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1504] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1505] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1506] open  {out} : StarkWire.ByteList
[1507] open  {pb} : StarkWire.ByteList
[1508] open  {pre} : Refine.Range.Preamble
[1509] open  {c} : Aiur.Heap MultiStark.F
[1510] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1511] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1512] open  stmt : (AggregatePure.aggrParseRange out).ok = 1
[1513] open  addr : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1514] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1515] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1516] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1517] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1518] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1519] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (AggregatePure.aggrParseRange out).lo) (Refine.u64V (AggregatePure.aggrParseRange out).hi) (Refine.extV (AggregatePure.aggrParseRange out).residual) hv pv z l f input c t
[1520] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1521] open (local)  a : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) ≤ 65536
[1522] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1523] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1524] open (local)  a : k.size < 2 ^ 40
[1525] open (local)  a : p.size < 2 ^ 40
[1526] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1527] open (local)  {l} : StarkWire.ByteList
[1528] open (local)  {r} : StarkWire.ByteList
[1529] open (local)  {ls} : List StarkWire.ByteList
[1530] open (local)  {rs} : List StarkWire.ByteList
[1531] open (local)  a : Refine.Range.stmtDigest j.leftBytes = Refine.Range.stmtDigest l
[1532] open (local)  a : Refine.Range.stmtDigest j.rightBytes = Refine.Range.stmtDigest r
[1533] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1534] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1535] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1536] open  {bytes} : List StarkWire.ByteList
[1537] open  {xs} : List StarkWire.ByteList
[1538] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1539] open  nc : ¬Refine.Range.Collision xs
[1540] open  sub : bytes ⊆ xs
[1541] open (local)  {pb} : StarkWire.ByteList
[1542] open (local)  {pre} : Refine.Range.Preamble
[1543] open (local)  a : pb ∈ xs
[1544] open (local)  a : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1545] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1546] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1547] open (local)  {out} : StarkWire.ByteList
[1548] open (local)  {bytes} : List StarkWire.ByteList
[1549] open (local)  a : Refine.Range.stmtDigest bs = Refine.Range.stmtDigest out
[1550] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1551] open  {da} : StarkWire.Digest32Words
[1552] open  {c} : StarkWire.U64List
[1553] open  canon : Refine.Aggr.WordsCanon da
[1554] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, Refine.Aggr.wordsV da] h sys mid loadCalls
[1555] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1556] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1557] open  width : StarkWire.u64ListLen c = 18
[1558] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1559] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1560] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1561] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1562] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1563] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1564] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1565] open  baseOk : base < 2 ^ 32
[1566] open  canon : Refine.Canon i
[1567] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1568] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1569] open  hit : tbl.circuits[i]? = some row
[1570] open  {zs} : StarkWire.NatList
[1571] open  ok : Refine.Aggr.FixedRoots.check s = true
[1572] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1573] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1574] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1575] open  hacc : Refine.RepExt h acc va
[1576] open  halpha : Refine.RepExt h alpha valpha
[1577] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1578] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1579] open  {st} : CompressWrapPure.ChallengerState
[1580] open  {ip} : Aiur.SourceValue MultiStark.F
[1581] open  {op} : Aiur.SourceValue MultiStark.F
[1582] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1583] open  a : ∀ c ∈ cs', c ∈ cs
[1584] open  a : Refine.Transcript.ChRep h st ip op
[1585] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1586] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1587] open (local)  a : j < k
[1588] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1589] open (local)  a : j ≤ k
[1590] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1591] open  {hd} : StarkWire.ShardHeader
[1592] open  {shard} : ℕ
[1593] open  {q} : StarkWire.ShardProof
[1594] open  {inp} : StarkWire.ByteList
[1595] open  {z0} : StarkWire.ExtGl
[1596] open  {qv} : Aiur.SourceValue MultiStark.F
[1597] open  {iv} : Aiur.SourceValue MultiStark.F
[1598] open  {lv} : Aiur.SourceValue MultiStark.F
[1599] open  {fv} : Aiur.SourceValue MultiStark.F
[1600] open  {zv} : Aiur.SourceValue MultiStark.F
[1601] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1602] open  ood : Refine.Aggr.FixedShard.Ood s S
[1603] open  hSok : Refine.StarkVerifier.SysOk S
[1604] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1605] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1606] open  hHd : Refine.RepShardHeader h hd hv
[1607] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1608] open  hShard : shard < 2 ^ 32
[1609] open  hQ : Refine.RepProof h q qv
[1610] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1611] open  hInp : Refine.RepBytes h inp iv
[1612] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1613] open  hLch : Refine.RepExt h lch lv
[1614] open  hFch : Refine.RepExt h fch fv
[1615] open  hZ0 : Refine.RepExt h z0 zv
[1616] open  hPins : Refine.RepExtListList h pins nv
[1617] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1618] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1619] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1620] open  hb : Refine.StarkVerifier.Bounded cs
[1621] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1622] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1623] open  {acc} : Aiur.SourceValue MultiStark.F
[1624] open  a : calls ⊆ cs
[1625] open  a : Refine.RepShardHeaderList h B.headers hv
[1626] open  a : Refine.RepProofList h B.proofs pv
[1627] open  a : Refine.RepOpenedRound h B.pinned nv
[1628] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1629] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1630] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1631] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1632] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1633] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1634] open  {active} : StarkWire.SysCircuitList
[1635] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1636] open  ha : Refine.RepNatList h ids idv
[1637] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1638] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1639] open  hp : Refine.RepExtListList h pins pv
[1640] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1641] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1642] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1643] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1644] open  {d} : ℕ
[1645] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1646] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1647] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1648] open (local)  a : cs ∈ traces
[1649] open (local)  ⦃a⦄ : StarkWire.ByteList
[1650] open (local)  a : a ∈ bytes
[1651] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1652] open (local)  a : rn ∈ recNodes
[1653] open (local)  a : rn.2.2.size < 2 ^ 40
[1654] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1655] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1656] open (local)  a : cs ∈ sum.traces
[1657] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1658] open (local)  a : lf ∈ sum.leaves
[1659] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1660] open (local)  a : rn ∈ sum.recNodes
[1661] open (local)  ex : StarkWire.Digest32Words
[1662] open (local)  a : ex ∈ sum.externals
[1663] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1664] open  hsome : read n = some step
[1665] open  hne : step.od ≠ od
[1666] open  hnone : read n = none
[1667] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1668] open  vkA : ByteArray
[1669] open  blob : List UInt8
[1670] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1671] open  od : StarkWire.Digest32Words
[1672] open  hread : read n = some step
[1673] open  had : step.ad = Refine.Aggr.keyDigest blob
[1674] open  hod : step.od = od
[1675] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Range.stmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Range.stmtDigest j.rightBytes))
[1676] open (local)  a : blob' = blob
[1677] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1678] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes)
[1679] open (local)  a : nL.1 = vkA
[1680] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1681] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes)
[1682] open (local)  a : nR.1 = vkA
[1683] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od 12
[1684] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1685] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1686] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1687] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1688] open  hrecRange : ∀ {blob' : List UInt8} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1689] open  hinv : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) < Refine.Range.rangeLo (AggregatePure.aggrParseRange out)
[1690] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision (out :: hashed)
[1691] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1692] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Range.rangeHi (AggregatePure.aggrParseRange j.leftBytes) ≠ Refine.Range.rangeLo (AggregatePure.aggrParseRange j.rightBytes)
[1693] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1694] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1695] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1696] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1697] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1698] open  {cd} : StarkWire.Digest32Words
[1699] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → read c = none
[1700] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1701] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1702] open  hdec : CertiFri.P3.Wire.decodeKey vkA = some kA
[1703] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true = true
[1704] open  hs : kA.toPinnedSystem = some sysA
[1705] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1706] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1707] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1708] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1709] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1710] open (local)  a : c ∈ cs
[1711] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1712] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1713] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1714] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1715] open  {P} : CertiFri.Stark.Profile
[1716] open  {balance} : Bool
[1717] open  {plain} : Bool
[1718] open  checked : P.keyChecksPinnedImported CertiFri.Stark.Preset.binary kb T balance plain = true
[1719] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1720] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1721] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1722] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1723] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1724] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1725] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1726] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1727] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1728] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1729] open  a : i < 65536
[1730] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1731] open  a : Refine.RepShardHeader h hd hv
[1732] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1733] open  a : Refine.RepProof h q pv
[1734] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1735] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1736] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1737] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1738] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1739] open  a : Refine.RepExtListList h pins nv
[1740] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1741] open  ok : Refine.Aggr.FixedWeights.check s = true
[1742] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1743] open  count : Refine.Canon tbl.circuits.size
[1744] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1745] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1746] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[1747] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1748] open  {maxDepth} : ℕ
[1749] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1750] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1751] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1752] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1753] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1754] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1755] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1756] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1757] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1758] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1759] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1760] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1761] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1762] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1763] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1764] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1765] open (local)  a : rom.Valid
[1766] open (local)  a : rom.entries.length ≤ rowCap
[1767] open (local)  a : rows.length ≤ rowCap
[1768] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1769] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1770] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1771] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1772] open (local)  a : kv ∈ p.consts
[1773] open (local)  a : kv ∈ p.blobs
[1774] open (local)  a : kv ∈ p.roles
[1775] open (local)  a : kv ∈ p.trees
[1776] open (local)  a : kv ∈ p.advice
[1777] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1778] open  root : n.1 = CertiFri.P3.Wire.encodeKey kA
[1779] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1780] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1781] open  log : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1782] open (local)  {ap} : AggregatePure.AllowedParams
[1783] open (local)  {w} : AggregatePure.ChildProofWitness
[1784] open (local)  {dig} : StarkWire.Digest32Words
[1785] open (local)  a : AggregateSpec.TreeUsesChild t w
[1786] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1787] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1788] open  {blob} : ByteArray
[1789] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1790] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1791] open  {allow} : StarkWire.ByteList
[1792] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1793] open  canonical : CompressWrapSpec.ValidBytes allow
[1794] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1795] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1796] open  {pre} : ByteArray × ByteArray → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1797] open  {Valid} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1798] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1799] open  {ko} : CertiFri.P3.Digest
[1800] open  {cp} : ByteArray × ByteArray
[1801] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1802] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1803] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (CertiFri.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1804] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1805] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1806] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1807] open (local)  a : cb.size < 2 ^ 35
[1808] open (local)  a : n.2.1.size < 2 ^ 35
[1809] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1810] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1811] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1812] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1813] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1814] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1815] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1816] open (local)  a : evalLeaves = []
[1817] open (local)  a : pCtx.hasAxioms = true
[1818] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1819] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1820] open (local)  a : c₀ ∈ block
[1821] open (local)  addr : IxCCAiur.IxVM.Wire.DigestWords
[1822] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1823] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1824] open (local)  a : p.advice = []
[1825] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1826] open (local)  a : seeds = []
[1827] open (local)  a : IxCCAiur.IxVM.Wire.DigestWords
[1828] open (local)  a : a ∈ seeds
[1829] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1830] open (local)  refClaim : ByteArray
[1831] open (local)  refRoleBytes : ByteArray
[1832] open (local)  refConstBytes : ByteArray
[1833] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1834] open (local)  falseAddr : IxCCAiur.IxVM.Wire.DigestWords
[1835] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1836] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1837] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1838] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.DigestWords), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) ∈ seeds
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
[1902] open  {root} : CertiFri.P3.Digest
[1903] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1904] open  hk : n.1 = CertiFri.P3.Wire.encodeKey k
[1905] open  hd : CertiFri.P3.Wire.decodeKey n.1 = some k
[1906] open  hr : k.preprocessedCommit = some #[root]
[1907] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1908] open (local)  a : kind = 1
[1909] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1910] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1911] open  {s} : AggregatePure.AggrStepWitness
[1912] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1913] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1914] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1915] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1916] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1917] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1918] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1919] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1920] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1921] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1922] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1923] open  hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1924] open  hvV : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1925] open  l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1926] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1927] open (local)  s : AggregatePure.AggrStepWitness
[1928] open (local)  a : raw m = some s
[1929] open (local)  idxV : ℕ
[1930] open (local)  blob : ByteArray
[1931] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1932] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1933] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[1934] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[1935] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[1936] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[1937] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[1938] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[1939] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1940] open  {entryV} : String
[1941] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[1942] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[1943] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1944] open  {ι} : Type
[1945] open  {setup} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K
[1946] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1947] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1948] open  {wt} : ι → CertiFri.P3.DomainSep.KeyedInput → ℕ
[1949] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1950] open  {κ} : ℕ → ℕ → ℝ
[1951] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1952] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1953] open  {A} : Type
[1954] open  adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1955] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1956] open  {W} : ι → ℕ
[1957] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1958] open  hcl : Class A adv root
[1959] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1960] open  depth : ℕ
[1961] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1962] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1963] open  {pA} : CertiFri.Stark.Profile
[1964] open  {pV} : CertiFri.Stark.Profile
[1965] open  {sA} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1966] open  {sV} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1967] open  {tA} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1968] open  {tV} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1969] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1970] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[1971] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[1972] open (local)  i : Bool
[1973] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[1974] open  {pkgBytesF} : ByteArray
[1975] open  {srcBytesF} : ByteArray
[1976] open  {pinnedPkgF} : ByteArray
[1977] open  {pinnedVkF} : ByteArray
[1978] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[1979] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[1980] open  {keyO} : CertiFri.P3.Wire.Key
[1981] open  {sysO} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1982] open  {TO} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1983] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1984] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[1985] open  hsysO : keyO.toSystem = some sysO
[1986] open  hckO : keyO.check = true
[1987] open  hwO : keyO.wireOk = true
[1988] open  hrootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[1989] open  hkcO : Pf.keyChecksOneShardImported pre (CertiFri.P3.Wire.encodeKey keyO) TO false true = true
[1990] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1991] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1992] open (local)  WF : ℕ
[1993] open (local)  WO : ℕ
[1994] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[1995] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[1996] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[1997] open (local)  outF : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[1998] open (local)  outerOut : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[1999] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2000] open (local)  a : Class (((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[2001] open (local)  WI : Bool → ℕ
[2002] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2003] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2004] open  {vkBytesO} : ByteArray
[2005] open  {keyO} : CertiFri.P3.Wire.ZkKey
[2006] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2007] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2008] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2009] open  hsrcO : LO.base.source = prepO.environment.source
[2010] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2011] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2012] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2013] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2014] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2015] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2016] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some keyO
[2017] open  hTO : CertiFri.Exec.Stark.fixedTraceOkZk sysO TO = true
[2018] open  hRootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2019] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2020] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2021] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2022] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2023] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2024] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (CertiFri.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2025] open (local)  a : Class ((CertiFri.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2026] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2027] open  vkDigest : Address
[2028] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2029] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2030] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2031] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2032] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2033] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2034] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2035] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2036] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2037] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2038] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2039] open (local)  i : Fin 7
[2040] open (local)  i : Fin (7 + 1)
[2041] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2042] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2043] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2044] open (local)  hopOut : Fin (7 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2045] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2046] open (local)  a : Class (((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2047] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2048] open  {Node} : Type
[2049] open  {NS} : ℕ
[2050] open  hS : setup.QueryBound NS
[2051] open  V : Ix.Cert.Aggr.Recursion.RomVerifier CertiFri.P3.ByteOracle.ByteAns Node
[2052] open  root : K × A → Node
[2053] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2054] open  hcol : Refine.Range.Collision xs
[2055] open (local)  a : e₁.fst = e₂.fst
[2056] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2057] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2058] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2059] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2060] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2061] open  hlen : cb.size < 2 ^ 35
[2062] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2063] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2064] open (local)  a : x = vkA
[2065] open (local)  a : x = cb
[2066] open  {leafOd} : StarkWire.Digest32Words
[2067] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2068] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2069] open  hfit : leafNode.2.2.size < 2 ^ 40
[2070] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2071] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2072] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2073] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2074] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2075] open (local)  a : (read m).isSome = true
[2076] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2077] open (local)  {d} : ℕ
[2078] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2079] open (local)  {od} : StarkWire.Digest32Words
[2080] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2081] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2082] open  {bytesV} : ByteArray
[2083] open  {equationsV} : Json
[2084] open  {rootsV} : List String
[2085] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2086] open  {limitsV} : Ix.Kernel.Admission.Limits
[2087] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2088] open  {frV} : IxCC.AiurBackend.Driver.Front
[2089] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2090] open  {envV?} : Option IxCC.Ixon.V3.Env
[2091] open  {rootIdxV} : ℕ
[2092] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2093] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2094] open  {fuelEraseV} : Bool
[2095] open  {fuelEraseMinV} : ℕ
[2096] open  {deadFieldEraseV} : Bool
[2097] open  {constFoldV} : Bool
[2098] open  {partialEvalTargetedV} : Bool
[2099] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2100] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[2101] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2102] open  {manifestRootV} : IxCC.Src.CId
[2103] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2104] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2105] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2106] open  {bindSlopeV} : ℕ
[2107] open  {bindSlackV} : ℕ
[2108] open  {maxDepthV} : ℕ
[2109] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2110] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2111] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2112] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2113] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2114] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2115] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2116] open  hsysA : kA.toPinnedSystem = some sysA
[2117] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2118] open  hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true
[2119] open  hTA : CertiFri.Exec.Stark.fixedTraceOk sysA TA = true
[2120] open  {BF} : CertiFri.Stark.BatchBounds
[2121] open  {BV} : CertiFri.Stark.BatchBounds
[2122] open  {BA} : CertiFri.Stark.BatchBounds
[2123] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2124] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2125] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2126] open  {BO} : CertiFri.Stark.BatchBounds
[2127] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2128] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2129] open  hplainCO : CertiFri.Stark.Admissible.constraintsPlainOk sysO = true
[2130] open  hTO : CertiFri.Exec.Stark.fixedTraceOk sysO TO = true
[2131] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2132] open (local)  s₀ : CertiFri.P3.Digest
[2133] open (local)  {fslots} : ℕ
[2134] open (local)  {slots} : ℕ
[2135] open (local)  {width} : ℕ
[2136] open (local)  _hfslots : 32 ≤ fslots
[2137] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2138] open (local)  _hwidth : 32 ≤ width
[2139] open (local)  {W_aux} : Type
[2140] open (local)  [inst] : Fintype W_aux
[2141] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2142] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2143] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2144] open (local)  _hψ0 : CertiFri.Qrom.IsUnitState ψ0
[2145] open (local)  {Q} : ℕ
[2146] open (local)  {NvF} : ℕ
[2147] open (local)  {NvV} : ℕ
[2148] open (local)  {NvA} : ℕ
[2149] open (local)  {NvO} : ℕ
[2150] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2151] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2152] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2153] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2154] open (local)  _hNvF : BF.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2155] open (local)  _hNvV : BV.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2156] open (local)  _hNvA : BA.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2157] open (local)  _hNvO : BO.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2158] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2159] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2160] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2161] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2162] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2163] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2164] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2165] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2166] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2167] open (local)  m : ℕ
[2168] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2169] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2170] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2171] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2172] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2173] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2174] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.BatchBounds
[2175] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2176] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2177] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2178] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2179] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2180] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2181] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2182] open (local)  {advU} : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2183] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2184] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2185] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2186] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2187] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2188] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2189] open (local)  attemptV : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2190] open (local)  attemptO : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2191] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2192] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2193] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2194] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2195] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2196] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2197] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2198] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2199] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2200] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2201] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2202] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2203] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2204] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2205] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2206] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2207] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2208] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2209] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2210] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2211] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2212] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2213] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2214] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2215] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2216] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[2217] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2218] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2219] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2220] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2221] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2222] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2223] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2224] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2225] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2226] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2227] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2228] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2229] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2230] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2231] open (local)  _hAdvU : ∀ (d : CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU d k)
[2232] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2233] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2234] open (local)  attemptBind : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2235] open (local)  attemptShard : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2236] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2237] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2238] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2239] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2240] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2241] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2242] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2243] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2244] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2245] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2246] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2247] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2248] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2249] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2250] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2251] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2252] open  {rA} : CertiFri.P3.Digest
[2253] open  hkey : kA.preprocessedCommit = some #[rA]
[2254] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (CertiFri.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2255] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2256] open (local)  a : x = CertiFri.P3.Wire.encodeKey kA
[2257] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2258] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2259] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2260] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2261] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2262] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2263] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2264] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2265] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2266] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2267] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv vk) WO
[2268] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2269] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2270] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2271] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2272] open  {pre} : CertiFri.Stark.HidingPreset
[2273] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2274] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2275] open  hwO : keyO.key.wireOk = true
[2276] open  hrwO : keyO.randomizerWidth < 65536
[2277] open  hmlO : keyO.minLogDegree < 65536
[2278] open  hrootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2279] open  hkcO : Pf.zkKeyChecksSingleImported pre (CertiFri.P3.Wire.encodeZkKey keyO) TO false true = true
[2280] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2281] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2282] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[2283] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2284] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2285] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2286] open (local)  keyO : CertiFri.P3.Wire.Key
[2287] open (local)  sysO : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2288] open (local)  TO : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2289] open (local)  a : CertiFri.P3.Wire.decodeKey vkBytes = some keyO
[2290] open (local)  a : keyO.toSystem = some sysO
[2291] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2292] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2293] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2294] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2295] open  Vview : IxVM.Refinement.View
[2296] open  seeds : List Address
[2297] open  AxHolds : Address → Address → Prop
[2298] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2299] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2300] open  LiteralClassOf : Address → Address → Prop
[2301] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2302] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2303] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2304] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2305] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2306] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2307] open  shardCount : ℕ → ℕ
[2308] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2309] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2310] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2311] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2312] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some keyO
[2313] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2314] open  hTO : CertiFri.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2315] open  hRootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[2316] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2317] open  {rejectInactive} : Bool
[2318] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2319] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2320] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2321] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2322] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2323] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2324] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2325] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2326] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2327] open  {view} : IxVM.Refinement.View
[2328] open  {hashedBlobs} : List ByteArray
[2329] open  {refs} : List ByteArray
[2330] open  {b₀} : Address
[2331] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2332] open  {Dep} : Address → Address → Prop
[2333] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (CertiFri.P3.Wire.encodeKey kV) = Except.ok progA
[2334] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2335] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => CertiFri.Exec.Stark.SAttemptPrunedZk.preamble (CertiFri.P3.CompactZkTransfer.compactZkSingleOf (CertiFri.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2336] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2337] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2338] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2339] open (local)  i : Fin 0
[2340] open (local)  predKey : ByteArray
[2341] open (local)  hsz : predKey.size < 2 ^ 64
[2342] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2343] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2344] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2345] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2346] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2347] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2348] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2349] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2350] open (local)  cb : Fin (0 + 1) → ByteArray
[2351] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2352] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2353] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2354] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2355] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2356] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2357] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2358] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2359] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2360] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2361] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2362] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2363] open (local)  cb : Fin (7 + 1) → ByteArray
[2364] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2365] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2366] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2367] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2368] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2369] open  {m} : ℕ
[2370] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2371] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2372] open (local)  i : Fin m
[2373] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2374] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2375] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2376] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2377] open (local)  vkDig : Fin (m + 1) → ByteArray
[2378] open (local)  cb : Fin (m + 1) → ByteArray
[2379] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2380] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2381] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2382] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2383] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2384] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2385] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2386] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2387] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2388] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2389] open (local)  _hQA : (Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2390] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2391] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2392] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2393] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2394] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2395] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2396] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2397] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2398] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2399] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2400] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2401] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2402] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2403] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2404] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2405] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2406] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2407] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2408] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2409] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2410] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2411] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2412] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2413] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2414] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2415] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2416] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2417] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2418] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ CertiFri.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2419] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2420] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2421] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2422] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2423] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2424] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2425] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2426] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2427] open (local)  _hQV : (Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2428] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2429] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2430] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2431] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2432] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2433] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2434] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2435] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2436] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2437] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2438] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2439] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2440] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2441] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2442] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2443] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2444] open (local)  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2445] open (local)  {Nv} : ℕ
[2446] open (local)  _hQ : (Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2447] open (local)  _hNv : B.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2448] open (local)  attempt : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2449] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2450] open  {B} : CertiFri.Stark.BatchBounds
[2451] open (local)  _hQ : Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2452] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2453] open (local)  attemptB : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2454] open (local)  attemptA : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2455] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2456] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2457] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2458] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2459] open  {q} : ℕ
[2460] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2461] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2462] open  {δ} : ℝ
[2463] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2464] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (CertiFri.Oracle.OracleComp.run H G.keygen) p
[2465] open  {q'} : ℕ
[2466] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2467] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2468] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2469] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2470] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2471] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2472] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2473] open  {budget} : ℕ
[2474] open  {κ} : ℝ
[2475] open  {ε} : ℝ
[2476] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2477] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2478] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2479] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2480] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2481] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2482] open  cost : c.total q ≤ n
[2483] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2484] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2485] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2486] open  loss : δ + ε ≤ κ
[2487] open  vk₀ : CertiFri.P3.Wire.Key
[2488] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2489] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2490] open (local)  q' : ℕ
[2491] open (local)  δ : ℝ
[2492] open (local)  a : δ < 1
[2493] open  m : ℕ
[2494] open  hm2 : 2 ≤ m
[2495] open  hdvd : m ∣ 2 ^ 32
[2496] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2497] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2498] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2499] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2500] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2501] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2502] open  queries : n ^ 2 ≤ 2 ^ 125
[2503] open  err : δ < 1 / 512
[2504] open (local)  q : ℕ
[2505] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2506] open  V : Type u_1
[2507] open  {keyL} : CertiFri.P3.Wire.Key
[2508] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2509] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2510] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2511] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2512] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2513] open  fixed : cL.sys.FixedOk
[2514] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk cL.sys = true
[2515] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2516] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2517] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2518] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2519] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2520] open  cap : n ≤ 2 ^ 64
[2521] open  costL : cL.total Q ≤ n
[2522] open  costO : cO.total Q ≤ n
[2523] open  d : Ix.Cert.IxVMBridge.Digest8
[2524] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2525] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2526] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2527] open  queries : n ^ 2 ≤ 2 ^ 127
[2528] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2529] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2530] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2531] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2532] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2533] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2534] open  cap : n ^ 2 ≤ 2 ^ 123
[2535] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2536] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2537] open  queries : n ≤ 2 ^ 61
[2538] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2539] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2540] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2541] open  fixed : c.sys.FixedOk
[2542] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk c.sys = true
[2543] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2544] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2545] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2546] open  fit : c.Fits budget
[2547] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2548] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2549] open  cost : c.total budget ≤ n
[2550] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2551] open  err : κ < 1 / 512
[2552] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2553] open  cost : c.total Q ≤ n
[2554] open  {tot} : ℝ
[2555] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2556] open  hsys : key.toPinnedSystem = some c.sys
[2557] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2558] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2559] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2560] open  queries : n ≤ 2 ^ 60
[2561] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2562] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2563] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2564] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2565] open  PO : CertiFri.Stark.Profile
[2566] open  {kO} : CertiFri.P3.Wire.Key
[2567] open  {d₀O} : CertiFri.P3.Digest
[2568] open  hwO : kO.wireOk = true
[2569] open  hckO : kO.check = true
[2570] open  hksO : kO.toSystem = some sysO
[2571] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2572] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2573] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2574] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2575] open  hmO : outerProg.Matches prepO
[2576] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2577] open  hfindO : prepO.find? outerProg.entry = some selO
[2578] open  hresO : selO.resolved.name = outerProg.entry
[2579] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2580] open (local)  _hfslots : max 32 (CertiFri.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2581] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2582] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2583] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2584] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2585] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2586] open (local)  _hNvO : CertiFri.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2587] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2588] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2589] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2590] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2591] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2592] open  {kO} : CertiFri.P3.Wire.ZkKey
[2593] open  hwO : kO.key.wireOk = true
[2594] open  hrwO : kO.randomizerWidth < 65536
[2595] open  hmlO : kO.minLogDegree < 65536
[2596] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2597] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2598] open (local)  _hfslots : max 32 CertiFri.Stark.defaultTensorChallengeCap ≤ fslots
[2599] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2600] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2601] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2602] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2603] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2604] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2605] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2606] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2607] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2608] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2609] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2610] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2611] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2612] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2613] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2614] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2615] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2616] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2617] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2618] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2619] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2620] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2621] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2622] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2623] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2624] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2625] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2626] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2627] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2628] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2629] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2630] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2631] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2632] open  {PO} : CertiFri.Stark.Profile
[2633] open  preO : CertiFri.Stark.Preset
[2634] open  hpreO : preO = CertiFri.Stark.Preset.balanced ∨ preO = CertiFri.Stark.Preset.fast ∨ preO = CertiFri.Stark.Preset.ultraZk
[2635] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some kO
[2636] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2637] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2638] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2639] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2640] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2641] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2642] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2643] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2644] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2645] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2646] open  preO : CertiFri.Stark.HidingPreset
[2647] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some kO
[2648] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2649] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2650] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2651] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2652] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2653] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2654] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2655] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2656] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2657] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2658] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2659] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2660] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2661] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2662] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2663] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2664] open  hTF : CertiFri.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2665] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2666] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2667] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2668] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2669] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2670] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2671] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2672] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2673] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2674] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2675] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2676] open  {extNames} : Fin (m + 1) → String
[2677] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2678] open  {pres} : Fin (m + 1) → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2679] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2680] open  vkDig : Fin (m + 1) → ByteArray
[2681] open  cb : Fin (m + 1) → ByteArray
[2682] open  hvk0 : (vkDig 0).size = 32
[2683] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2684] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2685] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2686] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2687] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2688] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2689] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2690] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2691] open (local)  i : Fin (m + 1)
[2692] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (Address.blake3Pure (cb i)).hash
[2693] open (local)  a : cb = cb✝ i
[2694] open  {fuels} : Fin k → ℕ
[2695] open  {extNames} : Fin k → String
[2696] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2697] open  {pres} : Fin k → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2698] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2699] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2700] open  vkDig : Fin k → ByteArray
[2701] open  cb : Fin k → ByteArray
[2702] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2703] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2704] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2705] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2706] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2707] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2708] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (Address.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, CertiFri.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = CertiFri.Stark.Preset.balanced ∨ pre = CertiFri.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ CertiFri.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ CertiFri.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ CertiFri.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (CertiFri.P3.Wire.encodeMessages #[]) pb = true
[2709] open (local)  i : Fin k
[2710] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2711] open (local)  i : Fin 3
[2712] open (local)  i : Fin (3 + 1)
[2713] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2714] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2715] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2716] open (local)  hopOut : Fin (3 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2717] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2718] open (local)  a : Class (((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2719] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2720] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2721] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2722] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2723] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2724] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2725] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2726] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2727] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2728] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2729] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2730] open (local)  hopOut : Fin (m + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2731] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2732] open (local)  a : Class (((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2733] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2734] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2735] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2736] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2737] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2738] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2739] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2740] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2741] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2742] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2743] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2744] open  {TF} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2745] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2746] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2747] open  {JointFails} : ByteArray → (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2748] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2749] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2750] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2751] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2752] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2753] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2754] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2755] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2756] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2757] open (local)  pins : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2758] open (local)  vkDig : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2759] open (local)  cb : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2760] open (local)  rootSpec : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2761] open  {InnerFails} : (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2762] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2763] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2764] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2765] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2766] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2767] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2768] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2769] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2770] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2519
[2771] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[2772] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 47520892552478720
[2773] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2774] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2775] open (local)  a : rows.length ≤ 2 ^ 39
[2776] open  hsz : key.size < 2 ^ 64
[2777] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2778] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2779] open  key : ByteArray
[2780] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2781] open  hm : Refine.Outer.NarrowCW.Matches prep
[2782] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2783] open  hsrc : LO.base.source = prep.environment.source
[2784] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2785] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2786] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2787] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2788] open  {pre} : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2789] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2790] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2791] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2792] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2793] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2794] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2795] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2796] open (local)  i : Fin 8
[2797] open  {predKey} : ByteArray
[2798] open  hsz : predKey.size < 2 ^ 64
[2799] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2800] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2801] open  {T} : CertiFri.P3.FixedKeygen.FixedTrace CertiFri.P3.Goldilocks
[2802] open  hsrc : L.base.source = prep.environment.source
[2803] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2804] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2805] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2806] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2807] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2808] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2809] open  hname : R.name = sel.resolved.name
[2810] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2811] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2812] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2813] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2814] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2815] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2816] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2817] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2818] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2819] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2820] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2821] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2822] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2823] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2824] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2825] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2826] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2827] open  h64 : Refine.Lenient.SampleBound 64 calls
[2828] open  cb₀ : ByteArray
[2829] open  hcb₀ : cb₀.size < 2 ^ 35
[2830] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb₀) = b
[2831] open (local)  a : cb = cb₀
[2832] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2833] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2834] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2835] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2836] open  vkDig₀ : ByteArray
[2837] open  hvk32 : vkDig₀.size = 32
[2838] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig
[2839] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
[2840] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2841] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2842] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2843] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2844] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2845] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2846] open  {x} : MultiStark.F
[2847] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2848] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2849] open (local)  a : ZMod.val x = 0
[2850] open  {ms} : StarkWire.BatchMessageList
[2851] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2852] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2853] open  {ws} : StarkWire.NatList
[2854] open  {wv} : Aiur.SourceValue MultiStark.F
[2855] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2856] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2857] open  weights : Refine.RepNatList h ws wv
[2858] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2859] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2860] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2861] open  {name} : String
[2862] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2863] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2864] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2865] open  hk : CertiFri.P3.Wire.decodeKey kb = some k
[2866] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2867] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2868] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2869] open  {kb'} : ByteArray
[2870] open  {cb'} : ByteArray
[2871] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2872] open  changed : CertiFri.P3.Wire.decodeClaims cb ≠ CertiFri.P3.Wire.decodeClaims cb'
[2873] open  {r0} : ℕ
[2874] open  {r1} : ℕ
[2875] open  {r2} : ℕ
[2876] open  {r3} : ℕ
[2877] open  {r4} : ℕ
[2878] open  {r5} : ℕ
[2879] open  {r6} : ℕ
[2880] open  {r7} : ℕ
[2881] open  {s0} : ℕ
[2882] open  {s1} : ℕ
[2883] open  {s2} : ℕ
[2884] open  {s3} : ℕ
[2885] open  {s4} : ℕ
[2886] open  {s5} : ℕ
[2887] open  {s6} : ℕ
[2888] open  {s7} : ℕ
[2889] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2890] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2891] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2892] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2893] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2894] open (local)  a : CertiFri.P3.Wire.PinnedBatch
[2895] open (local)  S : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2896] open (local)  a : CertiFri.P3.Wire.decodeBatchPinned pb = some a
[2897] open (local)  a : k.toPinnedSystem = some S
[2898] open  {dV} : StarkWire.Digest32Words
[2899] open  {dA} : StarkWire.Digest32Words
[2900] open  {len} : ℕ
[2901] open  {rowsK} : ℕ
[2902] open  {rowsP} : ℕ
[2903] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2904] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2905] open  hkb : kb.size ≤ 8 * rowsK + 7
[2906] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2907] open  hpb : pb.size ≤ 8 * rowsP + 7
[2908] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2909] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2910] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2911] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2912] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
