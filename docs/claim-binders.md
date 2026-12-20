# Claim binder inventory

507 theorems, 44643 binder occurrences.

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
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 734–740, 327, 741–751, 748, 752–755, 294–295, 744–749, 756–762, 294–295, 763, 299–300
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 764, 54, 765, 575–576, 766–767, 144, 768–770, 246, 232, 771, 193, 772–777, 190, 263, 189, 247–248, 778–783, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 55, 764, 54, 765, 575–576, 766–767, 144, 768–770, 246, 232, 771, 193, 772–777, 190, 263, 189, 247–248, 778–781, 788–789, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 370, 790–836, 53, 837–858, 6, 79, 859, 81, 223, 860–865
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 370, 866–867, 790–819, 868–869, 822–836, 53, 837–853, 870–871, 856–858, 6, 79, 859, 81, 223, 860–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–785
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 660, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–785
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–785
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 660, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–785
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–785
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 660, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–785
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 660, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 660, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 660, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 346, 324, 55, 894, 764, 54, 895–896, 575–576, 766–767, 769, 877, 144, 897, 770, 246, 232, 771, 193, 772–774, 898, 881, 190, 263, 189, 247–248, 778, 882–884, 899–900, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893
* `IxVM.Refinement.Endpoint.circuitComposed` — 144, 901–903, 141, 904–905, 145, 906–923, 176, 924, 178
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 144, 901–903, 141, 904–905, 145, 906–923, 176, 924, 178
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 144, 901–903, 141, 904–905, 145, 906–923, 176, 924, 178
* `Refine.Aggr.ChildObserved.single` — 925–927, 657, 928–935, 934, 936–940, 937–942, 939, 943, 939, 943–945, 934, 946–948, 934, 949–951, 939, 952–956, 937, 957, 939–940, 958–963, 947, 964, 958, 965, 947, 966–968, 962, 969, 947, 964, 967, 970, 962, 969, 947, 964, 967, 971, 962, 969, 947, 964, 967, 972, 962, 969, 947, 964
* `Refine.Aggr.FixedActive.result` — 973–980, 927, 981–985
* `Refine.Aggr.FixedAllowed.entry_blob` — 986–1003, 927, 1004–1034
* `Refine.Aggr.FixedBatch.body` — 973, 1035–1037, 927, 1038, 982, 1039–1047, 1046, 1048, 1046, 1049, 1046, 1050, 1046, 1051, 1046, 1052, 1046, 1053, 1046, 1054
* `Refine.Aggr.FixedBatch.calculations` — 973, 925, 1035, 927, 981–982, 1055–1056
* `Refine.Aggr.FixedBatch.canonical` — 925, 1057, 1035, 1058–1061
* `Refine.Aggr.FixedBatch.canonical_size` — 1062, 1035, 1063
* `Refine.Aggr.FixedBatch.entry` — 973, 1064, 926, 1057, 927, 1038, 982, 1039–1040, 1065, 932–935, 934, 936–940, 937–942, 939, 943, 939, 943–945, 934, 946–948, 934, 949–951, 939, 952–956, 937, 957, 939–940, 958–963, 947, 964, 958, 965, 947, 966–968, 962, 969, 947, 964, 967, 970, 962, 969, 947, 964, 967, 971, 962, 969, 947, 964, 967, 972, 962, 969, 947, 964, 1066–1068, 1046, 1069–1071, 1046, 1072
* `Refine.Aggr.FixedBatch.extract` — 973, 925, 1073, 54, 1074–1075, 987, 1076–1077, 927, 1038, 982, 1078–1082, 1046–1047, 1046, 1048, 1046, 1049, 1046, 1050, 1046, 1051, 1046, 1052, 1046, 1053, 1046, 1054, 1046, 1069, 1066–1068, 1083–1085, 1046, 1072, 1086–1090
* `Refine.Aggr.FixedBatch.pinned` — 925, 1057, 1035, 974, 1058–1061, 1091–1094
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 925, 974, 1095–1096
* `Refine.Aggr.FixedBinding.bridge` — 973, 1064, 1075, 986–987, 1076, 926–927, 981–982, 1097–1101, 1082, 1046, 1102
* `Refine.Aggr.FixedBinding.catalog` — 973, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1100, 1104, 1082, 1046, 1105, 1046, 1106
* `Refine.Aggr.FixedBinding.cross` — 973, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1100, 1107, 1082, 1046, 1105, 1046, 1106
* `Refine.Aggr.FixedBinding.discharge` — 973, 1108, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1100, 1109, 1082, 1046, 1105, 1046, 1106
* `Refine.Aggr.FixedBinding.dynamic` — 973, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1100, 1110, 1082, 1046, 1111, 1046, 1102, 1046, 1102
* `Refine.Aggr.FixedBinding.eval` — 973, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1100, 1112, 1082, 1046, 1105, 1046, 1106
* `Refine.Aggr.FixedBudget.extract` — 973, 925, 974, 1073, 54, 1074–1075, 987, 1076–1077, 927, 1038, 982, 1113–1114, 1091, 1093, 1079–1082, 1046–1047, 1046, 1048, 1046, 1049, 1046, 1050, 1046, 1051, 1046, 1052, 1046, 1053, 1046, 1054, 1046, 1069, 1066–1068, 1115, 1090
* `Refine.Aggr.FixedBudget.result` — 973, 925, 974, 1035, 927, 981, 1116, 982, 1117–1118, 1114, 1091, 1119, 1043, 1120–1122
* `Refine.Aggr.FixedChallenge.transcript` — 925, 1057, 974, 1035, 973, 1123, 1114, 1091, 1059, 1124, 1060, 1120, 1125–1128, 927, 981, 1116, 1129–1137, 1121, 1138–1140
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1141–1146, 45, 1147–1150, 61, 1151–1157
* `Refine.Aggr.FixedChildBridge.of_leaf` — 925, 1158–1160, 47–48, 1161, 826, 1162–1166, 1090, 1167
* `Refine.Aggr.FixedChildBridge.of_recursive` — 925, 45, 1158–1160, 47–48, 1168–1169, 1162, 61, 1170–1178
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1141–1146, 1169, 45, 1159–1160, 1149–1150, 1179–1182
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 304, 1057, 1062, 1183–1186
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 304, 1057, 1062, 1183–1185, 1187
* `Refine.Aggr.FixedClaims.leaf` — 927, 1188–1189, 1038, 982, 1190, 926, 1191, 973, 54, 1057, 1077, 1192–1197, 1080, 1198–1206
* `Refine.Aggr.FixedClaims.recursive` — 927, 1188–1189, 1038, 982, 1190, 926, 1191, 973, 1158–1159, 1207, 1074, 1208–1209, 1077, 1210–1211, 1192–1193, 1212–1215, 1194–1195, 1216–1217, 1196, 1040, 1197, 1218–1223, 1203, 1224–1231, 1089, 1232–1233
* `Refine.Aggr.FixedComp.result` — 973, 1234–1235, 927, 1038, 982, 1236–1257, 926, 1258–1261
* `Refine.Aggr.FixedDispatch.leaf` — 973, 1064, 1074, 927, 1038, 982, 54, 1075, 987, 1076–1077, 1262–1263, 1197, 1080, 1264–1265, 1046, 1266, 1066–1068, 1046, 1072
* `Refine.Aggr.FixedDispatch.recursive` — 973, 1158–1159, 1074, 1077, 927, 1038, 982, 1262, 1040, 1197, 1218–1220, 1267–1269, 1089, 1232–1233
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270, 1160, 982, 1271–1272, 1046, 1111, 1046, 1102
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 973, 925, 45, 1158–1160, 982, 47–48, 1168, 1161, 1169, 826, 1162, 61, 1163, 1170, 1164, 1171–1172, 1165, 1173–1174, 1273–1274, 1176, 1090, 1167, 1177–1178
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 973, 1160, 982, 1275–1277, 1046, 1111, 1046, 1102, 1278–1279
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1280–1282
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270, 1160, 1283, 1271, 1284–1286
* `Refine.Aggr.FixedEntry.result` — 973, 1076, 1103, 926–927, 981–982, 1287–1288, 1046, 1102
* `Refine.Aggr.FixedEval.result` — 973, 1289–1290, 1241, 1291–1295, 926–927, 1038, 982, 1296–1299
* `Refine.Aggr.FixedExecution.calls` — 973, 925, 1057, 974, 1035, 982, 1300, 1114, 1091, 1301, 1120, 1082, 1302–1303
* `Refine.Aggr.FixedExecution.extract` — 973, 925, 974, 1073, 54, 1074–1075, 987, 1076–1077, 927, 1038, 982, 1300, 1114, 1091, 1093, 1079–1082, 1046–1047, 1046, 1048, 1046, 1049, 1046, 1050, 1046, 1051, 1046, 1052, 1046, 1053, 1046, 1054, 1046, 1069, 1066–1068, 1304–1305, 1090
* `Refine.Aggr.FixedFingerprint.result` — 973, 1290, 1241, 1291, 1306, 1289, 657, 1307–1311, 926–927, 981–982, 1312–1315, 1298, 1316–1319
* `Refine.Aggr.FixedInputs.pull` — 973–974, 1289, 1320, 927, 981, 1077, 982, 1321–1325
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 973, 927, 1038, 1135, 926, 1073, 1326–1329
* `Refine.Aggr.FixedLimbs.result` — 973, 1330, 927, 981, 1077, 982, 1331–1332
* `Refine.Aggr.FixedLoader.load_sys_one` — 1064, 1075, 926–927, 1038, 982, 1333, 1265, 1334–1335
* `Refine.Aggr.FixedLogup.result` — 973, 1289, 1306, 657, 1336–1337, 1290, 1241, 1246, 1338–1339, 1308, 927, 1248–1257, 1340, 1293, 1341, 1258, 1342–1356, 926, 1038, 982, 1357–1364
* `Refine.Aggr.FixedLookup.lookup` — 973–974, 1289, 1320, 927, 981, 1077, 982, 1365, 1323–1324, 1366
* `Refine.Aggr.FixedMaps.circuit` — 973, 927, 981, 1077, 982, 1320, 974, 1367–1369
* `Refine.Aggr.FixedMeta.read` — 973–975, 1320, 1236, 927, 981–982, 1077, 1370–1382, 1369, 1383–1393
* `Refine.Aggr.FixedNode.circuit` — 973–975, 1320, 1236, 927, 981, 1077, 982, 1394, 1382, 1369
* `Refine.Aggr.FixedNode.reads` — 973–974, 1289–1290, 1395–1396, 1320, 927, 981, 1077, 982, 1397–1398
* `Refine.Aggr.FixedOodLoop.result` — 973–974, 1399–1411, 1244, 1242–1243, 1246, 1412–1413, 1250, 1256, 1414–1423, 926–927, 1038, 1135, 1424–1440
* `Refine.Aggr.FixedPair.pair` — 973, 1441–1442, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1443–1444, 1082, 1046, 1105, 1046, 1106
* `Refine.Aggr.FixedPair.structural` — 973, 1441–1442, 1064, 1075, 986–987, 1076, 1103, 926–927, 981–982, 1443, 1445, 1082, 1046, 1105, 1046, 1106
* `Refine.Aggr.FixedPair.wrap` — 973, 1108, 1064, 1075, 986–987, 1076, 926–927, 981–982, 1446, 1443, 1447, 1046, 1102, 1279, 1448–1450
* `Refine.Aggr.FixedParent.child` — 973, 925, 974, 1158–1159, 1074, 1077, 927, 981–982, 1451, 1114, 1091, 1093, 1452–1458, 1082, 1302
* `Refine.Aggr.FixedParent.covered_miss_le` — 121, 1459, 26, 1460
* `Refine.Aggr.FixedParent.extract` — 973, 925, 974, 1159–1160, 927, 981–982, 926, 1461, 1451, 1114, 1091, 1093, 1456, 1462–1463, 1082, 1302, 1046, 1102, 1464–1467
* `Refine.Aggr.FixedParent.of_replay` — 973, 925, 974, 1159–1160, 927, 981, 926, 982, 1468–1469, 1046, 1102, 1464–1467
* `Refine.Aggr.FixedPinLoop.result` — 973, 975–976, 1470–1471, 1116, 1472, 926–927, 981–982, 1473–1478
* `Refine.Aggr.FixedPinRows.result` — 973–976, 1479, 977, 1480, 978, 1130, 927, 981–982, 1481–1484
* `Refine.Aggr.FixedPolicy.extract` — 973, 925, 974, 1073, 54, 1074–1075, 987, 1076–1077, 927, 1038, 982, 1485, 1114, 1091, 1093, 1079–1082, 1046–1047, 1046, 1048, 1046, 1049, 1046, 1050, 1046, 1051, 1046, 1052, 1046, 1053, 1046, 1054, 1046, 1069, 1066–1068, 1084, 1486, 1090
* `Refine.Aggr.FixedPolicy.tableFacts` — 973–974, 982, 1035, 927, 981, 925, 1487, 1040, 1058, 1091, 1488, 1055
* `Refine.Aggr.FixedPolicy.widths` — 973–974, 982, 1035, 927, 981, 1489, 1043, 1055, 1490
* `Refine.Aggr.FixedPrep.merkle` — 973, 927, 981, 1191, 982, 1491–1493
* `Refine.Aggr.FixedPrep.result` — 973, 927, 981, 1191, 982, 1491–1493
* `Refine.Aggr.FixedRangeEntry.child` — 973, 1158–1159, 927, 981, 926, 982, 1074, 1494, 1218–1220, 1495, 1268–1269, 1046, 1102, 1089, 1232–1233
* `Refine.Aggr.FixedRangeEntry.join` — 973, 1158–1159, 927, 981, 926, 1103, 982, 1494, 1218–1220, 1496, 1268–1269, 1046, 1497, 1046, 1498, 1046, 1102, 1089, 1232–1233, 1046, 1102, 1089, 1232–1233, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102
* `Refine.Aggr.FixedRangeEntry.leaf` — 973, 927, 981, 926, 1103, 982, 1499–1500, 1326, 1494, 1501–1503, 1268, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102
* `Refine.Aggr.FixedRangeEntry.output` — 973, 927, 981, 926, 1103, 982, 1494, 1504, 1082
* `Refine.Aggr.FixedRangeEntry.root` — 973, 1158–1159, 927, 981, 926, 1103, 982, 1326, 1494, 1501, 1505, 1218–1220, 1506, 1268–1269, 1046, 1497, 1046, 1102, 1089, 1232–1233, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102, 1046, 1102
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 121, 1459, 26, 1460
* `Refine.Aggr.FixedRangeExecution.extract` — 973, 925, 974, 1159–1160, 927, 981, 926, 982, 1507, 1468, 1302, 1046, 1102, 1464–1467
* `Refine.Aggr.FixedRangeExecution.of_replay` — 973, 925, 974, 1159–1160, 927, 981, 926, 982, 1507, 1468–1469, 1046, 1102, 1464–1467
* `Refine.Aggr.FixedRangeLeaf.verify` — 973, 925, 974, 982, 981, 1508–1510, 1193, 1511, 1116, 1129, 1472, 1131–1134, 1512–1513, 1114, 1091, 1514–1521, 1082, 1302, 1522–1524, 1046, 1102, 1046, 1102
* `Refine.Aggr.FixedRangeTree.join` — 925, 974, 1158–1160, 1525–1528, 1526–1536
* `Refine.Aggr.FixedRangeTree.leaf` — 925, 974, 1158–1160, 1537
* `Refine.Aggr.FixedRangeTree.reconstruct` — 925, 974, 1158–1159, 1508, 1538–1547, 1522–1523
* `Refine.Aggr.FixedRangeTree.result` — 925, 974, 1158–1160, 1114, 1091, 1059, 1093, 1548, 1526–1528, 1549–1552, 1176, 1090
* `Refine.Aggr.FixedRecursive.extract_lenient` — 973, 1064, 1207, 1074, 926, 1553, 927, 1210, 1038, 1214–1215, 1554, 1040, 1555–1557, 1229–1230, 1558–1559, 932–935, 934, 936–940, 937–942, 939, 943, 939, 943–945, 934, 946–948, 934, 949–951, 939, 952–956, 937, 957, 939–940, 958–963, 947, 964, 958, 965, 947, 966–968, 962, 969, 947, 964, 967, 970, 962, 969, 947, 964, 967, 971, 962, 969, 947, 964, 967, 972, 962, 969, 947, 964
* `Refine.Aggr.FixedRecursive.extract_pinned` — 973, 1064, 1207, 1074, 926, 1553, 927, 1210, 1038, 1214–1215, 1554, 1040, 1555–1557, 1229–1231, 1558–1560, 1089, 1232
* `Refine.Aggr.FixedRecursive.result` — 973, 1207, 1074, 926–927, 1210, 1038, 1214–1215, 1554, 1158–1159, 1040, 1218, 1221, 1557, 1229–1231, 1558–1559, 1561–1563, 1089, 1232–1233
* `Refine.Aggr.FixedRomPull.result` — 973–974, 1289, 1320, 927, 981, 1077, 982, 1564–1569
* `Refine.Aggr.FixedRoots.facts` — 973–974, 1320, 975, 1236–1237, 1570, 1382, 1571
* `Refine.Aggr.FixedRoots.result` — 973, 1289, 1306, 657, 1290, 1572, 1241, 1291, 1347, 1246, 1414, 1422, 926–927, 981–982, 1573–1574, 1341, 1575–1578, 1298, 1579
* `Refine.Aggr.FixedSamples.bound` — 982, 1580–1583, 926–927, 1038, 1584–1587
* `Refine.Aggr.FixedSamples.covered_failure_le` — 121, 1459, 26, 1460
* `Refine.Aggr.FixedSamples.failure` — 982, 1588, 1068, 1589–1590, 1068, 1591
* `Refine.Aggr.FixedSamples.twoRejected` — 1149, 982, 1592, 1588
* `Refine.Aggr.FixedShard.result` — 657, 973–974, 1399, 1593–1596, 1242–1243, 1597, 1480, 1116, 1598–1602, 1130, 926–927, 1038, 982, 1603–1623
* `Refine.Aggr.FixedShardLoop.shards` — 973, 925, 1057, 1035, 982, 1624, 1301, 1303, 927, 981, 1116, 1472, 1130, 1134, 1131–1133, 1625, 1077, 1135, 1626–1635
* `Refine.Aggr.FixedSplit.result` — 973–975, 1636, 1403, 976, 1480, 927, 981, 979–980, 1472, 1601, 1129, 982, 1637–1643
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 973, 925, 45, 974, 1169, 826, 1270, 1644
* `Refine.Aggr.FixedTraversal.extract_range` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270–1271, 1645–1647, 1160, 1648–1650, 1176, 1651–1656
* `Refine.Aggr.FixedTraversal.extract_tree` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270–1271, 1645–1647, 1160, 1657, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1665–1667
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1668
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 973, 925, 974, 1169, 1669–1673
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1665, 1674–1677, 1046, 1102, 1678, 1522–1523, 1526–1528, 1526–1528, 1679–1684
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270–1271, 1645–1646, 1160, 1685–1686, 1649–1650, 1176, 1090, 1687, 1653–1656
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1665, 1674–1676, 1688–1690, 1046, 1102, 1678
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 925, 47–48, 826, 1160, 1150, 1155
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270–1271, 1645–1647, 1508, 1691–1692
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1665, 1674, 1693–1694
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1665, 1674, 1695
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1169, 1159–1160, 1150, 1696
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1169, 826, 1697, 1159–1160, 1150, 1698
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 973, 925, 45, 974, 1169, 1270, 1645–1647, 1160, 1665, 1674, 1699
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 973, 925, 45, 974, 47–48, 1168, 1161, 1169, 826, 1270–1271, 1645–1646, 1700–1702, 1176
* `Refine.Aggr.FixedVerifiedNode.extract` — 1703, 925, 974, 54, 47–48, 52–53, 50–51, 1141–1146, 1149, 45, 1647, 1704–1707, 1507, 1451, 1114, 1091, 1093, 1708–1709, 594, 1710, 596–598, 1711–1713, 178, 1714–1715, 1046, 1102, 1464–1467
* `Refine.Aggr.FixedVerifier.acceptance` — 973, 925, 1057, 974, 1035, 982, 927, 981, 1300, 1114, 1091, 1093, 1301, 1120, 1082, 1055, 1716, 1302–1303, 1090
* `Refine.Aggr.FixedVerifier.extract` — 973, 925, 974, 1073, 54, 1074–1075, 987, 1076–1077, 927, 1038, 982, 1451, 1114, 1091, 1093, 1079–1082, 1046–1047, 1046, 1048, 1046, 1049, 1046, 1050, 1046, 1051, 1046, 1052, 1046, 1053, 1046, 1054, 1046, 1069, 1066–1068, 1304, 1090
* `Refine.Aggr.FixedVerifier.gates` — 973, 925, 974, 1073, 54, 1074–1075, 987, 1076–1077, 927, 1038, 982, 1451, 1114, 1091, 1093, 1079–1082, 1269, 1717, 233, 1718–1720, 1090, 1721
* `Refine.Aggr.FixedVerifier.ood` — 973–974, 1399, 1722, 1403–1411, 1244, 1242–1243, 1246, 1412–1413, 1250, 1256, 1414–1423, 926–927, 1038, 1135, 1424–1440
* `Refine.Aggr.FixedVerifier.output` — 925, 1057, 1035, 54, 1554, 1077, 1301, 1723–1726
* `Refine.Aggr.FixedVerifier.shards` — 973, 925, 1057, 974, 1035, 982, 927, 981, 1727–1728, 1114, 1091, 1301, 1120, 1082, 1302, 1055, 1729, 1593, 1320, 1595, 1480, 1116, 1472, 1599, 1602, 1600–1601, 1130, 926–927, 981, 1135, 1730, 1626, 1731–1741, 1483, 1742
* `Refine.Aggr.FixedWeights.weights` — 973–974, 982, 927, 1038, 1077, 1743–1747
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 384, 346, 324, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1757–1758, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893, 864–865
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893, 864–865
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1755–1756, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893, 864–865
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 384, 346, 324, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 247–248, 778–781, 1757–1758, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893, 864–865
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 384, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 832, 1760–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1169, 826, 1647, 1159, 1779, 1646, 43–44, 1162, 1780–1788
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1169, 826, 1647, 1789, 1646, 43–44, 1790–1792, 1783–1788
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1169, 826, 1793, 1647, 1789, 1646, 43–44, 1794–1795, 1792, 1796
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1169, 826, 1647, 1149, 1646, 1797–1803, 1162, 1804, 1780, 1805–1809, 1806–1808, 1810, 1784–1788, 1784–1788, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858–1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858–1870, 74–77, 1871, 1878, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 384, 370, 101–102, 1879, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858–1862, 1865, 1880, 1866–1869, 1176, 1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1865, 1880, 1866–1869, 1176, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 384, 370, 101–102, 1879, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858–1862, 1865, 1880, 1866–1869, 1176, 1870, 74–77, 1871, 1878, 79–91, 88–90, 1873, 1865, 1880, 1866–1869, 1176, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 384, 370, 101–102, 1881, 104, 1882, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 1859–1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 384, 370, 1883–1889, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 1859–1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 384, 370, 1883–1889, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1859–1870, 74–77, 1871, 1878, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 384, 370, 1883–1889, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 1859–1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 384, 346, 324, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858–1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811, 1890, 464, 471–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 384, 346, 324, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858–1870, 74–77, 1871, 1878, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811, 1890, 464, 471–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299–300, 476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858–1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858–1870, 74–77, 1871, 1878, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 1870, 74–77, 1871–1872, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 384, 370, 101–102, 1881, 104, 1882, 49, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858, 71–77, 1891, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1881, 67–70, 67–69, 1858, 71–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1898, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858, 71–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 123, 101–102, 67–70, 67–69, 1858, 71–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 384, 370, 101–102, 1899, 104, 1900, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858, 71–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1899, 67–70, 67–69, 1858, 71–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 384, 370, 1883–1889, 49, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858, 71–77, 1891, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 1883–1889, 67–70, 67–69, 1858, 71–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 384, 370, 101–102, 1881, 104, 1882, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1881, 67–70, 67–69, 1858, 96, 72–77, 1902, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1898, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858, 96, 72–77, 1902, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 123, 101–102, 67–70, 67–69, 1858, 96, 72–77, 1902, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 384, 370, 101–102, 1899, 104, 1900, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858, 96, 72–77, 1902, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1899, 67–70, 67–69, 1858, 96, 72–77, 1902, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 384, 370, 1883–1889, 45, 47, 50, 52, 61–63, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858, 96, 72–77, 1901, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 1883–1889, 67–70, 67–69, 1858, 96, 72–77, 1902, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1647, 1158–1159, 1183, 1903–1909
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1647, 1910
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1647, 47–48, 52–53, 50–51, 1141–1146, 1149, 45, 1704–1706, 1911
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1647, 43–44, 1159–1160, 1912–1917
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1647, 47–48, 52–53, 50–51, 1141–1146, 1149, 45, 43–44, 1704–1706, 1918–1920, 1911, 1921–1923, 1917
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1141–1144, 45, 43–44, 1924–1925, 1704–1706, 1918–1920, 1926–1927, 1927–1929, 1921–1923, 1917, 1930–1931, 87, 1932–1933, 1784–1788
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1159–1160, 1912
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1169, 826, 1159–1160, 43–44, 1934, 1149, 1935, 1646, 1936–1939, 1784–1788
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1169, 43–44, 370, 55, 1940–1941, 831, 834, 877, 832, 1942–1943, 826, 46, 48, 53, 1846–1849, 1944, 1894, 66, 64, 1853, 1895–1896, 495, 1945–1955, 26, 1956–1961, 88–90, 1873, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1647, 1159–1160, 1912
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1647, 1962, 47–48, 1963–1969, 1149, 1970–1974
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1647, 1962, 47–48, 1963, 1970–1971
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1899, 104, 1900, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 6, 71–77, 1991, 79, 1992, 81, 1993–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 384, 370, 123, 101–102, 1898, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 6, 96, 72–77, 2004, 79, 1992, 81, 1993–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1899, 104, 1900, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 71–77, 1991, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1898, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 96, 72–77, 2004, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1899, 104, 1900, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1991, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 123, 101–102, 1898, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 2004, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2028, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 2029–2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 71–77, 1991, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2028, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 6, 2029–2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 96, 72–77, 2004, 79, 1992, 81, 1993, 1995–1996, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2028, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 2038–2039, 2029–2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2040–2041, 71–77, 1991, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 384, 370, 2028, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2038–2039, 2029–2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2034, 594, 2035, 596–598, 2036–2037, 2040–2041, 96, 72–77, 2004, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 495, 1954, 2049, 1946, 2050–2052, 1955, 26, 1956, 2053
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 121, 1459, 26, 1460
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 121, 1459, 26, 1460
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 121, 1459, 26, 1460
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1149, 1539, 2054–2056
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 973, 925, 45, 974, 47–48, 53, 1168, 1161, 1169, 826, 1270, 370, 1271, 55, 1940–1941, 831, 834, 877, 832, 1942–1943, 1846–1849, 1944, 1894, 66, 1853, 1895, 2057, 1645–1647, 1160, 1657, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058–2059, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 973, 925, 45, 974, 47–48, 53, 1168, 1161, 1169, 826, 1270, 370, 1271, 55, 1940–1941, 831, 834, 877, 832, 1942–1943, 1846–1849, 1944, 1894, 66, 1853, 1895, 2057, 1798, 1802, 2060, 1057, 2061–2063, 1645–1646, 1160, 2064, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058–2059, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 2065–2066
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 925, 47–48, 53, 826, 370, 55, 1940–1941, 831, 834, 877, 832, 1942–1943, 1846–1849, 1944, 1894, 66, 1163, 1853, 1895, 2057, 2067–2071, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811, 2072, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1835, 2073, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 2074, 1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 2074, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 973, 925, 45, 974, 47–48, 52–53, 50–51, 1141–1144, 1168, 1161, 1169, 826, 1270, 1924–1925, 1271, 62–63, 2075, 1926–1927, 2076, 1927, 2077–2081, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 925, 1057, 1062, 54, 1717, 233, 1718–1719, 1058, 2082, 1723, 1720–1721
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 866, 790–813, 815–818, 868–869, 819, 2121–2126, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 101–102, 1881, 104, 2132–2163
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 101–102, 1881, 104, 2132–2162, 2164
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 123, 101–102, 1898, 2133–2162, 2165
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 101–102, 1899, 104, 2166, 2133–2162, 2167
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2121–2126, 2129, 2133–2150, 2168, 2151, 2169, 2153–2159, 2170, 2161–2162, 2171–2172
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2122, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 2133–2137, 2182, 2139–2141, 2183–2185, 2145–2146, 2148, 2186–2188, 2156, 2189–2192
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 2123, 2122, 2126, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 101–102, 1881, 104, 2132–2137, 2193, 2139–2141, 2194–2196, 2145–2146, 2149, 2148, 2186, 2197–2199, 2157, 2156, 2189, 2200–2203
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 2123, 2122, 2126, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 123, 101–102, 1898, 2133–2137, 2193, 2139–2141, 2194–2196, 2145–2146, 2149, 2148, 2186, 2197–2199, 2157, 2156, 2189, 2200–2202, 2204
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 2123, 2122, 2126, 2125, 2173–2176, 2008–2009, 2177, 2011–2013, 2178–2181, 101–102, 1899, 104, 2166, 2133–2137, 2193, 2139–2141, 2194–2196, 2145–2146, 2149, 2148, 2186, 2197–2199, 2157, 2156, 2189, 2200–2202, 2205
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 2123, 2122, 2126, 2125, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2168, 2209–2211, 2157, 2156, 2158, 2212–2216
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 384, 370, 867, 2083–2100, 2217–2218, 2103–2109, 2219–2220, 831, 834, 2221, 832, 2222, 835–836, 53, 837–841, 2223–2224, 845–847, 849–850, 2225–2229, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 2123, 2122, 2126, 2125, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2168, 2209–2211, 2157, 2156, 2158, 2212–2216
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2122, 2125, 2133–2137, 2230, 2139–2141, 2231–2233, 2145–2146, 2148, 2168, 2234, 2156, 2235–2237
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2122, 2125, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242–2243, 2158, 2156, 2244–2247
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 384, 346, 324, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 767, 769, 877, 144, 878, 770, 246, 232, 771, 193, 772–774, 2248, 881, 190, 263, 189, 2249, 778, 882–884, 2250–2251, 6, 79, 216, 81, 224, 785
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1797–1798, 47–48, 1169, 826, 1799–1802, 1646, 1149, 2252–2254, 1057, 2062, 2255–2256, 1784–1788, 1784–1788, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 2257, 2066
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1169, 826, 1159–1160, 1912, 2258–2259
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1169, 2260, 1919–1920, 1647, 2261–2263
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 370, 206, 258–259, 1980, 261, 1981–1990, 43–44, 47, 1169, 55, 1940–1941, 831, 834, 877, 832, 1942–1943, 826, 46, 48, 53, 1846–1849, 1944, 1894, 66, 64, 1853, 1895–1896, 2264–2266, 77, 2267, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 370, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 43–44, 47, 1169, 55, 1940–1941, 831, 834, 877, 832, 1942–1943, 826, 46, 48, 53, 1846–1849, 1944, 1894, 66, 64, 1853, 1895–1896, 2264–2266, 77, 2267, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 239, 2281, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 1870, 74–77, 2282, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 1870, 74–77, 2282, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2284–2285, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 239, 2286, 241, 2287–2289, 242, 2290–2293, 1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 239, 2281, 241, 2287–2289, 242, 2290–2292, 2294, 1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 384, 370, 2295–2296, 1885–1887, 2297, 1889, 2298–2311, 102, 206, 258–259, 1980, 261, 1981–1990, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1859–1863, 2312, 1865–1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863, 2312, 1865–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 206, 258–259, 1980, 261, 1981–1990, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1980, 261, 1981–1990, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1881, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 258–259, 1980, 261, 1981–1990, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1980, 261, 1981–1990, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 1883–1889, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 206, 258–259, 1980, 261, 1981–1990, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 96, 72–77, 1902, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1980, 261, 1981–1990, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1881, 96, 72–77, 1902, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 258–259, 1980, 261, 1981–1990, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 96, 72–77, 1902, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 258–259, 1980, 261, 1981–1990, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 1883–1889, 96, 72–77, 1902, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 384, 370, 101–102, 206, 258–259, 1980, 261, 1981–1990, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858–1870, 74–77, 1871–1872, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258–259, 1980, 261, 1981–1990, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858–1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1859–1870, 74–77, 1871, 1878, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 71–77, 1897, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 71–77, 1897, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 96, 72–77, 1902, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 96, 72–77, 1902, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1897, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1881, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1897, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 1876–1877, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1897, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 1883–1889, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1897, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1902, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 101–102, 1881, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1902, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1902, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 384, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 1883–1889, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1902, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 384, 370, 101–102, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1857, 6, 67–70, 67–69, 1858–1870, 74–77, 1871–1872, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 67–70, 67–69, 1858–1870, 74–77, 1871, 1878, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258–261, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 258–261, 2005, 1981–1983, 2007, 2317, 2313, 1986, 2314–2316, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1718, 2318, 206, 258–259, 2319, 261, 2005, 1981–1983, 2128, 2008–2014, 2313, 1986, 2320, 2315–2316, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2005, 208–210, 1981–1983, 2128, 2321–2323, 2313, 1986, 2324, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2007, 2317, 2015–2017, 1986, 2018–2019, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2128, 2008–2014, 2021, 2016–2017, 1986, 2018–2019, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 206, 2005, 208–209, 2006, 1982–1983, 2128, 2321, 2021, 2016–2017, 1986, 2018–2019, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1870, 74–77, 1871, 1878, 79, 2023, 81, 2024, 1999, 2025–2026, 2002, 2027, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 258–259, 1980, 261, 1981–1990, 101–102, 1881, 104, 1882, 49, 57, 2325, 71–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 258–259, 1980, 261, 1981–1990, 2327–2333, 49, 57, 2325, 71–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 384, 370, 206, 258–259, 1980, 261, 1981–1990, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 48, 53, 1850–1852, 66, 1854, 1876–1877, 49, 2334, 2325, 71–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 258–259, 1980, 261, 1981–1990, 101–102, 1881, 104, 1882, 2335, 96, 72–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 258–259, 1980, 261, 1981–1990, 2327–2333, 2335, 96, 72–73, 2264–2266, 77, 2326, 79, 216, 81, 1994, 224, 2268, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 384, 370, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 48, 53, 1850–1852, 66, 1854, 1876–1877, 49, 2334, 2325, 71–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 384, 370, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 47, 2335, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 48, 53, 1850–1852, 66, 1854, 1876–1877, 96, 72–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 101–102, 1881, 104, 1882, 49, 57, 2325, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 2327–2333, 49, 57, 2325, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 101–102, 1881, 104, 1882, 2335, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 206, 2005, 208–209, 2006, 1982–1983, 2020, 1985, 2021, 2016–2017, 1986, 2018–2019, 2327–2333, 2335, 213–218, 88, 2022, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–73, 2264–2266, 77, 2336, 79, 216, 81, 224, 226, 2269, 87–88, 2270, 90, 2271, 88, 2270, 92–93, 2271, 88, 2270, 2272
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 101–102, 1881, 104, 1882, 49, 57, 2325, 2337–2340, 2340–2343, 2340–2342, 2344, 71–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 101–102, 1899, 104, 1900, 49, 57, 2325, 2337–2340, 2340–2343, 2340–2342, 2344, 71–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 2327–2333, 49, 57, 2325, 2337–2340, 2340–2343, 2340–2342, 2344, 71–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 101–102, 1881, 104, 1882, 2335, 2337–2340, 2340–2343, 2340–2342, 2344, 96, 72–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 2327–2333, 2335, 2337–2340, 2340–2343, 2340–2342, 2344, 96, 72–73, 2345–2347, 77, 2348, 79, 216, 81, 1994, 224, 2268, 226, 2349–2352, 87–88, 2353, 90, 2354, 88, 2353, 92–93, 2354, 88, 2353, 2355–2356
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 48, 53, 1850–1852, 66, 1854, 1876–1877, 49, 2334, 2325, 2357–2358, 2339, 2040, 2040, 2341–2343, 2040, 2341–2342, 2344, 71–73, 2359–2361, 77, 2362, 79, 216, 81, 1994, 224, 2268, 226, 2349, 2363–2365, 87–88, 2366, 90, 2367, 88, 2366, 92–93, 2367, 88, 2366, 2368–2369
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 48, 53, 1850–1852, 66, 1854, 1876–1877, 101–102, 1899, 104, 1900, 49, 2334, 2325, 2370–2372, 2339, 2373, 2373, 2341–2343, 2373, 2341–2342, 2344, 71–73, 2374–2376, 77, 2377, 79, 216, 81, 1994, 224, 2268, 226, 2349, 2378–2380, 87–88, 2381, 90, 2382, 88, 2381, 92–93, 2382, 88, 2381, 2383–2384
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 384, 370, 47, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 48, 53, 1850–1852, 66, 1854, 1876–1877, 2327–2333, 49, 2334, 2325, 2370–2372, 2339, 2373, 2373, 2341–2343, 2373, 2341–2342, 2344, 71–73, 2374–2376, 77, 2377, 79, 216, 81, 1994, 224, 2268, 226, 2349, 2378–2380, 87–88, 2381, 90, 2382, 88, 2381, 92–93, 2382, 88, 2381, 2383–2384
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 866, 790–813, 815–818, 868–869, 819, 101–102, 1881, 104, 2132–2137, 2385, 2139–2141, 2386, 2207, 2387, 2145–2149, 2388–2390, 2155–2157, 2391–2394
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 866, 790–813, 815–818, 868–869, 819, 123, 101–102, 1898, 2133–2137, 2385, 2139–2141, 2386, 2207, 2387, 2145–2149, 2388–2390, 2155–2157, 2391–2393, 2395
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 866, 790–813, 815–818, 868–869, 819, 101–102, 1899, 104, 2396, 2133–2137, 2385, 2139–2141, 2386, 2207, 2387, 2145–2149, 2388–2390, 2155–2157, 2391–2393, 2397
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 2121–2122, 2127, 2124–2125, 1981–1984, 2398–2399, 2130–2131, 2133–2137, 2400, 2139–2141, 2401, 2207, 2402, 2145–2148, 2150, 2403–2405, 2155–2156, 2158, 2406–2409
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 2121–2122, 2127, 2124–2125, 1982–1983, 2128, 2008–2014, 2129–2131, 2133–2137, 2400, 2139–2141, 2401, 2207, 2402, 2145–2148, 2150, 2403–2405, 2155–2156, 2158, 2406–2408, 2410
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 101–102, 1881, 104, 2132–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2413
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 384, 370, 867, 2083–2100, 2217–2218, 2103–2109, 2219–2220, 831, 834, 2221, 832, 2222, 835–836, 53, 837–841, 2223–2224, 845–847, 849–850, 2225–2229, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 101–102, 1881, 104, 2132–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2413
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 123, 101–102, 1898, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2414
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1840–1841, 47, 52, 50, 1169, 1842–1844, 2117–2120, 1982–1983, 2127–2128, 2008–2014, 2130–2131, 2123, 2122, 2126, 2125, 2129, 101–102, 1899, 104, 2396, 2133–2137, 2193, 2139–2141, 2206–2208, 2145–2146, 2149, 2148, 2150, 2209, 2411, 2211, 2157, 2156, 2158, 2212, 2412, 2214, 2415
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1982–1983, 2127, 2007–2014, 2416, 2130–2131, 2122, 2125, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242, 2417, 2158, 2156, 2244, 2418–2419
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2122, 2125, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242, 2417, 2158, 2156, 2244, 2418, 2420
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 1982–1983, 2127–2128, 2008–2014, 2129–2131, 2122, 2125, 2133–2137, 2238, 2139–2141, 2239–2241, 2145–2146, 2150, 2148, 2242–2243, 2158, 2156, 2244–2246, 2421
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 384, 370, 790–813, 815–821, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–853, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2427–2428, 2155–2156, 2429–2432
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 384, 370, 790–802, 2121, 803–813, 815–819, 2124, 820–821, 2083–2111, 831–832, 2112, 834–836, 53, 2122, 837–841, 2113–2114, 844–847, 849–853, 2125, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2433–2434, 2155–2156, 2429–2431, 2435
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 384, 370, 790–813, 815–821, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–853, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2427–2428, 2155–2156, 2429–2431, 2436
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 384, 370, 790–802, 2121, 803–813, 815–819, 2124, 820–821, 2083–2111, 831–832, 2112, 834–836, 53, 2122, 837–841, 2113–2114, 844–847, 849–853, 2125, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2433–2434, 2155–2156, 2429–2431, 2437
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 384, 370, 790–813, 815–821, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–853, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2427, 2438, 2155–2156, 2429, 2439–2440
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 384, 370, 790–802, 2121, 803–813, 815–819, 2124, 820–821, 2083–2111, 831–832, 2112, 834–836, 53, 2122, 837–841, 2113–2114, 844–847, 849–853, 2125, 2422–2423, 2133–2137, 2424, 2139–2141, 2425, 2240, 2426, 2145–2148, 2433, 2441, 2155–2156, 2429, 2439, 2442
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 248, 778–781, 1755–1756, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446–2450
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 384, 346, 324, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 2451, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 248, 778–781, 180, 1755–1756, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446, 2452, 2448–2449, 2453
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 2451, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 248, 778–781, 180, 1755–1756, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446, 2452, 2448, 2454–2456
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 767, 769, 877, 144, 878, 770, 246, 232, 2451, 771, 193, 772–774, 2248, 881, 190, 263, 189, 248, 778, 882–884, 180, 2250–2251, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446, 2452, 2448, 2454–2455, 2457
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 767, 144, 1753, 769–770, 246, 232, 771, 193, 772–774, 1754, 880, 777, 190, 263, 189, 248, 778–781, 1755–1756, 2133–2137, 2443, 2139–2141, 2444, 2232, 2445, 2145–2146, 2446–2448, 2454–2455, 2458
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2459–2464
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2459–2460, 2463, 2461–2462, 2465
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2459–2460, 2466, 2463, 2461–2462, 2467–2468
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2459–2463, 2469, 2468, 2470
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2459–2460, 2468, 2471–2473
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2459–2460, 2468, 2471–2472
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2459–2460, 2462, 369, 2474, 1337, 2475, 2463, 2476–2486
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2459–2460, 2463, 2462, 369, 2474, 1337, 2475–2485, 2487
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2459, 2471–2472
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2488–2493
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2494–2496, 2488–2490, 2497–2499
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2488–2490, 2497–2499
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2459–2462, 2468, 2500
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2459–2460, 2370, 2468, 2471–2472, 2501–2502
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 369, 2463, 2503–2504
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2459, 2471–2472
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2459, 2471–2472, 2505–2506
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2459, 26, 369, 2463, 2476, 2507, 324, 43–44, 2508, 54–55, 2509–2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2459, 26, 369, 2463, 2476, 2507, 324, 43–44, 2508, 54–55, 2509–2520, 2528, 2522–2526, 2529, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2459, 26, 369, 2463, 2476, 2507, 324, 43–44, 2508, 54–55, 2509–2515, 2530–2533, 2517, 2519, 2534–2535, 2522–2524, 2536–2537, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2459, 26, 369, 2463, 2476, 2507, 324, 43–44, 2508, 54–55, 2509–2515, 2530–2533, 2517, 2519, 2534, 2538, 2522–2524, 2536–2537, 2539, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2459, 26, 2507, 324, 43–44, 246, 54–55, 2474, 1337, 2476, 2509, 2540–2541, 2512–2513, 2542–2547, 2524, 2548–2549, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2459, 26, 369, 2463, 2507, 324, 43–44, 246, 54–55, 2474, 2509, 2540–2541, 2512–2513, 2542–2546, 2521, 2550, 2524, 2548, 2551, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2459, 26, 369, 2475, 2507, 324, 43–44, 246, 54–55, 2474, 2509, 2540–2541, 2512–2513, 2542–2546, 2503, 2550, 2552, 2524, 2548, 2553, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2459, 26, 369, 2507, 324, 43–44, 246, 54–55, 2509, 2540–2541, 2512–2513, 2542–2546, 2521, 2554, 2524, 2548, 2555–2556, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2459, 26, 369, 2475, 2507, 324, 43–44, 246, 54–55, 2474, 2509, 2540–2541, 2512–2513, 2542–2543, 189, 2557–2559, 2545, 2535, 2550, 2524, 2548, 2560, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2459, 26, 369, 2475, 2507, 324, 43–44, 246, 54–55, 2474, 2509, 2540–2541, 2512–2513, 2542–2543, 189, 2557–2559, 2545, 2561, 2550, 2552, 2524, 2548, 2560, 2527
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2459, 26, 369, 2463, 2476, 2507, 324, 43–44, 2508, 54–55, 2509–2519, 2562, 2481, 2524, 2563, 2521–2523, 2564–2565, 2527
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 2121, 2124, 2122, 2125, 2566–2567, 1982–1983, 2568–2572, 2131, 2573–2576, 2128, 2010, 2577–2580, 2133–2136, 2581–2582, 2139–2141, 2583–2585, 2145–2148, 2150, 2403, 2586, 2405, 2155–2156, 2587–2592
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 866, 790–813, 815–818, 868–869, 819, 2121, 2124, 2122, 2125, 2566, 2593, 1982–1983, 2568, 2594–2596, 2570–2571, 2597, 2018, 2598, 2574–2576, 2128, 2010, 2577–2580, 2133–2136, 2599, 2582, 2139–2141, 2600, 2584, 2601, 2145–2148, 2150, 2602–2604, 2155–2156, 2587, 2605–2609
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2610, 2133–2136, 2611–2612, 2139–2141, 2613–2615, 2145–2146, 2148, 2616–2618, 2156, 2619–2622
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2122, 2125, 2623, 2133–2136, 2624–2625, 2139–2141, 2626, 2614, 2627, 2145–2146, 2148, 2616, 2628–2629, 2156, 2619, 2630–2632
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 384, 370, 867, 2083–2100, 2217–2218, 2103–2109, 2219–2220, 831, 834, 2221, 832, 2222, 835–836, 53, 837–841, 2223–2224, 845–847, 849–850, 2225–2229, 2122, 2125, 2623, 2133–2136, 2624–2625, 2139–2141, 2626, 2614, 2627, 2145–2146, 2148, 2616, 2628–2629, 2156, 2619, 2630–2632
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2633–2635, 2005, 2567, 1982–1983, 2636, 2571, 2637, 2574–2576, 2128, 2010, 2577–2580, 2133–2136, 2581, 2638, 2139–2141, 2639–2641, 2145–2146, 2148, 2150, 2642–2643, 2156, 2587, 2644–2646
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2633, 2647, 2005, 2593, 1982–1983, 2648, 2571, 2649, 2574–2576, 2128, 2010, 2577–2580, 2133–2136, 2599, 2638, 2139–2141, 2650, 2640, 2651, 2145–2146, 2148, 2150, 2652–2653, 2156, 2587, 2654–2656
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2122, 2125, 2566–2567, 1982–1983, 2568–2572, 2131, 2573–2576, 2128, 2010, 2577–2580, 2133–2136, 2581, 2638, 2139–2141, 2639–2641, 2145–2146, 2148, 2150, 2243, 2242, 2156, 2587, 2657–2658, 2645, 2659
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 384, 370, 867, 2083–2111, 831–832, 2112, 834–836, 53, 837–841, 2113–2114, 844–847, 849–852, 2115–2116, 853, 2122, 2125, 2566, 2593, 1982–1983, 2568, 2594–2596, 2570–2571, 2597, 2018, 2598, 2574–2576, 2128, 2010, 2577–2580, 2133–2136, 2599, 2638, 2139–2141, 2650, 2640, 2651, 2145–2146, 2148, 2150, 2660–2661, 2156, 2587, 2662–2663, 2655, 2664
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 101–102, 1899, 104, 1900, 49, 57, 2666, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 1883–1889, 49, 57, 2666, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 101–102, 1899, 104, 1900, 2666, 2041, 96, 72–77, 2004, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 1883–1889, 2666, 2041, 96, 72–77, 2004, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 1883–1889, 49, 57, 2666, 2674, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 101–102, 1899, 104, 1900, 49, 57, 2675, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 1883–1889, 49, 57, 2675, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 101–102, 1899, 104, 1900, 2675, 2041, 96, 72–77, 2004, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 1883–1889, 2675, 2041, 96, 72–77, 2004, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 1883–1889, 49, 57, 2675, 2674, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1883–1889, 49, 57, 2675, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2676, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2370, 2677–2680, 2372, 2681–2694
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1337, 2695–2710, 2693–2694
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 101–102, 1881, 104, 1882, 49, 57, 2038–2041, 71–77, 1991, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 101–102, 1899, 104, 1900, 49, 57, 2038–2041, 71–77, 1991, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 123, 101–102, 1898, 2038–2041, 96, 72–77, 2004, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 1883–1889, 2038–2041, 96, 72–77, 2004, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2711, 2039, 2712–2713, 1870, 74–77, 1871, 1878, 79, 2714, 81, 1994, 2715–2719, 2002, 2720, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2038–2041, 1870, 74–77, 1871, 1878, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2721–2722, 2040–2041, 1870, 74–77, 1871, 1878, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2723–2724, 2040–2041, 1870, 74–77, 1871, 1878, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2721, 2725, 2040–2041, 1870, 74–77, 1871, 1878, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2723, 2726, 2040–2041, 1870, 74–77, 1871, 1878, 79, 2042, 81, 1994, 2043–2047, 2002, 2048, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 2370, 2727, 2039, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 2373, 2692, 1870, 74–77, 1871, 1878, 79, 2728, 81, 1994, 2729–2733, 2002, 2734, 87–91, 88–90, 1873, 1863–1869, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 49, 57, 101–102, 1881, 104, 1882, 2038–2039, 6, 2040–2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668, 2735–2736, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 49, 57, 101–102, 1899, 104, 1900, 2038–2039, 6, 2040–2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668, 2735–2736, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 123, 101–102, 1898, 2038–2039, 6, 2040–2041, 96, 72–77, 2004, 79, 2667, 81, 1993–1994, 2668, 2735–2736, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 1883–1889, 2038–2039, 6, 2040–2041, 96, 72–77, 2004, 79, 2667, 81, 1993–1994, 2668, 2735–2736, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 49, 57, 1883–1889, 2038–2039, 2674, 6, 2040–2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668, 2735–2736, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 1870, 74–77, 1871, 2739, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–259, 1980, 261, 1981–1990, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 1840–1841, 1169, 45, 47, 50, 52, 61–63, 1842–1844, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 1870, 74–77, 1871, 2739, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–90, 94, 94, 1874–1875, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258, 2273–2275, 2006, 1982–1983, 2020, 1985–1987, 2276–2280, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–261, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 258–261, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 1718, 2318, 206, 258–259, 2319, 261, 2005, 1981–1983, 2128, 2008–2014, 2313, 1986, 2320, 2315–2316, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993–1995, 2740, 1997–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 384, 370, 101–102, 1881, 104, 1882, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2007–2017, 1986, 2018–2019, 49, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1849, 57, 1850–1852, 66, 64, 1853–1855, 2737–2738, 6, 71–77, 2741, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 384, 370, 1883–1889, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 819, 868–869, 822–824, 206, 2005, 208–209, 2006, 1982–1983, 2128, 2008–2014, 2021, 2016–2017, 1986, 2018–2019, 45, 47, 50, 52, 61–63, 867, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 2737–2738, 6, 96, 72–77, 2742, 79, 1992, 81, 1993, 1995, 2740, 1998–2003, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2743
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 49, 57, 101–102, 1881, 104, 1882, 2744, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 49, 57, 123, 101–102, 1898, 2744, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 49, 57, 101–102, 1899, 104, 1900, 2744, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 866, 790–802, 1975, 804, 1976–1978, 808–817, 1979, 2665, 868–869, 822–824, 6, 49, 57, 1883–1889, 2744, 2041, 71–77, 1991, 79, 2667, 81, 1993–1994, 2668–2670, 1998, 2045, 2671–2672, 2002, 2673, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 49, 57, 101–102, 1881, 104, 1882, 2744, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2676, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 49, 57, 123, 101–102, 1898, 2744, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2676, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 49, 57, 101–102, 1899, 104, 1900, 2744, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2676, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 384, 370, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 1748–1749, 404–407, 573–574, 1750–1752, 831–832, 1845, 834, 826, 46, 48, 53, 1846–1852, 66, 64, 1853–1855, 1876–1877, 6, 49, 57, 1883–1889, 2744, 2041, 71–77, 1991, 79, 2042, 81, 1994, 2043, 2676, 2045–2047, 2002, 2048, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 866, 800–802, 2745, 2370, 2746, 49, 47, 50, 52, 48, 51, 53, 826, 55, 2747–2749, 2692, 71–77, 2750, 79, 2751, 81, 1993–1994, 2752–2754, 1998, 2731, 2755–2756, 2002, 2757–2761, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2370, 2746, 49, 47, 50, 52, 48, 51, 53, 826, 55, 2747, 2762–2763, 2692, 71–77, 2750, 79, 2728, 81, 1994, 2729, 2764, 2731–2733, 2002, 2734, 2758–2761, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2370, 2746, 2765–2766, 2372, 2681–2682, 2767–2768, 2373, 2373, 2692–2694
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 2249, 778, 882–891, 6, 79, 216, 81, 224, 785
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 767, 769, 877, 144, 878, 770, 246, 232, 771, 193, 772–774, 2248, 881, 190, 263, 189, 2249, 778, 882–884, 2250–2251, 6, 79, 216, 81, 224, 785
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 767, 769, 877, 144, 878, 770, 246, 232, 771, 193, 772–774, 2248, 881, 190, 263, 189, 247–248, 778, 882–884, 2250–2251, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784–787
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 384, 370, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 767, 769, 877, 144, 878, 770, 246, 232, 771, 193, 772–774, 2248, 881, 190, 263, 189, 247–248, 778, 882–884, 2250–2251, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893, 864–865
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 384, 370, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 767, 877, 144, 878, 769–770, 246, 232, 771, 193, 772–774, 879–881, 190, 263, 189, 247–248, 778, 882–891, 251–253, 6, 79, 216, 81, 223–224, 784, 892–893, 864–865
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 384, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 239, 2281, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2284–2285, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 384, 206, 258–261, 2005, 1981–1983, 2007–2014, 2313, 1986, 2314–2316, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 384, 1718, 2318, 206, 258–259, 2319, 261, 2005, 1981–1983, 2128, 2008–2014, 2313, 1986, 2320, 2315–2316, 370, 49, 45, 47, 50, 52, 61–63, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 826, 46, 48, 53, 1846–1849, 57, 1893–1894, 66, 64, 1853, 1895–1896, 1761–1762, 6, 71–77, 1897, 79, 2023, 81, 1994, 2024, 2283, 1999, 2025–2026, 2002, 2027, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 384, 370, 973, 925, 45, 974, 47–48, 52–53, 50–51, 1141–1144, 1924–1925, 1168, 1161, 1169, 826, 1270–1271, 62–63, 2075, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 1846–1849, 1893–1894, 66, 1853, 1895, 2057, 1761–1762, 1783, 1927, 2076, 1927, 2769, 2078–2081, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058–2059, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 384, 370, 973, 925, 45, 974, 47–48, 53, 1168, 1161, 1169, 826, 1270–1271, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 1846–1849, 1893–1894, 66, 1853, 1895, 2057, 1761–1762, 1645–1647, 1160, 1657, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058–2059, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 384, 370, 973, 925, 45, 974, 47–48, 53, 1168, 1161, 1169, 826, 1270–1271, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 831, 877, 832, 1892, 834, 1846–1849, 2770, 1851, 1894, 66, 1853, 1895, 2057, 2771–2772, 887–890, 2773, 1645–1647, 1160, 1657, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058, 2774, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 384, 370, 925, 47–48, 53, 826, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 1846–1849, 1893–1894, 66, 1163, 1853, 1895, 2057, 1761–1762, 2067–2071, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811, 2072, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1835, 2073, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 2074, 1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 2074, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 384, 370, 973, 925, 45, 974, 47–48, 53, 1168, 1161, 1169, 826, 1270–1271, 55, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 573–574, 1750, 876, 1759, 831, 834, 877, 832, 1892, 1846–1849, 1893–1894, 66, 1853, 1895, 2057, 1761–1762, 1798, 1802, 2060, 1057, 2061–2063, 1645–1646, 1160, 2064, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058–2059, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 2065–2066
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 384, 370, 973, 925, 45, 974, 47–48, 53, 1168, 1161, 1169, 826, 1270–1271, 385–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 831, 877, 832, 1892, 834, 1846–1849, 2770, 1851, 1894, 66, 1853, 1895, 2057, 2771–2772, 887–890, 2773, 1798, 1802, 2060, 1057, 2061–2063, 1645–1646, 1160, 2064, 1649, 1658, 1176, 1659–1660, 1090, 1661, 1653, 1662, 1655–1656, 1663–1664, 1659–1660, 2058, 2774, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1811–1812, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1813–1818, 1814, 1819, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1825, 329, 343, 1821–1822, 1826, 1816–1818, 1814, 1819, 1827, 465–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 471, 1820–1822, 1828–1829, 1823–1825, 329, 343, 1821–1822, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1830, 464, 471–474, 299, 475–476, 329, 477–483, 481–482, 484, 329, 343, 485, 1831–1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838–1839, 1837, 489–491, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1837, 489–491, 1831–1835, 1838, 1773–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778, 1839, 1837, 489–491, 2065–2066
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 384–388, 327, 389–393, 363, 394–395, 872, 396, 873, 397–398, 874–875, 404–407, 876, 832, 1760, 2771–2772, 887–890, 2773, 1763–1767, 2775–2776, 1770–1774, 1773, 1775, 1773, 1776, 1773, 1777, 1773, 1778
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 207, 2777–2779
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2780, 2777
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2781–2782, 232–233, 2783–2797, 1809
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2798–2801, 232, 2802, 262, 2803–2804, 2789, 2805–2814, 1809
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2815–2817, 2261–2262, 2818–2822, 1809
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2798–2799, 2823–2825, 2261–2262, 2818–2820, 2826–2827, 1809
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2798–2799, 2823–2825, 2261–2262, 2818–2820, 2826–2832
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2833–2835, 2811–2812, 2818–2820, 2836, 2822, 2797, 1809
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2833–2835, 2811–2812, 2818–2820, 2836, 2822, 2828, 2837–2838, 2829–2830, 2839, 2797, 2840, 2832
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2798–2799, 2823–2824, 2841, 2811–2812, 2818–2820, 2842, 2827, 1809
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2798–2799, 2823–2824, 2841, 2811–2812, 2818–2820, 2842, 2827–2830, 2843, 2832, 2844–2846
* `Refine.StarkVerifier.FixedSource.count` — 973, 926–927, 1038, 982, 2847–2850
* `Refine.StarkVerifier.FixedSource.pairs` — 973, 926–927, 1038, 982, 2851, 1129, 2848, 2852–2853
* `Refine.StarkVerifier.FixedSource.rows` — 973, 926–927, 1038, 982, 925, 974, 1183, 2854, 1470, 2855, 1116, 2789, 2848, 2856–2861
* `Refine.StarkVerifier.FixedSource.transfer` — 973, 926–927, 1038, 982, 2862–2863, 2848, 2864–2865
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 925, 1057, 1062, 1058, 2082
* `WireBridge.FixedChild.pinned_of_domain` — 925, 1057, 1062, 1183, 1058, 2082, 2866–2867
* `WireBridge.FixedChild.pinned_of_log23` — 925, 1057, 1062, 1058, 2082, 2868
* `WireBridge.FixedChild.reject_claim_change` — 974, 925, 1057, 1062, 2869–2873
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2874–2889, 925, 1057, 1062, 1183, 2890–2892, 2866, 2893–2898
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2899–2900, 925, 1057, 1062, 1183, 2901–2910, 2866, 2893, 2911–2912, 2894, 2913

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
[414] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2391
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
[427] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 36791858088640512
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
[734] open  V₀ : Type w
[735] open  [inst] : Ix.Kernel.SetTheory V₀
[736] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[737] open  {exe} : ByteArray
[738] open  {bin} : ByteArray
[739] open  {thm} : ByteArray
[740] open  {eqs} : Option ByteArray
[741] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[742] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[743] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[744] open (local)  args : List (List ℕ)
[745] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[746] open (local)  s₀ : IxCC.X86.ByteEval.State
[747] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[748] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[749] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[750] open (local)  e : IxCC.X86.Exe.Process.Sys
[751] open (local)  a : e ∈ σ
[752] open (local)  s : IxCC.X86.ByteEval.State
[753] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[754] open (local)  a : IxCC.X86.Word
[755] open (local)  a : ¬IxCC.Correct.Writable exe a
[756] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[757] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[758] open (local)  fd : IxCC.X86.Word
[759] open (local)  b : List UInt8
[760] open (local)  r : IxCC.X86.Word
[761] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[762] open (local)  a : fd = 0
[763] open (local)  N : Ix.Kernel.Model V out.t.kenv
[764] open  {front} : IxCC.AiurBackend.Driver.Front
[765] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[766] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[767] open  {groups} : List (String × List String)
[768] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[769] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[770] open  {entryIdx} : ℕ
[771] open  {packageBytes} : ByteArray
[772] open  {sourceBytes} : ByteArray
[773] open  {pinnedPkgDigest} : ByteArray
[774] open  {pinnedVkDigest} : ByteArray
[775] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[776] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[777] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[778] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[779] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[780] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[781] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[782] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[783] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[784] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[785] open (local)  out : A → ByteArray × ByteArray × ByteArray
[786] open (local)  a : work ≤ 2 ^ 60
[787] open (local)  a : work ≤ 2 ^ 80
[788] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[789] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[790] open  {frontF} : IxCC.AiurBackend.Driver.Front
[791] open  {idxF} : ℕ
[792] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[793] open  {ptrSlopeF} : ℕ
[794] open  {ptrSlackF} : ℕ
[795] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[796] open  {groupsF} : List (String × List String)
[797] open  {idF} : String → Except String ℕ
[798] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[799] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[800] open  {entryIdxF} : ℕ
[801] open  {keyF} : CertiFri.P3.Wire.Key
[802] open  {sysF} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[803] open  {packageBytesF} : ByteArray
[804] open  {vkBytesF} : ByteArray
[805] open  {sourceBytesF} : ByteArray
[806] open  {pinnedPkgDigestF} : ByteArray
[807] open  {pinnedVkDigestF} : ByteArray
[808] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[809] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[810] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[811] open  hsysF : keyF.toPinnedSystem = some sysF
[812] open  hdecF : CertiFri.P3.Wire.decodeKey vkBytesF = some keyF
[813] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[814] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[815] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[816] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[817] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[818] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[819] open  hTF : CertiFri.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[820] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[821] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[822] open  hblF : keyF.params.logBlowup = 2
[823] open  hqnF : 128 ≤ keyF.params.numQueries
[824] open  hqpowF : keyF.params.queryPowBits = 20
[825] open  {frontV} : IxCC.AiurBackend.Driver.Front
[826] open  {idxV} : ℕ
[827] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[828] open  {ptrSlopeV} : ℕ
[829] open  {ptrSlackV} : ℕ
[830] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[831] open  {groupsV} : List (String × List String)
[832] open  {idV} : String → Except String ℕ
[833] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[834] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[835] open  {entryIdxV} : ℕ
[836] open  {keyV} : CertiFri.P3.Wire.Key
[837] open  {packageBytesV} : ByteArray
[838] open  {vkBytesV} : ByteArray
[839] open  {sourceBytesV} : ByteArray
[840] open  {pinnedPkgDigestV} : ByteArray
[841] open  {pinnedVkDigestV} : ByteArray
[842] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[843] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[844] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[845] open  hsysV : keyV.toPinnedSystem = some sysV
[846] open  hdecV : CertiFri.P3.Wire.decodeKey vkBytesV = some keyV
[847] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[848] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[849] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[850] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[851] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[852] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[853] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[854] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[855] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[856] open  hblV : keyV.params.logBlowup = 2
[857] open  hqnV : 128 ≤ keyV.params.numQueries
[858] open  hqpowV : keyV.params.queryPowBits = 20
[859] open (local)  adv : ByteArray × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[860] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[861] open (local)  a : ∀ (vks : ByteArray × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[862] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[863] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[864] open (local)  a : work2 ≤ 2 ^ 60
[865] open (local)  a : work2 ≤ 2 ^ 80
[866] open  {rowCapF} : ℕ
[867] open  {rowCapV} : ℕ
[868] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[869] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[870] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[871] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[872] open  {fuelEraseMin} : ℕ
[873] open  {constFold} : Bool
[874] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[875] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[876] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[877] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[878] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[879] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[880] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[881] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[882] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[883] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[884] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[885] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2391
[886] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[887] open  hFuel : fuelEraseMin = 4611686018427387903
[888] open  hFold : constFold = true
[889] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[890] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[891] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 36791858088640512
[892] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[893] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[894] open  {u32D} : ℕ
[895] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[896] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[897] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[898] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[899] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[900] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[901] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[902] open  compiled : Aiur.Optimized.GenericArtifact specialized
[903] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[904] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[905] open  a : cfg.bits ≤ 24
[906] open  a : plan.WellFormedActivation
[907] open  {rom} : Aiur.WidthROM IxVM_A.F
[908] open  a : rom.Valid
[909] open  a : rom.entries.length ≤ 2 ^ 39
[910] open  d : IxVM.Refinement.Digest
[911] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[912] open  {output} : Aiur.WireValue IxVM_A.F
[913] open  {result} : Aiur.Value IxVM_A.F
[914] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[915] open  {root} : Aiur.Circuit.Message IxVM_A.F
[916] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[917] open  a : root.channel ∉ cfg.names
[918] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[919] open  a : rows.length ≤ 2 ^ 39
[920] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[921] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[922] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[923] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[924] open (local)  v : Aiur.SourceValue IxVM_A.F
[925] open  {kb} : ByteArray
[926] open  {r} : Aiur.SourceValue MultiStark.F
[927] open  {h} : Aiur.Heap MultiStark.F
[928] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[929] open (local)  c : StarkWire.U64List
[930] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[931] open (local)  a : StarkWire.u64ListLen c ≤ 18
[932] open (local)  hd : StarkWire.ShardHeader
[933] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[934] open (local)  b : ℕ
[935] open (local)  a : b ∈ hd.active.toL
[936] open (local)  a : b ∈ hd.logDegrees.toL
[937] open (local)  xs : StarkWire.U64List
[938] open (local)  a : xs ∈ hd.claims.toL
[939] open (local)  x : StarkWire.U64Bytes
[940] open (local)  a : x ∈ xs.toL
[941] open (local)  m : StarkWire.BatchMessage
[942] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[943] open (local)  a : x ∈ m.args.toL
[944] open (local)  p : StarkWire.ShardProof
[945] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[946] open (local)  a : b ∈ p.active.toL
[947] open (local)  e : StarkWire.ExtGl
[948] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[949] open (local)  a : b ∈ p.logDegrees.toL
[950] open (local)  c : StarkWire.DigestBytesList
[951] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[952] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[953] open (local)  bo : StarkWire.BatchMultiOpening
[954] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[955] open (local)  xss : StarkWire.U64ListList
[956] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[957] open (local)  a : xs ∈ xss.toL
[958] open (local)  d : StarkWire.DigestBytes
[959] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[960] open (local)  st : StarkWire.CommitPhaseMultiStep
[961] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[962] open (local)  es : StarkWire.ExtGlList
[963] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[964] open (local)  a : e ∈ Refine.ProofDes.extsL es
[965] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[966] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[967] open (local)  ess : StarkWire.ExtGlListList
[968] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[969] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[970] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[971] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[972] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[973] open  {s} : Aiur.Generic.Source MultiStark.F
[974] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[975] open  {C} : StarkWire.SysCircuitList
[976] open  {I} : StarkWire.OptIdxList
[977] open  {A} : StarkWire.NatList
[978] open  {av} : Aiur.SourceValue MultiStark.F
[979] open  {idv} : Aiur.SourceValue MultiStark.F
[980] open  {prv} : Aiur.SourceValue MultiStark.F
[981] open  {t} : Aiur.Heap MultiStark.F
[982] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[983] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[984] open  ha : Refine.RepNatList h A av
[985] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[986] open  {vi} : Aiur.SourceValue MultiStark.F
[987] open  {ai} : Aiur.SourceValue MultiStark.F
[988] open  {aidx} : Aiur.SourceValue MultiStark.F
[989] open  {vb} : Aiur.SourceValue MultiStark.F
[990] open  {dh} : Aiur.SourceValue MultiStark.F
[991] open  {vpd} : Aiur.SourceValue MultiStark.F
[992] open  {addr1} : Aiur.SourceValue MultiStark.F
[993] open  {as1} : Aiur.SourceValue MultiStark.F
[994] open  {w1} : Aiur.SourceValue MultiStark.F
[995] open  {as2} : Aiur.SourceValue MultiStark.F
[996] open  {addr2} : Aiur.SourceValue MultiStark.F
[997] open  {as3} : Aiur.SourceValue MultiStark.F
[998] open  {w2} : Aiur.SourceValue MultiStark.F
[999] open  {astop} : Aiur.SourceValue MultiStark.F
[1000] open  {vP} : Aiur.SourceValue MultiStark.F
[1001] open  {sP} : Aiur.SourceValue MultiStark.F
[1002] open  {mV} : Aiur.Heap MultiStark.F
[1003] open  {mA} : Aiur.Heap MultiStark.F
[1004] open  {m1} : Aiur.Heap MultiStark.F
[1005] open  {mh} : Aiur.Heap MultiStark.F
[1006] open  {mpd} : Aiur.Heap MultiStark.F
[1007] open  {m2} : Aiur.Heap MultiStark.F
[1008] open  {m3} : Aiur.Heap MultiStark.F
[1009] open  {m4} : Aiur.Heap MultiStark.F
[1010] open  {m5} : Aiur.Heap MultiStark.F
[1011] open  {mP} : Aiur.Heap MultiStark.F
[1012] open  {mS} : Aiur.Heap MultiStark.F
[1013] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1014] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1015] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1016] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1017] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1018] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1019] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1020] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1021] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1022] open  {cP} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1023] open  {cS} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1024] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 80] h vb m1 cs1
[1025] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [vb] m1 dh mh csh
[1026] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh] mh vpd mpd cspd
[1027] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1028] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1029] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1030] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1031] open  epa1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP
[1032] open  epa2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS
[1033] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] mS vi mV cV
[1034] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1035] open  {B} : StarkWire.BatchProof
[1036] open  {bv} : Aiur.SourceValue MultiStark.F
[1037] open  {found} : Aiur.SourceValue MultiStark.F
[1038] open  {h'} : Aiur.Heap MultiStark.F
[1039] open  checked : Refine.Aggr.FixedBatch.check s = true
[1040] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1041] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1042] open  rep : Refine.RepBatch h B bv
[1043] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1044] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1045] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1046] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1047] open (local)  a : a ∈ bounds
[1048] open (local)  a : a ∈ budget
[1049] open (local)  a : a ∈ widths
[1050] open (local)  a : a ∈ unseg
[1051] open (local)  a : a ∈ challenges
[1052] open (local)  a : a ∈ messages
[1053] open (local)  a : a ∈ shards
[1054] open (local)  a : a ∈ zero
[1055] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1056] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1057] open  {cb} : ByteArray
[1058] open  key : WireBridge.FixedChild.checkKey kb = true
[1059] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1060] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1061] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1062] open  {pb} : ByteArray
[1063] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1064] open  {dv} : Aiur.SourceValue MultiStark.F
[1065] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1066] open (local)  name : String
[1067] open (local)  a : name ∈ Refine.retainedNames
[1068] open (local)  j : ℕ
[1069] open (local)  a : a ∈ vc
[1070] open (local)  X : StarkWire.U64ListList
[1071] open (local)  a : Refine.RepU64ListList t X found
[1072] open (local)  a : a ∈ bs
[1073] open  {d} : StarkWire.Digest32Words
[1074] open  {key} : Aiur.SourceValue MultiStark.F
[1075] open  {da} : Aiur.SourceValue MultiStark.F
[1076] open  {ad} : Aiur.SourceValue MultiStark.F
[1077] open  {out} : Aiur.SourceValue MultiStark.F
[1078] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.keyDigest kb.data.toList) = true
[1079] open  canon : Refine.Aggr.WordsCanon d
[1080] open  index : Refine.Canon idx
[1081] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, Refine.Aggr.wordsV d, da, Refine.natV idx, ai, ad] h out h' cs
[1082] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1083] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1084] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1085] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1086] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1087] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1088] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1089] open (local)  a : kb.size < 2 ^ 40
[1090] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1091] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1092] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1093] open  klen : kb.size < 2 ^ 40
[1094] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1095] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1096] open  bound : kb.size < 2 ^ 64
[1097] open  {spec} : Aiur.SourceValue MultiStark.F
[1098] open  {binding} : Aiur.SourceValue MultiStark.F
[1099] open  {cert} : Aiur.SourceValue MultiStark.F
[1100] open  ok : Refine.Aggr.FixedBinding.check s = true
[1101] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1102] open (local)  a : a ∈ calls
[1103] open  {od} : Aiur.SourceValue MultiStark.F
[1104] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1105] open (local)  a : a ∈ cl
[1106] open (local)  a : a ∈ cr
[1107] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1108] open  {kind} : Aiur.SourceValue MultiStark.F
[1109] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1110] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1111] open (local)  a : a ∈ external
[1112] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1113] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1114] open  valid : WireBridge.FixedChild.checkKey kb = true
[1115] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1116] open  {hv} : Aiur.SourceValue MultiStark.F
[1117] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1118] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1119] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1120] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1121] open  hh : Refine.RepShardHeaderList h B.headers hv
[1122] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1123] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1124] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1125] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1126] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1127] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1128] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1129] open  {mv} : Aiur.SourceValue MultiStark.F
[1130] open  {nv} : Aiur.SourceValue MultiStark.F
[1131] open  {z} : Aiur.SourceValue MultiStark.F
[1132] open  {l} : Aiur.SourceValue MultiStark.F
[1133] open  {f} : Aiur.SourceValue MultiStark.F
[1134] open  {input} : Aiur.SourceValue MultiStark.F
[1135] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1136] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1137] open  sample : Refine.Lenient.SampleBound 64 calls
[1138] open  hm : Refine.RepBatchMessageList h B.messages mv
[1139] open  hn : Refine.RepOpenedRound h B.pinned nv
[1140] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1141] open  {NA} : ℕ
[1142] open  {NV} : ℕ
[1143] open  {vA} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1144] open  {vV} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1145] open  {hvA} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1146] open  {hvV} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1147] open  {d₀} : CertiFri.P3.Digest
[1148] open  {dA} : CertiFri.P3.Digest
[1149] open  {l} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1150] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1151] open  hrA : kA.preprocessedCommit = some #[d₀]
[1152] open  hwA : kA.wireOk = true
[1153] open  hckA : (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1154] open  hkey : node.1 = vkA
[1155] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1156] open  hroot : ∀ (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest), (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → CertiFri.Merkle.root (CertiFri.P3.ByteOracle.baseHasherOf CertiFri.P3.DomainSep.v6Batch G) (CertiFri.Exec.Stark.fixedMatsF CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1157] open  hne : dA ≠ d₀
[1158] open  {ap} : AggregatePure.AllowedParams
[1159] open  {ad} : StarkWire.Digest32Words
[1160] open  {od} : StarkWire.Digest32Words
[1161] open  {rootV} : CertiFri.P3.Digest
[1162] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1163] open  hdecV : CertiFri.P3.Wire.decodeKey kb = some kV
[1164] open  hrV : kV.preprocessedCommit = some #[rootV]
[1165] open  hidxV : ap.verifyIdx = idxV
[1166] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1167] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1168] open  {rootA} : CertiFri.P3.Digest
[1169] open  {idxA} : ℕ
[1170] open  hrA : kA.preprocessedCommit = some #[rootA]
[1171] open  hpinA : ap.selfVkDigest = Refine.Aggr.keyDigest vkA.data.toList
[1172] open  hidxA : ap.aggrIdx = idxA
[1173] open  hkSize : vkA.size < 2 ^ 40
[1174] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1175] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1176] open (local)  a : a = b
[1177] open (local)  a : node.2.2.size < 2 ^ 40
[1178] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1179] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1180] open  hsize : node.2.2.size < 2 ^ 40
[1181] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1182] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1183] open  {k} : CertiFri.P3.Wire.Key
[1184] open  hd : CertiFri.P3.Wire.decodeKey vk = some k
[1185] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1186] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1187] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1188] open  {m} : Aiur.Heap MultiStark.F
[1189] open  {n} : Aiur.Heap MultiStark.F
[1190] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1191] open  {v} : Aiur.SourceValue MultiStark.F
[1192] open  {a} : Aiur.Heap MultiStark.F
[1193] open  {b} : Aiur.Heap MultiStark.F
[1194] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1195] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1196] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1197] open  claims : Refine.Aggr.FixedClaims.check s = true
[1198] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1199] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1200] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1201] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1202] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1203] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1204] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1205] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1206] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1207] open  {sys} : Aiur.SourceValue MultiStark.F
[1208] open  {allowed} : Aiur.SourceValue MultiStark.F
[1209] open  {unit} : Aiur.SourceValue MultiStark.F
[1210] open  {mid} : Aiur.Heap MultiStark.F
[1211] open  {child} : Aiur.Heap MultiStark.F
[1212] open  {d} : Aiur.Heap MultiStark.F
[1213] open  {e} : Aiur.Heap MultiStark.F
[1214] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1215] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1216] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1217] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1218] open  canon : Refine.Aggr.WordsCanon ap.selfVkDigest
[1219] open  idx : Refine.Canon ap.aggrIdx
[1220] open  adOk : Refine.Aggr.WordsCanon ad
[1221] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest] h sys mid loadCalls
[1222] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1223] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1224] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1225] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1226] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1227] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1228] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1229] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1230] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1231] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1232] open (local)  a : pb.size < 2 ^ 40
[1233] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey (kb, cb, pb).1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1234] open  ok : Refine.Aggr.FixedComp.check s = true
[1235] open  steps : Refine.Aggr.FixedComp.Steps s
[1236] open  {c} : StarkWire.SysCircuit
[1237] open  {row} : Array ℕ
[1238] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1239] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1240] open  hw : Refine.StarkVerifier.CircuitWf c
[1241] open  {ctx} : CompressWrapPure.EvalCtx
[1242] open  {lch} : StarkWire.ExtGl
[1243] open  {fch} : StarkWire.ExtGl
[1244] open  {accp} : StarkWire.ExtGl
[1245] open  {naccp} : StarkWire.ExtGl
[1246] open  {alpha} : StarkWire.ExtGl
[1247] open  {inorm} : ℕ
[1248] open  {vm} : Aiur.SourceValue MultiStark.F
[1249] open  {vmn} : Aiur.SourceValue MultiStark.F
[1250] open  {vp} : Aiur.SourceValue MultiStark.F
[1251] open  {vpn} : Aiur.SourceValue MultiStark.F
[1252] open  {vs2} : Aiur.SourceValue MultiStark.F
[1253] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1254] open  {vpub} : Aiur.SourceValue MultiStark.F
[1255] open  {vf} : Aiur.SourceValue MultiStark.F
[1256] open  {vl} : Aiur.SourceValue MultiStark.F
[1257] open  {vt} : Aiur.SourceValue MultiStark.F
[1258] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1259] open  hfch : Refine.ExtOk fch
[1260] open  halpha : Refine.ExtOk alpha
[1261] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1262] open  code : Refine.Aggr.FixedDispatch.check s = true
[1263] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1264] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1265] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1266] open (local)  a : a ∈ child
[1267] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1268] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1269] open  sample : Refine.Lenient.SampleBound 64 cs
[1270] open  {blob} : List UInt8
[1271] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1272] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od cs 17
[1273] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1274] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1275] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1276] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1277] open  hfalse : ¬ExtStmt od
[1278] open (local)  kind : Bool
[1279] open (local)  d : StarkWire.Digest32Words
[1280] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1281] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1282] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1283] open  {shape} : ℕ
[1284] open  hlo : 2 ≤ shape
[1285] open  hhi : shape ≤ 9
[1286] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od shape
[1287] open  ok : Refine.Aggr.FixedEntry.check s = true
[1288] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1289] open  {base} : ℕ
[1290] open  {ns} : StarkWire.SysNodeList
[1291] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1292] open  ok : Refine.Aggr.FixedEval.check s = true
[1293] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1294] open  i : ℕ
[1295] open  {f} : ℕ
[1296] open  hi : i < StarkWire.sysNodeListLen ns
[1297] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1298] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1299] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1300] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1301] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1302] open  samples : Refine.Lenient.SampleBound 64 cs
[1303] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1304] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1305] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1306] open  {start} : ℕ
[1307] open  {args} : StarkWire.NatList
[1308] open  {gv} : CompressWrapPure.ExtTriple
[1309] open  {vg0} : Aiur.SourceValue MultiStark.F
[1310] open  {vg1} : Aiur.SourceValue MultiStark.F
[1311] open  {vg2} : Aiur.SourceValue MultiStark.F
[1312] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1313] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1314] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1315] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1316] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1317] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1318] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1319] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1320] open  {i} : ℕ
[1321] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1322] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1323] open  hb : base < 2 ^ 32
[1324] open  hi : Refine.Canon i
[1325] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1326] open  {expected} : StarkWire.Digest32Words
[1327] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1328] open  hd : Refine.Aggr.WordsCanon d
[1329] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [Refine.Aggr.wordsV d] h r h' calls
[1330] open  {tl} : StarkWire.U64List
[1331] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1332] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1333] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1334] open (local)  i : ℕ
[1335] open (local)  a : i < 8
[1336] open  {lcount} : ℕ
[1337] open  {k} : ℕ
[1338] open  {inj} : CompressWrapPure.ExtTriple
[1339] open  {bv} : CompressWrapPure.ExtTriple
[1340] open  ok : Refine.Aggr.FixedLogup.check s = true
[1341] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1342] open  hlc : lcount < 2 ^ 16
[1343] open  hk1 : 1 ≤ k
[1344] open  hk : k ≤ 8
[1345] open  hgv : Refine.StarkVerifier.TripOk gv
[1346] open  lks : StarkWire.SysLookupList
[1347] open  {acc} : StarkWire.ExtGl
[1348] open  {j} : ℕ
[1349] open  {g} : ℕ
[1350] open  {rem} : ℕ
[1351] open  {p0} : StarkWire.ExtGl
[1352] open  {p1} : StarkWire.ExtGl
[1353] open  {p2} : StarkWire.ExtGl
[1354] open  {r0} : StarkWire.ExtGl
[1355] open  {r1} : StarkWire.ExtGl
[1356] open  {r2} : StarkWire.ExtGl
[1357] open  hacc : Refine.ExtOk acc
[1358] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1359] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1360] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1361] open  hg : g ≤ j
[1362] open  hr1 : 1 ≤ rem
[1363] open  hrk : rem ≤ k
[1364] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1365] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1366] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1367] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1368] open  hi : i < tbl.circuits.size
[1369] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1370] open  {base} : Aiur.SourceValue MultiStark.F
[1371] open  {zeros} : Aiur.SourceValue MultiStark.F
[1372] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1373] open  {md} : Aiur.SourceValue MultiStark.F
[1374] open  {lookup} : Aiur.SourceValue MultiStark.F
[1375] open  {nlk} : Aiur.SourceValue MultiStark.F
[1376] open  {k} : Aiur.SourceValue MultiStark.F
[1377] open  {mw} : Aiur.SourceValue MultiStark.F
[1378] open  {pw} : Aiur.SourceValue MultiStark.F
[1379] open  {ph} : Aiur.SourceValue MultiStark.F
[1380] open  {s2w} : Aiur.SourceValue MultiStark.F
[1381] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1382] open  atCircuit : C.toL[i]? = some c
[1383] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1384] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1385] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1386] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1387] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1388] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1389] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1390] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1391] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1392] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1393] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1394] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1395] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1396] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1397] open  a : i < StarkWire.sysNodeListLen ns
[1398] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1399] open  {S} : StarkWire.SysKey
[1400] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1401] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1402] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1403] open  {ids} : StarkWire.NatList
[1404] open  {circs} : StarkWire.SysCircuitList
[1405] open  {pis} : StarkWire.OptIdxList
[1406] open  {lds} : StarkWire.NatList
[1407] open  {accs} : StarkWire.ExtGlList
[1408] open  {s1} : StarkWire.OpenedRound
[1409] open  {s2} : StarkWire.OpenedRound
[1410] open  {q} : StarkWire.OpenedRound
[1411] open  {po} : StarkWire.PreprocessedOpt
[1412] open  {zeta} : StarkWire.ExtGl
[1413] open  {vc} : Aiur.SourceValue MultiStark.F
[1414] open  {va} : Aiur.SourceValue MultiStark.F
[1415] open  {v1} : Aiur.SourceValue MultiStark.F
[1416] open  {v2} : Aiur.SourceValue MultiStark.F
[1417] open  {vpo} : Aiur.SourceValue MultiStark.F
[1418] open  {vq} : Aiur.SourceValue MultiStark.F
[1419] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1420] open  {vlch} : Aiur.SourceValue MultiStark.F
[1421] open  {vfch} : Aiur.SourceValue MultiStark.F
[1422] open  {valpha} : Aiur.SourceValue MultiStark.F
[1423] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1424] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1425] open  _hc : Refine.RepNatList h ids vc
[1426] open  _hp : Refine.RepOptIdxList h pis vp
[1427] open  _hl : Refine.RepNatList h lds vl
[1428] open  _ha : Refine.RepExtList h accs va
[1429] open  _h1 : Refine.RepOpenedRound h s1 v1
[1430] open  _h2 : Refine.RepOpenedRound h s2 v2
[1431] open  _hpo : Refine.RepPrepOpt h po vpo
[1432] open  _hq : Refine.RepOpenedRound h q vq
[1433] open  _haccp : Refine.RepExt h accp vaccp
[1434] open  _hlch : Refine.RepExt h lch vlch
[1435] open  _hfch : Refine.RepExt h fch vfch
[1436] open  _halpha : Refine.RepExt h alpha valpha
[1437] open  _hzeta : Refine.RepExt h zeta vzeta
[1438] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1439] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1440] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1441] open  {lk} : Aiur.SourceValue MultiStark.F
[1442] open  {rk} : Aiur.SourceValue MultiStark.F
[1443] open  ok : Refine.Aggr.FixedPair.check s = true
[1444] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1445] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1446] open  {out} : StarkWire.Digest32Words
[1447] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1448] open (local)  a : child = Refine.Aggr.wordsV d
[1449] open (local)  a : Refine.Aggr.WordsCanon d
[1450] open (local)  a : Refine.Aggr.WordsCanon out
[1451] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1452] open  dv : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1453] open  da : Refine.Aggr.WordsCanon ap.selfVkDigest
[1454] open  vi : Refine.Canon ap.verifyIdx
[1455] open  ai : Refine.Canon ap.aggrIdx
[1456] open  auth : Refine.Aggr.WordsCanon ad
[1457] open  recursive : Bool
[1458] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1459] open  {c} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns α
[1460] open  hc : c.QueryBound Q
[1461] open  code : Refine.Aggr.FixedParent.check s = true
[1462] open  output : Refine.Aggr.WordsCanon od
[1463] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1464] open (local)  a : shape < 10
[1465] open (local)  a : 10 ≤ shape
[1466] open (local)  a : shape ≤ 12
[1467] open (local)  a : 13 ≤ shape
[1468] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1469] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1470] open  {H} : StarkWire.ShardHeaderList
[1471] open  {P} : StarkWire.OpenedRound
[1472] open  {pv} : Aiur.SourceValue MultiStark.F
[1473] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1474] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1475] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1476] open  hP : Refine.StarkVerifier.RepRound h P pv
[1477] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1478] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1479] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1480] open  {pins} : StarkWire.ExtGlListList
[1481] open  a : Refine.RepNatList h A av
[1482] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1483] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1484] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1485] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1486] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1487] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1488] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1489] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1490] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1491] open  {c} : StarkWire.DigestBytesList
[1492] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1493] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1494] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1495] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1496] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1497] open (local)  a : a ∈ lc
[1498] open (local)  a : a ∈ rc
[1499] open  {vk} : StarkWire.Digest32Words
[1500] open  {selfVk} : StarkWire.Digest32Words
[1501] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1502] open  canon : Refine.Aggr.WordsCanon vk
[1503] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [Refine.Aggr.wordsV vk, Refine.Aggr.wordsV selfVk, od] h r t cs
[1504] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1505] open  vk : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1506] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1507] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1508] open  {out} : StarkWire.ByteList
[1509] open  {pb} : StarkWire.ByteList
[1510] open  {pre} : Refine.Range.Preamble
[1511] open  {c} : Aiur.Heap MultiStark.F
[1512] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1513] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1514] open  stmt : (AggregatePure.aggrParseRange out).ok = 1
[1515] open  addr : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1516] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1517] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1518] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1519] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1520] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1521] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (AggregatePure.aggrParseRange out).lo) (Refine.u64V (AggregatePure.aggrParseRange out).hi) (Refine.extV (AggregatePure.aggrParseRange out).residual) hv pv z l f input c t
[1522] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1523] open (local)  a : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) ≤ 65536
[1524] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1525] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1526] open (local)  a : k.size < 2 ^ 40
[1527] open (local)  a : p.size < 2 ^ 40
[1528] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1529] open (local)  {l} : StarkWire.ByteList
[1530] open (local)  {r} : StarkWire.ByteList
[1531] open (local)  {ls} : List StarkWire.ByteList
[1532] open (local)  {rs} : List StarkWire.ByteList
[1533] open (local)  a : Refine.Range.stmtDigest j.leftBytes = Refine.Range.stmtDigest l
[1534] open (local)  a : Refine.Range.stmtDigest j.rightBytes = Refine.Range.stmtDigest r
[1535] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1536] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1537] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1538] open  {bytes} : List StarkWire.ByteList
[1539] open  {xs} : List StarkWire.ByteList
[1540] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1541] open  nc : ¬Refine.Range.Collision xs
[1542] open  sub : bytes ⊆ xs
[1543] open (local)  {pb} : StarkWire.ByteList
[1544] open (local)  {pre} : Refine.Range.Preamble
[1545] open (local)  a : pb ∈ xs
[1546] open (local)  a : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1547] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1548] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1549] open (local)  {out} : StarkWire.ByteList
[1550] open (local)  {bytes} : List StarkWire.ByteList
[1551] open (local)  a : Refine.Range.stmtDigest bs = Refine.Range.stmtDigest out
[1552] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1553] open  {da} : StarkWire.Digest32Words
[1554] open  {c} : StarkWire.U64List
[1555] open  canon : Refine.Aggr.WordsCanon da
[1556] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, Refine.Aggr.wordsV da] h sys mid loadCalls
[1557] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1558] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1559] open  width : StarkWire.u64ListLen c = 18
[1560] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1561] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1562] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1563] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1564] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1565] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1566] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1567] open  baseOk : base < 2 ^ 32
[1568] open  canon : Refine.Canon i
[1569] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1570] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1571] open  hit : tbl.circuits[i]? = some row
[1572] open  {zs} : StarkWire.NatList
[1573] open  ok : Refine.Aggr.FixedRoots.check s = true
[1574] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1575] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1576] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1577] open  hacc : Refine.RepExt h acc va
[1578] open  halpha : Refine.RepExt h alpha valpha
[1579] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1580] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1581] open  {st} : CompressWrapPure.ChallengerState
[1582] open  {ip} : Aiur.SourceValue MultiStark.F
[1583] open  {op} : Aiur.SourceValue MultiStark.F
[1584] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1585] open  a : ∀ c ∈ cs', c ∈ cs
[1586] open  a : Refine.Transcript.ChRep h st ip op
[1587] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1588] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1589] open (local)  a : j < k
[1590] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1591] open (local)  a : j ≤ k
[1592] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1593] open  {hd} : StarkWire.ShardHeader
[1594] open  {shard} : ℕ
[1595] open  {q} : StarkWire.ShardProof
[1596] open  {inp} : StarkWire.ByteList
[1597] open  {z0} : StarkWire.ExtGl
[1598] open  {qv} : Aiur.SourceValue MultiStark.F
[1599] open  {iv} : Aiur.SourceValue MultiStark.F
[1600] open  {lv} : Aiur.SourceValue MultiStark.F
[1601] open  {fv} : Aiur.SourceValue MultiStark.F
[1602] open  {zv} : Aiur.SourceValue MultiStark.F
[1603] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1604] open  ood : Refine.Aggr.FixedShard.Ood s S
[1605] open  hSok : Refine.StarkVerifier.SysOk S
[1606] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1607] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1608] open  hHd : Refine.RepShardHeader h hd hv
[1609] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1610] open  hShard : shard < 2 ^ 32
[1611] open  hQ : Refine.RepProof h q qv
[1612] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1613] open  hInp : Refine.RepBytes h inp iv
[1614] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1615] open  hLch : Refine.RepExt h lch lv
[1616] open  hFch : Refine.RepExt h fch fv
[1617] open  hZ0 : Refine.RepExt h z0 zv
[1618] open  hPins : Refine.RepExtListList h pins nv
[1619] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1620] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1621] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1622] open  hb : Refine.StarkVerifier.Bounded cs
[1623] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1624] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1625] open  {acc} : Aiur.SourceValue MultiStark.F
[1626] open  a : calls ⊆ cs
[1627] open  a : Refine.RepShardHeaderList h B.headers hv
[1628] open  a : Refine.RepProofList h B.proofs pv
[1629] open  a : Refine.RepOpenedRound h B.pinned nv
[1630] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1631] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1632] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1633] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1634] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1635] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1636] open  {active} : StarkWire.SysCircuitList
[1637] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1638] open  ha : Refine.RepNatList h ids idv
[1639] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1640] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1641] open  hp : Refine.RepExtListList h pins pv
[1642] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1643] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1644] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1645] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1646] open  {d} : ℕ
[1647] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1648] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1649] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1650] open (local)  a : cs ∈ traces
[1651] open (local)  ⦃a⦄ : StarkWire.ByteList
[1652] open (local)  a : a ∈ bytes
[1653] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1654] open (local)  a : rn ∈ recNodes
[1655] open (local)  a : rn.2.2.size < 2 ^ 40
[1656] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1657] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1658] open (local)  a : cs ∈ sum.traces
[1659] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1660] open (local)  a : lf ∈ sum.leaves
[1661] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1662] open (local)  a : rn ∈ sum.recNodes
[1663] open (local)  ex : StarkWire.Digest32Words
[1664] open (local)  a : ex ∈ sum.externals
[1665] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1666] open  hsome : read n = some step
[1667] open  hne : step.od ≠ od
[1668] open  hnone : read n = none
[1669] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1670] open  vkA : ByteArray
[1671] open  blob : List UInt8
[1672] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1673] open  od : StarkWire.Digest32Words
[1674] open  hread : read n = some step
[1675] open  had : step.ad = Refine.Aggr.keyDigest blob
[1676] open  hod : step.od = od
[1677] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Range.stmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Range.stmtDigest j.rightBytes))
[1678] open (local)  a : blob' = blob
[1679] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1680] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes)
[1681] open (local)  a : nL.1 = vkA
[1682] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1683] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes)
[1684] open (local)  a : nR.1 = vkA
[1685] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od 12
[1686] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1687] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1688] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1689] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1690] open  hrecRange : ∀ {blob' : List UInt8} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1691] open  hinv : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) < Refine.Range.rangeLo (AggregatePure.aggrParseRange out)
[1692] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision (out :: hashed)
[1693] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1694] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Range.rangeHi (AggregatePure.aggrParseRange j.leftBytes) ≠ Refine.Range.rangeLo (AggregatePure.aggrParseRange j.rightBytes)
[1695] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1696] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1697] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1698] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1699] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1700] open  {cd} : StarkWire.Digest32Words
[1701] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → read c = none
[1702] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1703] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1704] open  hdec : CertiFri.P3.Wire.decodeKey vkA = some kA
[1705] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true = true
[1706] open  hs : kA.toPinnedSystem = some sysA
[1707] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1708] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1709] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1710] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1711] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1712] open (local)  a : c ∈ cs
[1713] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1714] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1715] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1716] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1717] open  {P} : CertiFri.Stark.Profile
[1718] open  {balance} : Bool
[1719] open  {plain} : Bool
[1720] open  checked : P.keyChecksPinnedImported CertiFri.Stark.Preset.binary kb T balance plain = true
[1721] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1722] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1723] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1724] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1725] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1726] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1727] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1728] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1729] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1730] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1731] open  a : i < 65536
[1732] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1733] open  a : Refine.RepShardHeader h hd hv
[1734] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1735] open  a : Refine.RepProof h q pv
[1736] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1737] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1738] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1739] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1740] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1741] open  a : Refine.RepExtListList h pins nv
[1742] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1743] open  ok : Refine.Aggr.FixedWeights.check s = true
[1744] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1745] open  count : Refine.Canon tbl.circuits.size
[1746] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1747] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1748] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[1749] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1750] open  {maxDepth} : ℕ
[1751] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1752] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1753] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1754] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1755] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1756] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1757] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1758] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1759] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1760] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1761] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1762] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1763] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1764] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1765] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1766] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1767] open (local)  a : rom.Valid
[1768] open (local)  a : rom.entries.length ≤ rowCap
[1769] open (local)  a : rows.length ≤ rowCap
[1770] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1771] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1772] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1773] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1774] open (local)  a : kv ∈ p.consts
[1775] open (local)  a : kv ∈ p.blobs
[1776] open (local)  a : kv ∈ p.roles
[1777] open (local)  a : kv ∈ p.trees
[1778] open (local)  a : kv ∈ p.advice
[1779] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1780] open  root : n.1 = CertiFri.P3.Wire.encodeKey kA
[1781] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1782] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1783] open  log : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1784] open (local)  {ap} : AggregatePure.AllowedParams
[1785] open (local)  {w} : AggregatePure.ChildProofWitness
[1786] open (local)  {dig} : StarkWire.Digest32Words
[1787] open (local)  a : AggregateSpec.TreeUsesChild t w
[1788] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1789] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1790] open  {blob} : ByteArray
[1791] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1792] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1793] open  {allow} : StarkWire.ByteList
[1794] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1795] open  canonical : CompressWrapSpec.ValidBytes allow
[1796] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1797] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1798] open  {pre} : ByteArray × ByteArray → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1799] open  {Valid} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1800] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1801] open  {ko} : CertiFri.P3.Digest
[1802] open  {cp} : ByteArray × ByteArray
[1803] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1804] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1805] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (CertiFri.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1806] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1807] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1808] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1809] open (local)  a : cb.size < 2 ^ 35
[1810] open (local)  a : n.2.1.size < 2 ^ 35
[1811] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1812] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1813] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1814] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1815] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1816] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1817] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1818] open (local)  a : evalLeaves = []
[1819] open (local)  a : pCtx.hasAxioms = true
[1820] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1821] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1822] open (local)  a : c₀ ∈ block
[1823] open (local)  addr : IxCCAiur.IxVM.Wire.DigestWords
[1824] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1825] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1826] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1827] open (local)  a : seeds = []
[1828] open (local)  a : IxCCAiur.IxVM.Wire.DigestWords
[1829] open (local)  a : a ∈ seeds
[1830] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1831] open (local)  refClaim : ByteArray
[1832] open (local)  refRoleBytes : ByteArray
[1833] open (local)  refConstBytes : ByteArray
[1834] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1835] open (local)  falseAddr : IxCCAiur.IxVM.Wire.DigestWords
[1836] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1837] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1838] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1839] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.DigestWords), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1840] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1841] open  {entryA} : String
[1842] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1843] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1844] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1845] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1846] open  {pkgBytesV} : ByteArray
[1847] open  {srcBytesV} : ByteArray
[1848] open  {pinnedPkgV} : ByteArray
[1849] open  {pinnedVkV} : ByteArray
[1850] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1851] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1852] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1853] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1854] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1855] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1856] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1857] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1858] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1859] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1860] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1861] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1862] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1863] open (local)  {tbl} : List ByteArray
[1864] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1865] open (local)  t : AggregatePure.AggrTreeWitness
[1866] open (local)  a : t.rootStep = w
[1867] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1868] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1869] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1870] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1871] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1872] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1873] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1874] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1875] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1876] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1877] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1878] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1879] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1880] open (local)  tbl : List ByteArray
[1881] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1882] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1883] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1884] open  view : IxVM.Refinement.View
[1885] open  hashedBlobs : List ByteArray
[1886] open  refs : List ByteArray
[1887] open  b₀ : Address
[1888] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1889] open  Dep : Address → Address → Prop
[1890] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1891] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1892] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1893] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1894] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1895] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1896] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1897] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1898] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1899] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1900] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1901] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1902] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1903] open  {root} : CertiFri.P3.Digest
[1904] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1905] open  hk : n.1 = CertiFri.P3.Wire.encodeKey k
[1906] open  hd : CertiFri.P3.Wire.decodeKey n.1 = some k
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
[1924] open  hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1925] open  hvV : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1926] open  l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1927] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1928] open (local)  s : AggregatePure.AggrStepWitness
[1929] open (local)  a : raw m = some s
[1930] open (local)  idxV : ℕ
[1931] open (local)  blob : ByteArray
[1932] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1933] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1934] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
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
[1946] open  {setup} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K
[1947] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1948] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1949] open  {wt} : ι → CertiFri.P3.DomainSep.KeyedInput → ℕ
[1950] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1951] open  {κ} : ℕ → ℕ → ℝ
[1952] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1953] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1954] open  {A} : Type
[1955] open  adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1956] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1957] open  {W} : ι → ℕ
[1958] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1959] open  hcl : Class A adv root
[1960] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1961] open  depth : ℕ
[1962] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1963] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1964] open  {pA} : CertiFri.Stark.Profile
[1965] open  {pV} : CertiFri.Stark.Profile
[1966] open  {sA} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1967] open  {sV} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1968] open  {tA} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1969] open  {tV} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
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
[1981] open  {keyO} : CertiFri.P3.Wire.Key
[1982] open  {sysO} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1983] open  {TO} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1984] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1985] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[1986] open  hsysO : keyO.toSystem = some sysO
[1987] open  hckO : keyO.check = true
[1988] open  hwO : keyO.wireOk = true
[1989] open  hrootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[1990] open  hkcO : Pf.keyChecksOneShardImported pre (CertiFri.P3.Wire.encodeKey keyO) TO false true = true
[1991] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1992] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1993] open (local)  WF : ℕ
[1994] open (local)  WO : ℕ
[1995] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[1996] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[1997] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[1998] open (local)  outF : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[1999] open (local)  outerOut : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2000] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2001] open (local)  a : Class (((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[2002] open (local)  WI : Bool → ℕ
[2003] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2004] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2005] open  {vkBytesO} : ByteArray
[2006] open  {keyO} : CertiFri.P3.Wire.ZkKey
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
[2017] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some keyO
[2018] open  hTO : CertiFri.Exec.Stark.fixedTraceOkZk sysO TO = true
[2019] open  hRootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2020] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2021] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2022] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2023] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2024] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2025] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (CertiFri.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2026] open (local)  a : Class ((CertiFri.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2027] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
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
[2042] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2043] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2044] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2045] open (local)  hopOut : Fin (7 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2046] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2047] open (local)  a : Class (((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2048] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2049] open  {Node} : Type
[2050] open  {NS} : ℕ
[2051] open  hS : setup.QueryBound NS
[2052] open  V : Ix.Cert.Aggr.Recursion.RomVerifier CertiFri.P3.ByteOracle.ByteAns Node
[2053] open  root : K × A → Node
[2054] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2055] open  hcol : Refine.Range.Collision xs
[2056] open (local)  a : e₁.fst = e₂.fst
[2057] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2058] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2059] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2060] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2061] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2062] open  hlen : cb.size < 2 ^ 35
[2063] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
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
[2119] open  hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true
[2120] open  hTA : CertiFri.Exec.Stark.fixedTraceOk sysA TA = true
[2121] open  {BF} : CertiFri.Stark.BatchBounds
[2122] open  {BV} : CertiFri.Stark.BatchBounds
[2123] open  {BA} : CertiFri.Stark.BatchBounds
[2124] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2125] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2126] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2127] open  {BO} : CertiFri.Stark.BatchBounds
[2128] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2129] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2130] open  hplainCO : CertiFri.Stark.Admissible.constraintsPlainOk sysO = true
[2131] open  hTO : CertiFri.Exec.Stark.fixedTraceOk sysO TO = true
[2132] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2133] open (local)  s₀ : CertiFri.P3.Digest
[2134] open (local)  {fslots} : ℕ
[2135] open (local)  {slots} : ℕ
[2136] open (local)  {width} : ℕ
[2137] open (local)  _hfslots : 32 ≤ fslots
[2138] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2139] open (local)  _hwidth : 32 ≤ width
[2140] open (local)  {W_aux} : Type
[2141] open (local)  [inst] : Fintype W_aux
[2142] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2143] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2144] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2145] open (local)  _hψ0 : CertiFri.Qrom.IsUnitState ψ0
[2146] open (local)  {Q} : ℕ
[2147] open (local)  {NvF} : ℕ
[2148] open (local)  {NvV} : ℕ
[2149] open (local)  {NvA} : ℕ
[2150] open (local)  {NvO} : ℕ
[2151] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2152] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2153] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2154] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2155] open (local)  _hNvF : BF.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2156] open (local)  _hNvV : BV.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2157] open (local)  _hNvA : BA.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2158] open (local)  _hNvO : BO.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2159] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2160] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2161] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2162] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2163] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2164] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2165] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2166] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2167] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2168] open (local)  m : ℕ
[2169] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2170] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2171] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2172] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2173] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2174] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2175] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.BatchBounds
[2176] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2177] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2178] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2179] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2180] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2181] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2182] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2183] open (local)  {advU} : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2184] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2185] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2186] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2187] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2188] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2189] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2190] open (local)  attemptV : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2191] open (local)  attemptO : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2192] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2193] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2194] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2195] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2196] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2197] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2198] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2199] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2200] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2201] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2202] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2203] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2204] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2205] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2206] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2207] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2208] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2209] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2210] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2211] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2212] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2213] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2214] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2215] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2216] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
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
[2229] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2230] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2231] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2232] open (local)  _hAdvU : ∀ (d : CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU d k)
[2233] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2234] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2235] open (local)  attemptBind : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2236] open (local)  attemptShard : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2237] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2238] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2239] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2240] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2241] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2242] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2243] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2244] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2245] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2246] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2247] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2248] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2249] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2250] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2251] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2252] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2253] open  {rA} : CertiFri.P3.Digest
[2254] open  hkey : kA.preprocessedCommit = some #[rA]
[2255] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (CertiFri.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2256] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2257] open (local)  a : x = CertiFri.P3.Wire.encodeKey kA
[2258] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2259] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2260] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2261] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2262] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2263] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2264] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2265] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2266] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2267] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2268] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv vk) WO
[2269] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2270] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2271] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2272] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2273] open  {pre} : CertiFri.Stark.HidingPreset
[2274] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2275] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2276] open  hwO : keyO.key.wireOk = true
[2277] open  hrwO : keyO.randomizerWidth < 65536
[2278] open  hmlO : keyO.minLogDegree < 65536
[2279] open  hrootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2280] open  hkcO : Pf.zkKeyChecksSingleImported pre (CertiFri.P3.Wire.encodeZkKey keyO) TO false true = true
[2281] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2282] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2283] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[2284] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2285] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2286] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2287] open (local)  keyO : CertiFri.P3.Wire.Key
[2288] open (local)  sysO : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2289] open (local)  TO : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2290] open (local)  a : CertiFri.P3.Wire.decodeKey vkBytes = some keyO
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
[2313] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some keyO
[2314] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2315] open  hTO : CertiFri.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2316] open  hRootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[2317] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2318] open  {rejectInactive} : Bool
[2319] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2320] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2321] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2322] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2323] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2324] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2325] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2326] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2327] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2328] open  {view} : IxVM.Refinement.View
[2329] open  {hashedBlobs} : List ByteArray
[2330] open  {refs} : List ByteArray
[2331] open  {b₀} : Address
[2332] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2333] open  {Dep} : Address → Address → Prop
[2334] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (CertiFri.P3.Wire.encodeKey kV) = Except.ok progA
[2335] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2336] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => CertiFri.Exec.Stark.SAttemptPrunedZk.preamble (CertiFri.P3.CompactZkTransfer.compactZkSingleOf (CertiFri.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2337] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2338] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2339] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2340] open (local)  i : Fin 0
[2341] open (local)  predKey : ByteArray
[2342] open (local)  hsz : predKey.size < 2 ^ 64
[2343] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2344] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2345] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2346] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2347] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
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
[2359] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2360] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2361] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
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
[2374] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2375] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2376] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2377] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2378] open (local)  vkDig : Fin (m + 1) → ByteArray
[2379] open (local)  cb : Fin (m + 1) → ByteArray
[2380] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2381] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2382] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2383] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2384] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2385] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2386] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2387] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2388] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2389] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2390] open (local)  _hQA : (Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2391] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2392] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2393] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2394] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2395] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2396] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2397] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2398] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2399] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2400] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2401] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2402] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2403] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2404] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2405] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2406] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2407] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2408] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2409] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2410] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2411] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2412] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2413] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2414] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2415] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2416] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2417] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2418] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2419] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ CertiFri.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2420] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2421] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2422] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2423] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2424] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2425] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2426] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2427] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2428] open (local)  _hQV : (Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2429] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2430] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2431] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2432] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2433] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2434] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2435] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2436] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2437] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2438] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2439] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2440] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2441] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2442] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2443] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2444] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2445] open (local)  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2446] open (local)  {Nv} : ℕ
[2447] open (local)  _hQ : (Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2448] open (local)  _hNv : B.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2449] open (local)  attempt : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2450] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2451] open  {B} : CertiFri.Stark.BatchBounds
[2452] open (local)  _hQ : Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2453] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2454] open (local)  attemptB : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2455] open (local)  attemptA : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2456] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2457] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2458] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2459] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2460] open  {q} : ℕ
[2461] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2462] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2463] open  {δ} : ℝ
[2464] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2465] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (CertiFri.Oracle.OracleComp.run H G.keygen) p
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
[2488] open  vk₀ : CertiFri.P3.Wire.Key
[2489] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2490] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2491] open (local)  q' : ℕ
[2492] open (local)  δ : ℝ
[2493] open (local)  a : δ < 1
[2494] open  m : ℕ
[2495] open  hm2 : 2 ≤ m
[2496] open  hdvd : m ∣ 2 ^ 32
[2497] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2498] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2499] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2500] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2501] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2502] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2503] open  queries : n ^ 2 ≤ 2 ^ 125
[2504] open  err : δ < 1 / 512
[2505] open (local)  q : ℕ
[2506] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2507] open  V : Type u_1
[2508] open  {keyL} : CertiFri.P3.Wire.Key
[2509] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2510] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2511] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2512] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2513] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2514] open  fixed : cL.sys.FixedOk
[2515] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk cL.sys = true
[2516] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2517] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2518] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2519] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2520] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2521] open  cap : n ≤ 2 ^ 64
[2522] open  costL : cL.total Q ≤ n
[2523] open  costO : cO.total Q ≤ n
[2524] open  d : Ix.Cert.IxVMBridge.Digest8
[2525] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2526] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2527] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2528] open  queries : n ^ 2 ≤ 2 ^ 127
[2529] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2530] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2531] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2532] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2533] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2534] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2535] open  cap : n ^ 2 ≤ 2 ^ 123
[2536] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2537] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2538] open  queries : n ≤ 2 ^ 61
[2539] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2540] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2541] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2542] open  fixed : c.sys.FixedOk
[2543] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk c.sys = true
[2544] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2545] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2546] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2547] open  fit : c.Fits budget
[2548] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2549] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2550] open  cost : c.total budget ≤ n
[2551] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2552] open  err : κ < 1 / 512
[2553] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2554] open  cost : c.total Q ≤ n
[2555] open  {tot} : ℝ
[2556] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2557] open  hsys : key.toPinnedSystem = some c.sys
[2558] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2559] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2560] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2561] open  queries : n ≤ 2 ^ 60
[2562] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2563] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2564] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2565] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2566] open  PO : CertiFri.Stark.Profile
[2567] open  {kO} : CertiFri.P3.Wire.Key
[2568] open  {d₀O} : CertiFri.P3.Digest
[2569] open  hwO : kO.wireOk = true
[2570] open  hckO : kO.check = true
[2571] open  hksO : kO.toSystem = some sysO
[2572] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2573] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2574] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2575] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2576] open  hmO : outerProg.Matches prepO
[2577] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2578] open  hfindO : prepO.find? outerProg.entry = some selO
[2579] open  hresO : selO.resolved.name = outerProg.entry
[2580] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2581] open (local)  _hfslots : max 32 (CertiFri.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2582] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2583] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2584] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2585] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2586] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2587] open (local)  _hNvO : CertiFri.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2588] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2589] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2590] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2591] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2592] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2593] open  {kO} : CertiFri.P3.Wire.ZkKey
[2594] open  hwO : kO.key.wireOk = true
[2595] open  hrwO : kO.randomizerWidth < 65536
[2596] open  hmlO : kO.minLogDegree < 65536
[2597] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2598] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2599] open (local)  _hfslots : max 32 CertiFri.Stark.defaultTensorChallengeCap ≤ fslots
[2600] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2601] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2602] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2603] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2604] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2605] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2606] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2607] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2608] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2609] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2610] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2611] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2612] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2613] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2614] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2615] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2616] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2617] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2618] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2619] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2620] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2621] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2622] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2623] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2624] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2625] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2626] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2627] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2628] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2629] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2630] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2631] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2632] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2633] open  {PO} : CertiFri.Stark.Profile
[2634] open  preO : CertiFri.Stark.Preset
[2635] open  hpreO : preO = CertiFri.Stark.Preset.balanced ∨ preO = CertiFri.Stark.Preset.fast ∨ preO = CertiFri.Stark.Preset.ultraZk
[2636] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some kO
[2637] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2638] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2639] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2640] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2641] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2642] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2643] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2644] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2645] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2646] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2647] open  preO : CertiFri.Stark.HidingPreset
[2648] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some kO
[2649] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2650] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2651] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2652] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2653] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2654] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2655] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2656] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2657] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2658] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2659] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2660] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2661] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2662] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2663] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2664] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2665] open  hTF : CertiFri.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2666] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2667] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2668] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2669] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2670] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2671] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2672] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2673] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2674] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2675] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2676] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2677] open  {extNames} : Fin (m + 1) → String
[2678] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2679] open  {pres} : Fin (m + 1) → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2680] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2681] open  vkDig : Fin (m + 1) → ByteArray
[2682] open  cb : Fin (m + 1) → ByteArray
[2683] open  hvk0 : (vkDig 0).size = 32
[2684] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2685] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2686] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2687] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2688] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2689] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2690] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2691] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2692] open (local)  i : Fin (m + 1)
[2693] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (Address.blake3Pure (cb i)).hash
[2694] open (local)  a : cb = cb✝ i
[2695] open  {fuels} : Fin k → ℕ
[2696] open  {extNames} : Fin k → String
[2697] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2698] open  {pres} : Fin k → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2699] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2700] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2701] open  vkDig : Fin k → ByteArray
[2702] open  cb : Fin k → ByteArray
[2703] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2704] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2705] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2706] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2707] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2708] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2709] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (Address.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, CertiFri.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = CertiFri.Stark.Preset.balanced ∨ pre = CertiFri.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ CertiFri.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ CertiFri.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ CertiFri.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (CertiFri.P3.Wire.encodeMessages #[]) pb = true
[2710] open (local)  i : Fin k
[2711] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2712] open (local)  i : Fin 3
[2713] open (local)  i : Fin (3 + 1)
[2714] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2715] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2716] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2717] open (local)  hopOut : Fin (3 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2718] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2719] open (local)  a : Class (((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2720] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2721] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2722] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2723] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2724] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2725] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2726] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2727] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2728] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2729] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2730] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2731] open (local)  hopOut : Fin (m + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2732] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2733] open (local)  a : Class (((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2734] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2735] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2736] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2737] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2738] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2739] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2740] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2741] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2742] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2743] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2744] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2745] open  {TF} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2746] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2747] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2748] open  {JointFails} : ByteArray → (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2749] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2750] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2751] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2752] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2753] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2754] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2755] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2756] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2757] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2758] open (local)  pins : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2759] open (local)  vkDig : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2760] open (local)  cb : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2761] open (local)  rootSpec : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2762] open  {InnerFails} : (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2763] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2764] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2765] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2766] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2767] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2768] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2769] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2770] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2771] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2391
[2772] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[2773] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 36791858088640512
[2774] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2775] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2776] open (local)  a : rows.length ≤ 2 ^ 39
[2777] open  hsz : key.size < 2 ^ 64
[2778] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2779] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2780] open  key : ByteArray
[2781] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2782] open  hm : Refine.Outer.NarrowCW.Matches prep
[2783] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2784] open  hsrc : LO.base.source = prep.environment.source
[2785] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2786] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2787] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2788] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2789] open  {pre} : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2790] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2791] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2792] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2793] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2794] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2795] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2796] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2797] open (local)  i : Fin 8
[2798] open  {predKey} : ByteArray
[2799] open  hsz : predKey.size < 2 ^ 64
[2800] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2801] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2802] open  {T} : CertiFri.P3.FixedKeygen.FixedTrace CertiFri.P3.Goldilocks
[2803] open  hsrc : L.base.source = prep.environment.source
[2804] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2805] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2806] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2807] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2808] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2809] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2810] open  hname : R.name = sel.resolved.name
[2811] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2812] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2813] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2814] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2815] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2816] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2817] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2818] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2819] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2820] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2821] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2822] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2823] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2824] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2825] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2826] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2827] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2828] open  h64 : Refine.Lenient.SampleBound 64 calls
[2829] open  cb₀ : ByteArray
[2830] open  hcb₀ : cb₀.size < 2 ^ 35
[2831] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb₀) = b
[2832] open (local)  a : cb = cb₀
[2833] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2834] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2835] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2836] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2837] open  vkDig₀ : ByteArray
[2838] open  hvk32 : vkDig₀.size = 32
[2839] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig
[2840] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
[2841] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2842] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2843] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2844] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2845] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2846] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2847] open  {x} : MultiStark.F
[2848] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2849] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2850] open (local)  a : ZMod.val x = 0
[2851] open  {ms} : StarkWire.BatchMessageList
[2852] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2853] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2854] open  {ws} : StarkWire.NatList
[2855] open  {wv} : Aiur.SourceValue MultiStark.F
[2856] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2857] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2858] open  weights : Refine.RepNatList h ws wv
[2859] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2860] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2861] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2862] open  {name} : String
[2863] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2864] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2865] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2866] open  hk : CertiFri.P3.Wire.decodeKey kb = some k
[2867] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2868] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2869] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2870] open  {kb'} : ByteArray
[2871] open  {cb'} : ByteArray
[2872] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2873] open  changed : CertiFri.P3.Wire.decodeClaims cb ≠ CertiFri.P3.Wire.decodeClaims cb'
[2874] open  {r0} : ℕ
[2875] open  {r1} : ℕ
[2876] open  {r2} : ℕ
[2877] open  {r3} : ℕ
[2878] open  {r4} : ℕ
[2879] open  {r5} : ℕ
[2880] open  {r6} : ℕ
[2881] open  {r7} : ℕ
[2882] open  {s0} : ℕ
[2883] open  {s1} : ℕ
[2884] open  {s2} : ℕ
[2885] open  {s3} : ℕ
[2886] open  {s4} : ℕ
[2887] open  {s5} : ℕ
[2888] open  {s6} : ℕ
[2889] open  {s7} : ℕ
[2890] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2891] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2892] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2893] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2894] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2895] open (local)  a : CertiFri.P3.Wire.PinnedBatch
[2896] open (local)  S : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2897] open (local)  a : CertiFri.P3.Wire.decodeBatchPinned pb = some a
[2898] open (local)  a : k.toPinnedSystem = some S
[2899] open  {dV} : StarkWire.Digest32Words
[2900] open  {dA} : StarkWire.Digest32Words
[2901] open  {len} : ℕ
[2902] open  {rowsK} : ℕ
[2903] open  {rowsP} : ℕ
[2904] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2905] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2906] open  hkb : kb.size ≤ 8 * rowsK + 7
[2907] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2908] open  hpb : pb.size ≤ 8 * rowsP + 7
[2909] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2910] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2911] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2912] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2913] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
