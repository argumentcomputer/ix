# Claim binder inventory

497 theorems, 43541 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFir.sh) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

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
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 243, 232–233, 189, 244–247, 182, 248–250, 6, 251, 67–69, 252, 79, 216, 81, 223–224, 253–254
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 206, 255–258, 193, 243, 232–233, 259–264, 79, 216, 81, 223–226
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 206, 193, 208–210, 243, 232–233, 265–267, 260–261, 268, 79, 216, 81, 223–226
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 269–293, 287–288, 294–297, 284–285, 298–300
* `Ix.Cert.Security.guardedArity_soundness_133` — 301–302, 232–233, 303–308, 182, 6, 79, 216, 81, 224, 254
* `Ix.Cert.Security.guardedField_soundness_133` — 301–302, 232–233, 303–307, 182, 6, 79, 216, 81, 224, 254
* `Ix.Cert.Security.guardedMemo_soundness_133` — 301–302, 232–233, 43–44, 54, 309–312, 303–307, 182, 6, 79, 216, 81, 224, 254
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 301–302, 232–233, 303–308, 182, 6, 79, 216, 81, 224, 254
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 301–302, 232–233, 303–308, 182, 6, 79, 216, 81, 224, 254
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 188, 7, 189–190, 19, 39, 21, 313, 23, 314, 25–27, 315–318
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 179, 8, 180–182, 19, 39–41, 21, 183–184, 24–27, 185, 29, 186, 319
* `Ix.HostAdmission.Checked.no_empty_type` — 320–327, 296–297, 328–330
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 320–325
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 331, 321, 332–334, 324, 335–339, 326, 340, 296–297, 328, 341, 330
* `Ix.Kernel.model_exists` — 342–344, 321, 345–348
* `Ix.Kernel.model_exists_cfg` — 342–344, 321, 345–346, 349, 347, 350
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 351–369, 324, 370–381
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 368, 382–385, 324, 386–390, 361, 391–452, 451, 453, 451, 454, 451, 455–457, 451, 458, 456–457, 459–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 478–479, 481, 483–488
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 368, 382–385, 324, 386–390, 361, 391–395, 489–490, 398–420, 491, 422–452, 451, 453, 451, 454, 451, 455–457, 451, 458, 456–457, 459–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 478–479, 481, 483–488
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 368, 492–507, 361–362, 508, 419, 509, 144, 510–513, 139–141, 145, 514–535, 390, 536–542, 425–434, 159, 543–556, 150, 557–573, 55, 574–589, 439–450, 590–595, 451–452, 451, 453, 451, 454, 451, 455–457, 451, 458, 456–457, 459–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 478–479, 481, 483–488
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 344, 321, 596, 135, 597–607
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 608–612, 507, 613–615, 362, 616–653
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 395, 654, 54, 625–627, 655–658, 635–637, 659–660, 527, 661–667, 665, 668–673, 667, 674–681
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 608–610, 612, 507, 613–615, 362, 616–627, 682, 629–637, 683–684, 640, 685–688, 645–649, 689–691
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 395, 692–704, 702–703, 705–706, 693–704, 702–703, 705–706
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 395, 654, 54, 625–627, 655–656, 692, 658, 635–637, 659–660, 527, 661–664, 683, 707, 640, 708–709, 687–688, 645, 710–716
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 608–610, 612, 507, 613, 717, 354, 522, 367, 625–626, 718–729
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 395, 730, 693–704, 702–703, 705–706, 693–704, 702–703, 705–706
* `IxCC.Correct.Ep1Bridge.verify_sound` — 731–735, 324, 736–746, 743, 747–750, 291–292, 739–744, 751–757, 291–292, 758, 296–297
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 759, 54, 760, 572–573, 761–762, 144, 763–765, 243, 232, 766, 193, 767–772, 190, 260, 189, 244–245, 773–778, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 55, 759, 54, 760, 572–573, 761–762, 144, 763–765, 243, 232, 766, 193, 767–772, 190, 260, 189, 244–245, 773–776, 783–784, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 368, 785–831, 53, 832–853, 6, 79, 854, 81, 223, 855–860
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 368, 861–862, 785–814, 863–864, 817–831, 53, 832–848, 865–866, 851–853, 6, 79, 854, 81, 223, 855–860
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–780
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 657, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–780
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–780
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 657, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–780
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–780
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 657, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–780
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 657, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 657, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 657, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 344, 321, 55, 889, 759, 54, 890–891, 572–573, 761–762, 764, 872, 144, 892, 765, 243, 232, 766, 193, 767–769, 893, 876, 190, 260, 189, 244–245, 773, 877–879, 894–895, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888
* `IxVM.Refinement.Endpoint.circuitComposed` — 144, 896–898, 141, 899–900, 145, 901–918, 176, 919, 178
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 144, 896–898, 141, 899–900, 145, 901–918, 176, 919, 178
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 144, 896–898, 141, 899–900, 145, 901–918, 176, 919, 178
* `Refine.Aggr.ChildObserved.single` — 920–922, 654, 923–930, 929, 931–935, 932–937, 934, 938, 934, 938–940, 929, 941–943, 929, 944–946, 934, 947–951, 932, 952, 934–935, 953–958, 942, 959, 953, 960, 942, 961–963, 957, 964, 942, 959, 962, 965, 957, 964, 942, 959, 962, 966, 957, 964, 942, 959, 962, 967, 957, 964, 942, 959
* `Refine.Aggr.FixedActive.result` — 968–975, 922, 976–980
* `Refine.Aggr.FixedAllowed.entry_blob` — 981–998, 922, 999–1029
* `Refine.Aggr.FixedBatch.body` — 968, 1030–1032, 922, 1033, 977, 1034–1042, 1041, 1043, 1041, 1044, 1041, 1045, 1041, 1046, 1041, 1047, 1041, 1048, 1041, 1049
* `Refine.Aggr.FixedBatch.calculations` — 968, 920, 1030, 922, 976–977, 1050–1051
* `Refine.Aggr.FixedBatch.canonical` — 920, 1052, 1030, 1053–1056
* `Refine.Aggr.FixedBatch.canonical_size` — 1057, 1030, 1058
* `Refine.Aggr.FixedBatch.entry` — 968, 1059, 921, 1052, 922, 1033, 977, 1034–1035, 1060, 927–930, 929, 931–935, 932–937, 934, 938, 934, 938–940, 929, 941–943, 929, 944–946, 934, 947–951, 932, 952, 934–935, 953–958, 942, 959, 953, 960, 942, 961–963, 957, 964, 942, 959, 962, 965, 957, 964, 942, 959, 962, 966, 957, 964, 942, 959, 962, 967, 957, 964, 942, 959, 1061–1063, 1041, 1064–1066, 1041, 1067
* `Refine.Aggr.FixedBatch.extract` — 968, 920, 1068, 54, 1069–1070, 982, 1071–1072, 922, 1033, 977, 1073–1077, 1041–1042, 1041, 1043, 1041, 1044, 1041, 1045, 1041, 1046, 1041, 1047, 1041, 1048, 1041, 1049, 1041, 1064, 1061–1063, 1078–1080, 1041, 1067, 1081–1085
* `Refine.Aggr.FixedBatch.pinned` — 920, 1052, 1030, 969, 1053–1056, 1086–1089
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 920, 969, 1090–1091
* `Refine.Aggr.FixedBinding.bridge` — 968, 1059, 1070, 981–982, 1071, 921–922, 976–977, 1092–1096, 1077, 1041, 1097
* `Refine.Aggr.FixedBinding.catalog` — 968, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1095, 1099, 1077, 1041, 1100, 1041, 1101
* `Refine.Aggr.FixedBinding.cross` — 968, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1095, 1102, 1077, 1041, 1100, 1041, 1101
* `Refine.Aggr.FixedBinding.discharge` — 968, 1103, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1095, 1104, 1077, 1041, 1100, 1041, 1101
* `Refine.Aggr.FixedBinding.dynamic` — 968, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1095, 1105, 1077, 1041, 1106, 1041, 1097, 1041, 1097
* `Refine.Aggr.FixedBinding.eval` — 968, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1095, 1107, 1077, 1041, 1100, 1041, 1101
* `Refine.Aggr.FixedBudget.extract` — 968, 920, 969, 1068, 54, 1069–1070, 982, 1071–1072, 922, 1033, 977, 1108–1109, 1086, 1088, 1074–1077, 1041–1042, 1041, 1043, 1041, 1044, 1041, 1045, 1041, 1046, 1041, 1047, 1041, 1048, 1041, 1049, 1041, 1064, 1061–1063, 1110, 1085
* `Refine.Aggr.FixedBudget.result` — 968, 920, 969, 1030, 922, 976, 1111, 977, 1112–1113, 1109, 1086, 1114, 1038, 1115–1117
* `Refine.Aggr.FixedChallenge.transcript` — 920, 1052, 969, 1030, 968, 1118, 1109, 1086, 1054, 1119, 1055, 1115, 1120–1123, 922, 976, 1111, 1124–1132, 1116, 1133–1135
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1136–1141, 45, 1142–1145, 61, 1146–1152
* `Refine.Aggr.FixedChildBridge.of_leaf` — 920, 1153–1155, 47–48, 1156, 821, 1157–1161, 1085, 1162
* `Refine.Aggr.FixedChildBridge.of_recursive` — 920, 45, 1153–1155, 47–48, 1163–1164, 1157, 61, 1165–1173
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1136–1141, 1164, 45, 1154–1155, 1144–1145, 1174–1177
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 301, 1052, 1057, 1178–1181
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 301, 1052, 1057, 1178–1180, 1182
* `Refine.Aggr.FixedClaims.leaf` — 922, 1183–1184, 1033, 977, 1185, 921, 1186, 968, 54, 1052, 1072, 1187–1192, 1075, 1193–1201
* `Refine.Aggr.FixedClaims.recursive` — 922, 1183–1184, 1033, 977, 1185, 921, 1186, 968, 1153–1154, 1202, 1069, 1203–1204, 1072, 1205–1206, 1187–1188, 1207–1210, 1189–1190, 1211–1212, 1191, 1035, 1192, 1213–1218, 1198, 1219–1226, 1084, 1227–1228
* `Refine.Aggr.FixedComp.result` — 968, 1229–1230, 922, 1033, 977, 1231–1252, 921, 1253–1256
* `Refine.Aggr.FixedDispatch.leaf` — 968, 1059, 1069, 922, 1033, 977, 54, 1070, 982, 1071–1072, 1257–1258, 1192, 1075, 1259–1260, 1041, 1261, 1061–1063, 1041, 1067
* `Refine.Aggr.FixedDispatch.recursive` — 968, 1153–1154, 1069, 1072, 922, 1033, 977, 1257, 1035, 1192, 1213–1215, 1262–1264, 1084, 1227–1228
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265, 1155, 977, 1266–1267, 1041, 1106, 1041, 1097
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 968, 920, 45, 1153–1155, 977, 47–48, 1163, 1156, 1164, 821, 1157, 61, 1158, 1165, 1159, 1166–1167, 1160, 1168–1169, 1268–1269, 1171, 1085, 1162, 1172–1173
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 968, 1155, 977, 1270–1272, 1041, 1106, 1041, 1097, 1273–1274
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1275–1277
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265, 1155, 1278, 1266, 1279–1281
* `Refine.Aggr.FixedEntry.result` — 968, 1071, 1098, 921–922, 976–977, 1282–1283, 1041, 1097
* `Refine.Aggr.FixedEval.result` — 968, 1284–1285, 1236, 1286–1290, 921–922, 1033, 977, 1291–1294
* `Refine.Aggr.FixedExecution.calls` — 968, 920, 1052, 969, 1030, 977, 1295, 1109, 1086, 1296, 1115, 1077, 1297–1298
* `Refine.Aggr.FixedExecution.extract` — 968, 920, 969, 1068, 54, 1069–1070, 982, 1071–1072, 922, 1033, 977, 1295, 1109, 1086, 1088, 1074–1077, 1041–1042, 1041, 1043, 1041, 1044, 1041, 1045, 1041, 1046, 1041, 1047, 1041, 1048, 1041, 1049, 1041, 1064, 1061–1063, 1299–1300, 1085
* `Refine.Aggr.FixedFingerprint.result` — 968, 1285, 1236, 1286, 1301, 1284, 654, 1302–1306, 921–922, 976–977, 1307–1310, 1293, 1311–1314
* `Refine.Aggr.FixedInputs.pull` — 968–969, 1284, 1315, 922, 976, 1072, 977, 1316–1320
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 968, 922, 1033, 1130, 921, 1068, 1321–1324
* `Refine.Aggr.FixedLimbs.result` — 968, 1325, 922, 976, 1072, 977, 1326–1327
* `Refine.Aggr.FixedLoader.load_sys_one` — 1059, 1070, 921–922, 1033, 977, 1328, 1260, 1329–1330
* `Refine.Aggr.FixedLogup.result` — 968, 1284, 1301, 654, 1331–1332, 1285, 1236, 1241, 1333–1334, 1303, 922, 1243–1252, 1335, 1288, 1336, 1253, 1337–1351, 921, 1033, 977, 1352–1359
* `Refine.Aggr.FixedLookup.lookup` — 968–969, 1284, 1315, 922, 976, 1072, 977, 1360, 1318–1319, 1361
* `Refine.Aggr.FixedMaps.circuit` — 968, 922, 976, 1072, 977, 1315, 969, 1362–1364
* `Refine.Aggr.FixedMeta.read` — 968–970, 1315, 1231, 922, 976–977, 1072, 1365–1377, 1364, 1378–1388
* `Refine.Aggr.FixedNode.circuit` — 968–970, 1315, 1231, 922, 976, 1072, 977, 1389, 1377, 1364
* `Refine.Aggr.FixedNode.reads` — 968–969, 1284–1285, 1390–1391, 1315, 922, 976, 1072, 977, 1392–1393
* `Refine.Aggr.FixedOodLoop.result` — 968–969, 1394–1406, 1239, 1237–1238, 1241, 1407–1408, 1245, 1251, 1409–1418, 921–922, 1033, 1130, 1419–1435
* `Refine.Aggr.FixedPair.pair` — 968, 1436–1437, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1438–1439, 1077, 1041, 1100, 1041, 1101
* `Refine.Aggr.FixedPair.structural` — 968, 1436–1437, 1059, 1070, 981–982, 1071, 1098, 921–922, 976–977, 1438, 1440, 1077, 1041, 1100, 1041, 1101
* `Refine.Aggr.FixedPair.wrap` — 968, 1103, 1059, 1070, 981–982, 1071, 921–922, 976–977, 1441, 1438, 1442, 1041, 1097, 1274, 1443–1445
* `Refine.Aggr.FixedParent.child` — 968, 920, 969, 1153–1154, 1069, 1072, 922, 976–977, 1446, 1109, 1086, 1088, 1447–1453, 1077, 1297
* `Refine.Aggr.FixedParent.covered_miss_le` — 121, 1454, 26, 1455
* `Refine.Aggr.FixedParent.extract` — 968, 920, 969, 1154–1155, 922, 976–977, 921, 1456, 1446, 1109, 1086, 1088, 1451, 1457–1458, 1077, 1297, 1041, 1097, 1459–1462
* `Refine.Aggr.FixedParent.of_replay` — 968, 920, 969, 1154–1155, 922, 976, 921, 977, 1463–1464, 1041, 1097, 1459–1462
* `Refine.Aggr.FixedPinLoop.result` — 968, 970–971, 1465–1466, 1111, 1467, 921–922, 976–977, 1468–1473
* `Refine.Aggr.FixedPinRows.result` — 968–971, 1474, 972, 1475, 973, 1125, 922, 976–977, 1476–1479
* `Refine.Aggr.FixedPolicy.extract` — 968, 920, 969, 1068, 54, 1069–1070, 982, 1071–1072, 922, 1033, 977, 1480, 1109, 1086, 1088, 1074–1077, 1041–1042, 1041, 1043, 1041, 1044, 1041, 1045, 1041, 1046, 1041, 1047, 1041, 1048, 1041, 1049, 1041, 1064, 1061–1063, 1079, 1481, 1085
* `Refine.Aggr.FixedPolicy.tableFacts` — 968–969, 977, 1030, 922, 976, 920, 1482, 1035, 1053, 1086, 1483, 1050
* `Refine.Aggr.FixedPolicy.widths` — 968–969, 977, 1030, 922, 976, 1484, 1038, 1050, 1485
* `Refine.Aggr.FixedPrep.merkle` — 968, 922, 976, 1186, 977, 1486–1488
* `Refine.Aggr.FixedPrep.result` — 968, 922, 976, 1186, 977, 1486–1488
* `Refine.Aggr.FixedRangeEntry.child` — 968, 1153–1154, 922, 976, 921, 977, 1069, 1489, 1213–1215, 1490, 1263–1264, 1041, 1097, 1084, 1227–1228
* `Refine.Aggr.FixedRangeEntry.join` — 968, 1153–1154, 922, 976, 921, 1098, 977, 1489, 1213–1215, 1491, 1263–1264, 1041, 1492, 1041, 1493, 1041, 1097, 1084, 1227–1228, 1041, 1097, 1084, 1227–1228, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097
* `Refine.Aggr.FixedRangeEntry.leaf` — 968, 922, 976, 921, 1098, 977, 1494–1495, 1321, 1489, 1496–1498, 1263, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097
* `Refine.Aggr.FixedRangeEntry.output` — 968, 922, 976, 921, 1098, 977, 1489, 1499, 1077
* `Refine.Aggr.FixedRangeEntry.root` — 968, 1153–1154, 922, 976, 921, 1098, 977, 1321, 1489, 1496, 1500, 1213–1215, 1501, 1263–1264, 1041, 1492, 1041, 1097, 1084, 1227–1228, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097, 1041, 1097
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 121, 1454, 26, 1455
* `Refine.Aggr.FixedRangeExecution.extract` — 968, 920, 969, 1154–1155, 922, 976, 921, 977, 1502, 1463, 1297, 1041, 1097, 1459–1462
* `Refine.Aggr.FixedRangeExecution.of_replay` — 968, 920, 969, 1154–1155, 922, 976, 921, 977, 1502, 1463–1464, 1041, 1097, 1459–1462
* `Refine.Aggr.FixedRangeLeaf.verify` — 968, 920, 969, 977, 976, 1503–1505, 1188, 1506, 1111, 1124, 1467, 1126–1129, 1507–1508, 1109, 1086, 1509–1516, 1077, 1297, 1517–1519, 1041, 1097, 1041, 1097
* `Refine.Aggr.FixedRangeTree.join` — 920, 969, 1153–1155, 1520–1523, 1521–1531
* `Refine.Aggr.FixedRangeTree.leaf` — 920, 969, 1153–1155, 1532
* `Refine.Aggr.FixedRangeTree.reconstruct` — 920, 969, 1153–1154, 1503, 1533–1542, 1517–1518
* `Refine.Aggr.FixedRangeTree.result` — 920, 969, 1153–1155, 1109, 1086, 1054, 1088, 1543, 1521–1523, 1544–1547, 1171, 1085
* `Refine.Aggr.FixedRecursive.extract_lenient` — 968, 1059, 1202, 1069, 921, 1548, 922, 1205, 1033, 1209–1210, 1549, 1035, 1550–1552, 1224–1225, 1553–1554, 927–930, 929, 931–935, 932–937, 934, 938, 934, 938–940, 929, 941–943, 929, 944–946, 934, 947–951, 932, 952, 934–935, 953–958, 942, 959, 953, 960, 942, 961–963, 957, 964, 942, 959, 962, 965, 957, 964, 942, 959, 962, 966, 957, 964, 942, 959, 962, 967, 957, 964, 942, 959
* `Refine.Aggr.FixedRecursive.extract_pinned` — 968, 1059, 1202, 1069, 921, 1548, 922, 1205, 1033, 1209–1210, 1549, 1035, 1550–1552, 1224–1226, 1553–1555, 1084, 1227
* `Refine.Aggr.FixedRecursive.result` — 968, 1202, 1069, 921–922, 1205, 1033, 1209–1210, 1549, 1153–1154, 1035, 1213, 1216, 1552, 1224–1226, 1553–1554, 1556–1558, 1084, 1227–1228
* `Refine.Aggr.FixedRomPull.result` — 968–969, 1284, 1315, 922, 976, 1072, 977, 1559–1564
* `Refine.Aggr.FixedRoots.facts` — 968–969, 1315, 970, 1231–1232, 1565, 1377, 1566
* `Refine.Aggr.FixedRoots.result` — 968, 1284, 1301, 654, 1285, 1567, 1236, 1286, 1342, 1241, 1409, 1417, 921–922, 976–977, 1568–1569, 1336, 1570–1573, 1293, 1574
* `Refine.Aggr.FixedSamples.bound` — 977, 1575–1578, 921–922, 1033, 1579–1582
* `Refine.Aggr.FixedSamples.covered_failure_le` — 121, 1454, 26, 1455
* `Refine.Aggr.FixedSamples.failure` — 977, 1583, 1063, 1584–1585, 1063, 1586
* `Refine.Aggr.FixedSamples.twoRejected` — 1144, 977, 1587, 1583
* `Refine.Aggr.FixedShard.result` — 654, 968–969, 1394, 1588–1591, 1237–1238, 1592, 1475, 1111, 1593–1597, 1125, 921–922, 1033, 977, 1598–1618
* `Refine.Aggr.FixedShardLoop.shards` — 968, 920, 1052, 1030, 977, 1619, 1296, 1298, 922, 976, 1111, 1467, 1125, 1129, 1126–1128, 1620, 1072, 1130, 1621–1630
* `Refine.Aggr.FixedSplit.result` — 968–970, 1631, 1398, 971, 1475, 922, 976, 974–975, 1467, 1596, 1124, 977, 1632–1638
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 968, 920, 45, 969, 1164, 821, 1265, 1639
* `Refine.Aggr.FixedTraversal.extract_range` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265–1266, 1640–1642, 1155, 1643–1645, 1171, 1646–1651
* `Refine.Aggr.FixedTraversal.extract_tree` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265–1266, 1640–1642, 1155, 1652, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1660–1662
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1663
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 968, 920, 969, 1164, 1664–1668
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1660, 1669–1672, 1041, 1097, 1673, 1517–1518, 1521–1523, 1521–1523, 1674–1679
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265–1266, 1640–1641, 1155, 1680–1681, 1644–1645, 1171, 1085, 1682, 1648–1651
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1660, 1669–1671, 1683–1685, 1041, 1097, 1673
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 920, 47–48, 821, 1155, 1145, 1150
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265–1266, 1640–1642, 1503, 1686–1687
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1660, 1669, 1688–1689
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1660, 1669, 1690
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1164, 1154–1155, 1145, 1691
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1164, 821, 1692, 1154–1155, 1145, 1693
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 968, 920, 45, 969, 1164, 1265, 1640–1642, 1155, 1660, 1669, 1694
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 968, 920, 45, 969, 47–48, 1163, 1156, 1164, 821, 1265–1266, 1640–1641, 1695–1697, 1171
* `Refine.Aggr.FixedVerifiedNode.extract` — 1698, 920, 969, 54, 47–48, 52–53, 50–51, 1136–1141, 1144, 45, 1642, 1699–1702, 1502, 1446, 1109, 1086, 1088, 1703–1704, 591, 1705, 593–595, 1706–1708, 178, 1709–1710, 1041, 1097, 1459–1462
* `Refine.Aggr.FixedVerifier.acceptance` — 968, 920, 1052, 969, 1030, 977, 922, 976, 1295, 1109, 1086, 1088, 1296, 1115, 1077, 1050, 1711, 1297–1298, 1085
* `Refine.Aggr.FixedVerifier.extract` — 968, 920, 969, 1068, 54, 1069–1070, 982, 1071–1072, 922, 1033, 977, 1446, 1109, 1086, 1088, 1074–1077, 1041–1042, 1041, 1043, 1041, 1044, 1041, 1045, 1041, 1046, 1041, 1047, 1041, 1048, 1041, 1049, 1041, 1064, 1061–1063, 1299, 1085
* `Refine.Aggr.FixedVerifier.gates` — 968, 920, 969, 1068, 54, 1069–1070, 982, 1071–1072, 922, 1033, 977, 1446, 1109, 1086, 1088, 1074–1077, 1264, 1712, 233, 1713–1715, 1085, 1716
* `Refine.Aggr.FixedVerifier.ood` — 968–969, 1394, 1717, 1398–1406, 1239, 1237–1238, 1241, 1407–1408, 1245, 1251, 1409–1418, 921–922, 1033, 1130, 1419–1435
* `Refine.Aggr.FixedVerifier.output` — 920, 1052, 1030, 54, 1549, 1072, 1296, 1718–1721
* `Refine.Aggr.FixedVerifier.shards` — 968, 920, 1052, 969, 1030, 977, 922, 976, 1722–1723, 1109, 1086, 1296, 1115, 1077, 1297, 1050, 1724, 1588, 1315, 1590, 1475, 1111, 1467, 1594, 1597, 1595–1596, 1125, 921–922, 976, 1130, 1725, 1621, 1726–1736, 1478, 1737
* `Refine.Aggr.FixedWeights.weights` — 968–969, 977, 922, 1033, 1072, 1738–1742
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1750–1751, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1750–1751, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1750–1751, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 344, 321, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1752–1753, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1750–1751, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888, 859–860
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1750–1751, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888, 859–860
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1750–1751, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888, 859–860
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 344, 321, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 244–245, 773–776, 1752–1753, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888, 859–860
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 827, 1755–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1164, 821, 1642, 1154, 1774, 1641, 43–44, 1157, 1775–1783
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1164, 821, 1642, 1784, 1641, 43–44, 1785–1787, 1778–1783
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1164, 821, 1788, 1642, 1784, 1641, 43–44, 1789–1790, 1787, 1791
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1164, 821, 1642, 1144, 1641, 1792–1798, 1157, 1799, 1775, 1800–1804, 1801–1803, 1805, 1779–1783, 1779–1783, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854–1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854–1866, 74–77, 1867, 1874, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 368, 101–102, 1875, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854–1858, 1861, 1876, 1862–1865, 1171, 1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1861, 1876, 1862–1865, 1171, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 368, 101–102, 1875, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854–1858, 1861, 1876, 1862–1865, 1171, 1866, 74–77, 1867, 1874, 79–91, 88–90, 1869, 1861, 1876, 1862–1865, 1171, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 368, 101–102, 1877, 104, 1878, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 1855–1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 368, 1879–1885, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 1855–1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 368, 1879–1885, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1855–1866, 74–77, 1867, 1874, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 368, 1879–1885, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 1855–1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 344, 321, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854–1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806, 1886, 461, 468–471, 296–297, 473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296–297, 473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296–297, 473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 344, 321, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854–1866, 74–77, 1867, 1874, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806, 1886, 461, 468–471, 296–297, 473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296–297, 473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296–297, 473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854–1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854–1866, 74–77, 1867, 1874, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 1866, 74–77, 1867–1868, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 368, 101–102, 1877, 104, 1878, 49, 45, 47, 50, 52, 61–63, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854, 71–77, 1887, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1877, 67–70, 67–69, 1854, 71–77, 1893, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 368, 123, 101–102, 1894, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854, 71–77, 1893, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 123, 101–102, 67–70, 67–69, 1854, 71–77, 1893, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 368, 101–102, 1895, 104, 1896, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854, 71–77, 1893, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1895, 67–70, 67–69, 1854, 71–77, 1893, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 368, 1879–1885, 49, 45, 47, 50, 52, 61–63, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854, 71–77, 1887, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 1879–1885, 67–70, 67–69, 1854, 71–77, 1893, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 368, 101–102, 1877, 104, 1878, 45, 47, 50, 52, 61–63, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854, 96, 72–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1877, 67–70, 67–69, 1854, 96, 72–77, 1898, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 368, 123, 101–102, 1894, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854, 96, 72–77, 1898, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 123, 101–102, 67–70, 67–69, 1854, 96, 72–77, 1898, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 368, 101–102, 1895, 104, 1896, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854, 96, 72–77, 1898, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1895, 67–70, 67–69, 1854, 96, 72–77, 1898, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 368, 1879–1885, 45, 47, 50, 52, 61–63, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854, 96, 72–77, 1897, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 1879–1885, 67–70, 67–69, 1854, 96, 72–77, 1898, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1642, 1153–1154, 1178, 1899–1905
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1642, 1906
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1642, 47–48, 52–53, 50–51, 1136–1141, 1144, 45, 1699–1701, 1907
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1642, 43–44, 1154–1155, 1908–1913
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1642, 47–48, 52–53, 50–51, 1136–1141, 1144, 45, 43–44, 1699–1701, 1914–1916, 1907, 1917–1919, 1913
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1136–1139, 45, 43–44, 1920–1921, 1699–1701, 1914–1916, 1922–1923, 1923–1925, 1917–1919, 1913, 1926–1927, 87, 1928–1929, 1779–1783
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1154–1155, 1908
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1164, 821, 1154–1155, 43–44, 1930, 1144, 1931, 1641, 1932–1935, 1779–1783
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1164, 43–44, 368, 55, 1936–1937, 826, 829, 872, 827, 1938–1939, 821, 46, 48, 53, 1842–1845, 1940, 1890, 66, 64, 1849, 1891–1892, 492, 1941–1951, 26, 1952–1957, 88–90, 1869, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1642, 1154–1155, 1908
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1642, 1958, 47–48, 1959–1965, 1144, 1966–1970
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1642, 1958, 47–48, 1959, 1966–1967
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 368, 101–102, 1895, 104, 1896, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 6, 71–77, 1987, 79, 1988, 81, 1989–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 368, 123, 101–102, 1894, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 6, 96, 72–77, 2000, 79, 1988, 81, 1989–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1895, 104, 1896, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 6, 71–77, 1987, 79, 1988, 81, 1989, 1991–1992, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 368, 123, 101–102, 1894, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 6, 96, 72–77, 2000, 79, 1988, 81, 1989, 1991–1992, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1895, 104, 1896, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 6, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1987, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 368, 123, 101–102, 1894, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 6, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 2000, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 368, 2024, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 6, 2025–2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 71–77, 1987, 79, 1988, 81, 1989, 1991–1992, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 368, 2024, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 6, 2025–2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 96, 72–77, 2000, 79, 1988, 81, 1989, 1991–1992, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 368, 2024, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 2034–2035, 2025–2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2036–2037, 71–77, 1987, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 368, 2024, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2034–2035, 2025–2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2030, 591, 2031, 593–595, 2032–2033, 2036–2037, 96, 72–77, 2000, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 492, 1950, 2045, 1942, 2046–2048, 1951, 26, 1952, 2049
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 121, 1454, 26, 1455
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 121, 1454, 26, 1455
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 121, 1454, 26, 1455
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1144, 1534, 2050–2052
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 968, 920, 45, 969, 47–48, 53, 1163, 1156, 1164, 821, 1265, 368, 1266, 55, 1936–1937, 826, 829, 872, 827, 1938–1939, 1842–1845, 1940, 1890, 66, 1849, 1891, 2053, 1640–1642, 1155, 1652, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054–2055, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 968, 920, 45, 969, 47–48, 53, 1163, 1156, 1164, 821, 1265, 368, 1266, 55, 1936–1937, 826, 829, 872, 827, 1938–1939, 1842–1845, 1940, 1890, 66, 1849, 1891, 2053, 1793, 1797, 2056, 1052, 2057–2059, 1640–1641, 1155, 2060, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054–2055, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 2061–2062
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 920, 47–48, 53, 821, 368, 55, 1936–1937, 826, 829, 872, 827, 1938–1939, 1842–1845, 1940, 1890, 66, 1158, 1849, 1891, 2053, 2063–2067, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806, 2068, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1831, 2069, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 2070, 1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 2070, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 968, 920, 45, 969, 47–48, 52–53, 50–51, 1136–1139, 1163, 1156, 1164, 821, 1265, 1920–1921, 1266, 62–63, 2071, 1922–1923, 2072, 1923, 2073–2077, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 920, 1052, 1057, 54, 1712, 233, 1713–1714, 1053, 2078, 1718, 1715–1716
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 861, 785–808, 810–813, 863–864, 814, 2117–2122, 1978–1979, 2123–2124, 2004–2010, 2125–2127, 101–102, 1877, 104, 2128–2159
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2117–2122, 2125, 101–102, 1877, 104, 2128–2158, 2160
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2117–2122, 2125, 123, 101–102, 1894, 2129–2158, 2161
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2117–2122, 2125, 101–102, 1895, 104, 2162, 2129–2158, 2163
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2117–2122, 2125, 2129–2146, 2164, 2147, 2165, 2149–2155, 2166, 2157–2158, 2167–2168
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2118, 2121, 2169–2172, 2004–2005, 2173, 2007–2009, 2174–2177, 2129–2133, 2178, 2135–2137, 2179–2181, 2141–2142, 2144, 2182–2184, 2152, 2185–2188
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 2119, 2118, 2122, 2121, 2169–2172, 2004–2005, 2173, 2007–2009, 2174–2177, 101–102, 1877, 104, 2128–2133, 2189, 2135–2137, 2190–2192, 2141–2142, 2145, 2144, 2182, 2193–2195, 2153, 2152, 2185, 2196–2199
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 2119, 2118, 2122, 2121, 2169–2172, 2004–2005, 2173, 2007–2009, 2174–2177, 123, 101–102, 1894, 2129–2133, 2189, 2135–2137, 2190–2192, 2141–2142, 2145, 2144, 2182, 2193–2195, 2153, 2152, 2185, 2196–2198, 2200
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 2119, 2118, 2122, 2121, 2169–2172, 2004–2005, 2173, 2007–2009, 2174–2177, 101–102, 1895, 104, 2162, 2129–2133, 2189, 2135–2137, 2190–2192, 2141–2142, 2145, 2144, 2182, 2193–2195, 2153, 2152, 2185, 2196–2198, 2201
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 2119, 2118, 2122, 2121, 1978–1979, 2123–2124, 2004–2010, 2125–2127, 2129–2133, 2189, 2135–2137, 2202–2204, 2141–2142, 2145, 2144, 2146, 2164, 2205–2207, 2153, 2152, 2154, 2208–2212
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 368, 862, 2079–2096, 2213–2214, 2099–2105, 2215–2216, 826, 829, 2217, 827, 2218, 830–831, 53, 832–836, 2219–2220, 840–842, 844–845, 2221–2225, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 2119, 2118, 2122, 2121, 1978–1979, 2123–2124, 2004–2010, 2125–2127, 2129–2133, 2189, 2135–2137, 2202–2204, 2141–2142, 2145, 2144, 2146, 2164, 2205–2207, 2153, 2152, 2154, 2208–2212
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2118, 2121, 2129–2133, 2226, 2135–2137, 2227–2229, 2141–2142, 2144, 2164, 2230, 2152, 2231–2233
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2118, 2121, 1978–1979, 2123–2124, 2004–2010, 2125–2127, 2129–2133, 2234, 2135–2137, 2235–2237, 2141–2142, 2146, 2144, 2238–2239, 2154, 2152, 2240–2243
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 344, 321, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 762, 764, 872, 144, 873, 765, 243, 232, 766, 193, 767–769, 2244, 876, 190, 260, 189, 2245, 773, 877–879, 2246–2247, 6, 79, 216, 81, 224, 780
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1792–1793, 47–48, 1164, 821, 1794–1797, 1641, 1144, 2248–2250, 1052, 2058, 2251–2252, 1779–1783, 1779–1783, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 2253, 2062
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1164, 821, 1154–1155, 1908, 2254–2255
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1164, 2256, 1915–1916, 1642, 2257–2259
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 368, 206, 255–256, 1976, 258, 1977–1986, 43–44, 47, 1164, 55, 1936–1937, 826, 829, 872, 827, 1938–1939, 821, 46, 48, 53, 1842–1845, 1940, 1890, 66, 64, 1849, 1891–1892, 2260–2262, 77, 2263, 79, 216, 81, 1990, 224, 2264, 226, 2265, 87–88, 2266, 90, 2267, 88, 2266, 92–93, 2267, 88, 2266, 2268
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 368, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 43–44, 47, 1164, 55, 1936–1937, 826, 829, 872, 827, 1938–1939, 821, 46, 48, 53, 1842–1845, 1940, 1890, 66, 64, 1849, 1891–1892, 2260–2262, 77, 2263, 79, 216, 81, 224, 226, 2265, 87–88, 2266, 90, 2267, 88, 2266, 92–93, 2267, 88, 2266, 2268
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 239, 2277, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 1866, 74–77, 2278, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 1866, 74–77, 2278, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2280–2281, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 239, 2282, 241, 2283–2285, 242, 2286–2289, 1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 239, 2277, 241, 2283–2285, 242, 2286–2288, 2290, 1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 368, 2291–2292, 1881–1883, 2293, 1885, 2294–2307, 102, 206, 255–256, 1976, 258, 1977–1986, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1855–1859, 2308, 1861–1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859, 2308, 1861–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 206, 255–256, 1976, 258, 1977–1986, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 255–256, 1976, 258, 1977–1986, 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1877, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 255–256, 1976, 258, 1977–1986, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 255–256, 1976, 258, 1977–1986, 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 1879–1885, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 206, 255–256, 1976, 258, 1977–1986, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 96, 72–77, 1898, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 255–256, 1976, 258, 1977–1986, 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1877, 96, 72–77, 1898, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 255–256, 1976, 258, 1977–1986, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 96, 72–77, 1898, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 255–256, 1976, 258, 1977–1986, 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 1879–1885, 96, 72–77, 1898, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 368, 101–102, 206, 255–256, 1976, 258, 1977–1986, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854–1866, 74–77, 1867–1868, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 255–256, 1976, 258, 1977–1986, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854–1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1855–1866, 74–77, 1867, 1874, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 71–77, 1893, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 71–77, 1893, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 96, 72–77, 1898, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 96, 72–77, 1898, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1893, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1877, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1893, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 1872–1873, 6, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1893, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 1879–1885, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1893, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1898, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 101–102, 1877, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1898, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1898, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2001, 208–209, 2002, 1978–1979, 2016, 1981, 2017, 2012–2013, 1982, 2014–2015, 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 1879–1885, 213–218, 88, 2018, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1898, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 368, 101–102, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1853, 6, 67–70, 67–69, 1854–1866, 74–77, 1867–1868, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 67–70, 67–69, 1854–1866, 74–77, 1867, 1874, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 255–258, 2001, 1977–1979, 2003–2010, 2309, 1982, 2310–2312, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 255–258, 2001, 1977–1979, 2003, 2313, 2309, 1982, 2310–2312, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1713, 2314, 206, 255–256, 2315, 258, 2001, 1977–1979, 2124, 2004–2010, 2309, 1982, 2316, 2311–2312, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 2001, 208–210, 1977–1979, 2124, 2317–2319, 2309, 1982, 2320, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 2001, 208–209, 2002, 1978–1979, 2003, 2313, 2011–2013, 1982, 2014–2015, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 2001, 208–209, 2002, 1978–1979, 2124, 2004–2010, 2017, 2012–2013, 1982, 2014–2015, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 206, 2001, 208–209, 2002, 1978–1979, 2124, 2317, 2017, 2012–2013, 1982, 2014–2015, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1866, 74–77, 1867, 1874, 79, 2019, 81, 2020, 1995, 2021–2022, 1998, 2023, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 368, 206, 255–256, 1976, 258, 1977–1986, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 48, 53, 1846–1848, 66, 1850, 1872–1873, 49, 2321–2322, 71–73, 2260–2262, 77, 2323, 79, 216, 81, 1990, 224, 2264, 226, 2265, 87–88, 2266, 90, 2267, 88, 2266, 92–93, 2267, 88, 2266, 2268
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 368, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 48, 53, 1846–1848, 66, 1850, 1872–1873, 49, 2321–2322, 71–73, 2260–2262, 77, 2324, 79, 216, 81, 224, 226, 2265, 87–88, 2266, 90, 2267, 88, 2266, 92–93, 2267, 88, 2266, 2268
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 368, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 47, 2325, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 48, 53, 1846–1848, 66, 1850, 1872–1873, 96, 72–73, 2260–2262, 77, 2324, 79, 216, 81, 224, 226, 2265, 87–88, 2266, 90, 2267, 88, 2266, 92–93, 2267, 88, 2266, 2268
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 101–102, 1877, 104, 1878, 49, 57, 2322, 2326–2329, 2329–2332, 2329–2331, 2333, 71–73, 2334–2336, 77, 2337, 79, 216, 81, 1990, 224, 2264, 226, 2338–2341, 87–88, 2342, 90, 2343, 88, 2342, 92–93, 2343, 88, 2342, 2344–2345
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 101–102, 1895, 104, 1896, 49, 57, 2322, 2326–2329, 2329–2332, 2329–2331, 2333, 71–73, 2334–2336, 77, 2337, 79, 216, 81, 1990, 224, 2264, 226, 2338–2341, 87–88, 2342, 90, 2343, 88, 2342, 92–93, 2343, 88, 2342, 2344–2345
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 2346–2352, 49, 57, 2322, 2326–2329, 2329–2332, 2329–2331, 2333, 71–73, 2334–2336, 77, 2337, 79, 216, 81, 1990, 224, 2264, 226, 2338–2341, 87–88, 2342, 90, 2343, 88, 2342, 92–93, 2343, 88, 2342, 2344–2345
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 101–102, 1877, 104, 1878, 2325–2329, 2329–2332, 2329–2331, 2333, 96, 72–73, 2334–2336, 77, 2337, 79, 216, 81, 1990, 224, 2264, 226, 2338–2341, 87–88, 2342, 90, 2343, 88, 2342, 92–93, 2343, 88, 2342, 2344–2345
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 2346–2352, 2325–2329, 2329–2332, 2329–2331, 2333, 96, 72–73, 2334–2336, 77, 2337, 79, 216, 81, 1990, 224, 2264, 226, 2338–2341, 87–88, 2342, 90, 2343, 88, 2342, 92–93, 2343, 88, 2342, 2344–2345
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 48, 53, 1846–1848, 66, 1850, 1872–1873, 49, 2321–2322, 2353–2354, 2328, 2036, 2036, 2330–2332, 2036, 2330–2331, 2333, 71–73, 2355–2357, 77, 2358, 79, 216, 81, 1990, 224, 2264, 226, 2338, 2359–2361, 87–88, 2362, 90, 2363, 88, 2362, 92–93, 2363, 88, 2362, 2364–2365
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 48, 53, 1846–1848, 66, 1850, 1872–1873, 101–102, 1895, 104, 1896, 49, 2321–2322, 2366–2368, 2328, 2369, 2369, 2330–2332, 2369, 2330–2331, 2333, 71–73, 2370–2372, 77, 2373, 79, 216, 81, 1990, 224, 2264, 226, 2338, 2374–2376, 87–88, 2377, 90, 2378, 88, 2377, 92–93, 2378, 88, 2377, 2379–2380
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 368, 47, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 48, 53, 1846–1848, 66, 1850, 1872–1873, 2346–2352, 49, 2321–2322, 2366–2368, 2328, 2369, 2369, 2330–2332, 2369, 2330–2331, 2333, 71–73, 2370–2372, 77, 2373, 79, 216, 81, 1990, 224, 2264, 226, 2338, 2374–2376, 87–88, 2377, 90, 2378, 88, 2377, 92–93, 2378, 88, 2377, 2379–2380
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 861, 785–808, 810–813, 863–864, 814, 101–102, 1877, 104, 2128–2133, 2381, 2135–2137, 2382, 2203, 2383, 2141–2145, 2384–2386, 2151–2153, 2387–2390
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 861, 785–808, 810–813, 863–864, 814, 123, 101–102, 1894, 2129–2133, 2381, 2135–2137, 2382, 2203, 2383, 2141–2145, 2384–2386, 2151–2153, 2387–2389, 2391
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 861, 785–808, 810–813, 863–864, 814, 101–102, 1895, 104, 2392, 2129–2133, 2381, 2135–2137, 2382, 2203, 2383, 2141–2145, 2384–2386, 2151–2153, 2387–2389, 2393
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 2117–2118, 2123, 2120–2121, 1977–1980, 2394–2395, 2126–2127, 2129–2133, 2396, 2135–2137, 2397, 2203, 2398, 2141–2144, 2146, 2399–2401, 2151–2152, 2154, 2402–2405
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 2117–2118, 2123, 2120–2121, 1978–1979, 2124, 2004–2010, 2125–2127, 2129–2133, 2396, 2135–2137, 2397, 2203, 2398, 2141–2144, 2146, 2399–2401, 2151–2152, 2154, 2402–2404, 2406
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2119, 2118, 2122, 2121, 2125, 101–102, 1877, 104, 2128–2133, 2189, 2135–2137, 2202–2204, 2141–2142, 2145, 2144, 2146, 2205, 2407, 2207, 2153, 2152, 2154, 2208, 2408, 2210, 2409
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 368, 862, 2079–2096, 2213–2214, 2099–2105, 2215–2216, 826, 829, 2217, 827, 2218, 830–831, 53, 832–836, 2219–2220, 840–842, 844–845, 2221–2225, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2119, 2118, 2122, 2121, 2125, 101–102, 1877, 104, 2128–2133, 2189, 2135–2137, 2202–2204, 2141–2142, 2145, 2144, 2146, 2205, 2407, 2207, 2153, 2152, 2154, 2208, 2408, 2210, 2409
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2119, 2118, 2122, 2121, 2125, 123, 101–102, 1894, 2129–2133, 2189, 2135–2137, 2202–2204, 2141–2142, 2145, 2144, 2146, 2205, 2407, 2207, 2153, 2152, 2154, 2208, 2408, 2210, 2410
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1836–1837, 47, 52, 50, 1164, 1838–1840, 2113–2116, 1978–1979, 2123–2124, 2004–2010, 2126–2127, 2119, 2118, 2122, 2121, 2125, 101–102, 1895, 104, 2392, 2129–2133, 2189, 2135–2137, 2202–2204, 2141–2142, 2145, 2144, 2146, 2205, 2407, 2207, 2153, 2152, 2154, 2208, 2408, 2210, 2411
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1978–1979, 2123, 2003–2010, 2412, 2126–2127, 2118, 2121, 2129–2133, 2234, 2135–2137, 2235–2237, 2141–2142, 2146, 2144, 2238, 2413, 2154, 2152, 2240, 2414–2415
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1978–1979, 2123–2124, 2004–2010, 2125–2127, 2118, 2121, 2129–2133, 2234, 2135–2137, 2235–2237, 2141–2142, 2146, 2144, 2238, 2413, 2154, 2152, 2240, 2414, 2416
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 1978–1979, 2123–2124, 2004–2010, 2125–2127, 2118, 2121, 2129–2133, 2234, 2135–2137, 2235–2237, 2141–2142, 2146, 2144, 2238–2239, 2154, 2152, 2240–2242, 2417
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 368, 785–808, 810–816, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–848, 2418–2419, 2129–2133, 2420, 2135–2137, 2421, 2236, 2422, 2141–2144, 2423–2424, 2151–2152, 2425–2428
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 368, 785–797, 2117, 798–808, 810–814, 2120, 815–816, 2079–2107, 826–827, 2108, 829–831, 53, 2118, 832–836, 2109–2110, 839–842, 844–848, 2121, 2418–2419, 2129–2133, 2420, 2135–2137, 2421, 2236, 2422, 2141–2144, 2429–2430, 2151–2152, 2425–2427, 2431
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 368, 785–808, 810–816, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–848, 2418–2419, 2129–2133, 2420, 2135–2137, 2421, 2236, 2422, 2141–2144, 2423–2424, 2151–2152, 2425–2427, 2432
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 368, 785–797, 2117, 798–808, 810–814, 2120, 815–816, 2079–2107, 826–827, 2108, 829–831, 53, 2118, 832–836, 2109–2110, 839–842, 844–848, 2121, 2418–2419, 2129–2133, 2420, 2135–2137, 2421, 2236, 2422, 2141–2144, 2429–2430, 2151–2152, 2425–2427, 2433
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 368, 785–808, 810–816, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–848, 2418–2419, 2129–2133, 2420, 2135–2137, 2421, 2236, 2422, 2141–2144, 2423, 2434, 2151–2152, 2425, 2435–2436
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 368, 785–797, 2117, 798–808, 810–814, 2120, 815–816, 2079–2107, 826–827, 2108, 829–831, 53, 2118, 832–836, 2109–2110, 839–842, 844–848, 2121, 2418–2419, 2129–2133, 2420, 2135–2137, 2421, 2236, 2422, 2141–2144, 2429, 2437, 2151–2152, 2425, 2435, 2438
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 245, 773–776, 1750–1751, 2129–2133, 2439, 2135–2137, 2440, 2228, 2441, 2141–2142, 2442–2446
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 344, 321, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 2447, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 245, 773–776, 180, 1750–1751, 2129–2133, 2439, 2135–2137, 2440, 2228, 2441, 2141–2142, 2442, 2448, 2444–2445, 2449
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 2447, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 245, 773–776, 180, 1750–1751, 2129–2133, 2439, 2135–2137, 2440, 2228, 2441, 2141–2142, 2442, 2448, 2444, 2450–2452
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 368, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 762, 764, 872, 144, 873, 765, 243, 232, 2447, 766, 193, 767–769, 2244, 876, 190, 260, 189, 245, 773, 877–879, 180, 2246–2247, 2129–2133, 2439, 2135–2137, 2440, 2228, 2441, 2141–2142, 2442, 2448, 2444, 2450–2451, 2453
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 762, 144, 1748, 764–765, 243, 232, 766, 193, 767–769, 1749, 875, 772, 190, 260, 189, 245, 773–776, 1750–1751, 2129–2133, 2439, 2135–2137, 2440, 2228, 2441, 2141–2142, 2442–2444, 2450–2451, 2454
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2455–2460
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2455–2456, 2459, 2457–2458, 2461
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2455–2456, 2462, 2459, 2457–2458, 2463–2464
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2455–2459, 2465, 2464, 2466
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2455–2456, 2464, 2467–2469
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2455–2456, 2464, 2467–2468
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2455–2456, 2458, 367, 2470, 1332, 2471, 2459, 2472–2482
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2455–2456, 2459, 2458, 367, 2470, 1332, 2471–2481, 2483
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2455, 2467–2468
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2484–2489
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2490–2492, 2484–2486, 2493–2495
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2484–2486, 2493–2495
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2455–2458, 2464, 2496
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2455–2456, 2366, 2464, 2467–2468, 2497–2498
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 367, 2459, 2499–2500
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2455, 2467–2468
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2455, 2467–2468, 2501–2502
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2455, 26, 367, 2459, 2472, 2503, 321, 43–44, 2504, 54–55, 2505–2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2455, 26, 367, 2459, 2472, 2503, 321, 43–44, 2504, 54–55, 2505–2516, 2524, 2518–2522, 2525, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2455, 26, 367, 2459, 2472, 2503, 321, 43–44, 2504, 54–55, 2505–2511, 2526–2529, 2513, 2515, 2530–2531, 2518–2520, 2532–2533, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2455, 26, 367, 2459, 2472, 2503, 321, 43–44, 2504, 54–55, 2505–2511, 2526–2529, 2513, 2515, 2530, 2534, 2518–2520, 2532–2533, 2535, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2455, 26, 2503, 321, 43–44, 243, 54–55, 2470, 1332, 2472, 2505, 2536–2537, 2508–2509, 2538–2543, 2520, 2544–2545, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2455, 26, 367, 2459, 2503, 321, 43–44, 243, 54–55, 2470, 2505, 2536–2537, 2508–2509, 2538–2542, 2517, 2546, 2520, 2544, 2547, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2455, 26, 367, 2471, 2503, 321, 43–44, 243, 54–55, 2470, 2505, 2536–2537, 2508–2509, 2538–2542, 2499, 2546, 2548, 2520, 2544, 2549, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2455, 26, 367, 2503, 321, 43–44, 243, 54–55, 2505, 2536–2537, 2508–2509, 2538–2542, 2517, 2550, 2520, 2544, 2551–2552, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2455, 26, 367, 2471, 2503, 321, 43–44, 243, 54–55, 2470, 2505, 2536–2537, 2508–2509, 2538–2539, 189, 2553–2555, 2541, 2531, 2546, 2520, 2544, 2556, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2455, 26, 367, 2471, 2503, 321, 43–44, 243, 54–55, 2470, 2505, 2536–2537, 2508–2509, 2538–2539, 189, 2553–2555, 2541, 2557, 2546, 2548, 2520, 2544, 2556, 2523
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2455, 26, 367, 2459, 2472, 2503, 321, 43–44, 2504, 54–55, 2505–2515, 2558, 2477, 2520, 2559, 2517–2519, 2560–2561, 2523
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 2117, 2120, 2118, 2121, 2562–2563, 1978–1979, 2564–2568, 2127, 2569–2572, 2124, 2006, 2573–2576, 2129–2132, 2577–2578, 2135–2137, 2579–2581, 2141–2144, 2146, 2399, 2582, 2401, 2151–2152, 2583–2588
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 861, 785–808, 810–813, 863–864, 814, 2117, 2120, 2118, 2121, 2562, 2589, 1978–1979, 2564, 2590–2592, 2566–2567, 2593, 2014, 2594, 2570–2572, 2124, 2006, 2573–2576, 2129–2132, 2595, 2578, 2135–2137, 2596, 2580, 2597, 2141–2144, 2146, 2598–2600, 2151–2152, 2583, 2601–2605
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2606, 2129–2132, 2607–2608, 2135–2137, 2609–2611, 2141–2142, 2144, 2612–2614, 2152, 2615–2618
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2118, 2121, 2619, 2129–2132, 2620–2621, 2135–2137, 2622, 2610, 2623, 2141–2142, 2144, 2612, 2624–2625, 2152, 2615, 2626–2628
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 368, 862, 2079–2096, 2213–2214, 2099–2105, 2215–2216, 826, 829, 2217, 827, 2218, 830–831, 53, 832–836, 2219–2220, 840–842, 844–845, 2221–2225, 2118, 2121, 2619, 2129–2132, 2620–2621, 2135–2137, 2622, 2610, 2623, 2141–2142, 2144, 2612, 2624–2625, 2152, 2615, 2626–2628
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2629–2631, 2001, 2563, 1978–1979, 2632, 2567, 2633, 2570–2572, 2124, 2006, 2573–2576, 2129–2132, 2577, 2634, 2135–2137, 2635–2637, 2141–2142, 2144, 2146, 2638–2639, 2152, 2583, 2640–2642
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2629, 2643, 2001, 2589, 1978–1979, 2644, 2567, 2645, 2570–2572, 2124, 2006, 2573–2576, 2129–2132, 2595, 2634, 2135–2137, 2646, 2636, 2647, 2141–2142, 2144, 2146, 2648–2649, 2152, 2583, 2650–2652
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2118, 2121, 2562–2563, 1978–1979, 2564–2568, 2127, 2569–2572, 2124, 2006, 2573–2576, 2129–2132, 2577, 2634, 2135–2137, 2635–2637, 2141–2142, 2144, 2146, 2239, 2238, 2152, 2583, 2653–2654, 2641, 2655
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 368, 862, 2079–2107, 826–827, 2108, 829–831, 53, 832–836, 2109–2110, 839–842, 844–847, 2111–2112, 848, 2118, 2121, 2562, 2589, 1978–1979, 2564, 2590–2592, 2566–2567, 2593, 2014, 2594, 2570–2572, 2124, 2006, 2573–2576, 2129–2132, 2595, 2634, 2135–2137, 2646, 2636, 2647, 2141–2142, 2144, 2146, 2656–2657, 2152, 2583, 2658–2659, 2651, 2660
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 101–102, 1895, 104, 1896, 49, 57, 2662, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 1879–1885, 49, 57, 2662, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 101–102, 1895, 104, 1896, 2662, 2037, 96, 72–77, 2000, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 1879–1885, 2662, 2037, 96, 72–77, 2000, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 1879–1885, 49, 57, 2662, 2670, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 101–102, 1895, 104, 1896, 49, 57, 2671, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 1879–1885, 49, 57, 2671, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 101–102, 1895, 104, 1896, 2671, 2037, 96, 72–77, 2000, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 1879–1885, 2671, 2037, 96, 72–77, 2000, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 1879–1885, 49, 57, 2671, 2670, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1879–1885, 49, 57, 2671, 2037, 71–77, 1987, 79, 2038, 81, 1990, 2039, 2672, 2041–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2366, 2673–2676, 2368, 2677–2690
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1332, 2691–2706, 2689–2690
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 101–102, 1877, 104, 1878, 49, 57, 2034–2037, 71–77, 1987, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 101–102, 1895, 104, 1896, 49, 57, 2034–2037, 71–77, 1987, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 123, 101–102, 1894, 2034–2037, 96, 72–77, 2000, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 1879–1885, 2034–2037, 96, 72–77, 2000, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2707, 2035, 2708–2709, 1866, 74–77, 1867, 1874, 79, 2710, 81, 1990, 2711–2715, 1998, 2716, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2034–2037, 1866, 74–77, 1867, 1874, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2717–2718, 2036–2037, 1866, 74–77, 1867, 1874, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2719–2720, 2036–2037, 1866, 74–77, 1867, 1874, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2717, 2721, 2036–2037, 1866, 74–77, 1867, 1874, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2719, 2722, 2036–2037, 1866, 74–77, 1867, 1874, 79, 2038, 81, 1990, 2039–2043, 1998, 2044, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 2366, 2723, 2035, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 2369, 2688, 1866, 74–77, 1867, 1874, 79, 2724, 81, 1990, 2725–2729, 1998, 2730, 87–91, 88–90, 1869, 1859–1865, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 49, 57, 101–102, 1877, 104, 1878, 2034–2035, 6, 2036–2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664, 2731–2732, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 49, 57, 101–102, 1895, 104, 1896, 2034–2035, 6, 2036–2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664, 2731–2732, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 123, 101–102, 1894, 2034–2035, 6, 2036–2037, 96, 72–77, 2000, 79, 2663, 81, 1989–1990, 2664, 2731–2732, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 1879–1885, 2034–2035, 6, 2036–2037, 96, 72–77, 2000, 79, 2663, 81, 1989–1990, 2664, 2731–2732, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 49, 57, 1879–1885, 2034–2035, 2670, 6, 2036–2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664, 2731–2732, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 1866, 74–77, 1867, 2735, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 368, 101–102, 1877, 104, 1878, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 368, 101–102, 1877, 104, 1878, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–256, 1976, 258, 1977–1986, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 1836–1837, 1164, 45, 47, 50, 52, 61–63, 1838–1840, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 1866, 74–77, 1867, 2735, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–90, 94, 94, 1870–1871, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255, 2269–2271, 2002, 1978–1979, 2016, 1981–1983, 2272–2276, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–258, 2001, 1977–1979, 2003–2010, 2309, 1982, 2310–2312, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 368, 101–102, 1877, 104, 1878, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 255–258, 2001, 1977–1979, 2003–2010, 2309, 1982, 2310–2312, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 1713, 2314, 206, 255–256, 2315, 258, 2001, 1977–1979, 2124, 2004–2010, 2309, 1982, 2316, 2311–2312, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989–1991, 2736, 1993–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 368, 101–102, 1877, 104, 1878, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2003–2013, 1982, 2014–2015, 49, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1845, 57, 1846–1848, 66, 64, 1849–1851, 2733–2734, 6, 71–77, 2737, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 368, 1879–1885, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 814, 863–864, 817–819, 206, 2001, 208–209, 2002, 1978–1979, 2124, 2004–2010, 2017, 2012–2013, 1982, 2014–2015, 45, 47, 50, 52, 61–63, 862, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 2733–2734, 6, 96, 72–77, 2738, 79, 1988, 81, 1989, 1991, 2736, 1994–1999, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2739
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 49, 57, 101–102, 1877, 104, 1878, 2740, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 49, 57, 123, 101–102, 1894, 2740, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 49, 57, 101–102, 1895, 104, 1896, 2740, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 861, 785–797, 1971, 799, 1972–1974, 803–812, 1975, 2661, 863–864, 817–819, 6, 49, 57, 1879–1885, 2740, 2037, 71–77, 1987, 79, 2663, 81, 1989–1990, 2664–2666, 1994, 2041, 2667–2668, 1998, 2669, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 49, 57, 101–102, 1877, 104, 1878, 2740, 2037, 71–77, 1987, 79, 2038, 81, 1990, 2039, 2672, 2041–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 49, 57, 123, 101–102, 1894, 2740, 2037, 71–77, 1987, 79, 2038, 81, 1990, 2039, 2672, 2041–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 49, 57, 101–102, 1895, 104, 1896, 2740, 2037, 71–77, 1987, 79, 2038, 81, 1990, 2039, 2672, 2041–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 368, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 1743–1744, 401–404, 570–571, 1745–1747, 826–827, 1841, 829, 821, 46, 48, 53, 1842–1848, 66, 64, 1849–1851, 1872–1873, 6, 49, 57, 1879–1885, 2740, 2037, 71–77, 1987, 79, 2038, 81, 1990, 2039, 2672, 2041–2043, 1998, 2044, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 861, 795–797, 2741, 2366, 2742, 49, 47, 50, 52, 48, 51, 53, 821, 55, 2743–2745, 2688, 71–77, 2746, 79, 2747, 81, 1989–1990, 2748–2750, 1994, 2727, 2751–2752, 1998, 2753–2757, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2366, 2742, 49, 47, 50, 52, 48, 51, 53, 821, 55, 2743, 2758–2759, 2688, 71–77, 2746, 79, 2724, 81, 1990, 2725, 2760, 2727–2729, 1998, 2730, 2754–2757, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2366, 2742, 2761–2762, 2368, 2677–2678, 2763–2764, 2369, 2369, 2688–2690
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 2245, 773, 877–886, 6, 79, 216, 81, 224, 780
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 368, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 762, 764, 872, 144, 873, 765, 243, 232, 766, 193, 767–769, 2244, 876, 190, 260, 189, 2245, 773, 877–879, 2246–2247, 6, 79, 216, 81, 224, 780
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 368, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 762, 764, 872, 144, 873, 765, 243, 232, 766, 193, 767–769, 2244, 876, 190, 260, 189, 244–245, 773, 877–879, 2246–2247, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779–782
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 368, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 762, 764, 872, 144, 873, 765, 243, 232, 766, 193, 767–769, 2244, 876, 190, 260, 189, 244–245, 773, 877–879, 2246–2247, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888, 859–860
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 368, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 762, 872, 144, 873, 764–765, 243, 232, 766, 193, 767–769, 874–876, 190, 260, 189, 244–245, 773, 877–886, 248–250, 6, 79, 216, 81, 223–224, 779, 887–888, 859–860
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 239, 2277, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2280–2281, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 206, 255–258, 2001, 1977–1979, 2003–2010, 2309, 1982, 2310–2312, 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1713, 2314, 206, 255–256, 2315, 258, 2001, 1977–1979, 2124, 2004–2010, 2309, 1982, 2316, 2311–2312, 368, 49, 45, 47, 50, 52, 61–63, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 821, 46, 48, 53, 1842–1845, 57, 1889–1890, 66, 64, 1849, 1891–1892, 1756–1757, 6, 71–77, 1893, 79, 2019, 81, 1990, 2020, 2279, 1995, 2021–2022, 1998, 2023, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 368, 968, 920, 45, 969, 47–48, 52–53, 50–51, 1136–1139, 1920–1921, 1163, 1156, 1164, 821, 1265–1266, 62–63, 2071, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 1842–1845, 1889–1890, 66, 1849, 1891, 2053, 1756–1757, 1778, 1923, 2072, 1923, 2765, 2074–2077, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054–2055, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 368, 968, 920, 45, 969, 47–48, 53, 1163, 1156, 1164, 821, 1265–1266, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 1842–1845, 1889–1890, 66, 1849, 1891, 2053, 1756–1757, 1640–1642, 1155, 1652, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054–2055, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 368, 968, 920, 45, 969, 47–48, 53, 1163, 1156, 1164, 821, 1265–1266, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 826, 872, 827, 1888, 829, 1842–1845, 2766, 1847, 1890, 66, 1849, 1891, 2053, 2767–2768, 882–885, 2769, 1640–1642, 1155, 1652, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054, 2770, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 368, 920, 47–48, 53, 821, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 1842–1845, 1889–1890, 66, 1158, 1849, 1891, 2053, 1756–1757, 2063–2067, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806, 2068, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1831, 2069, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 2070, 1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 2070, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 368, 968, 920, 45, 969, 47–48, 53, 1163, 1156, 1164, 821, 1265–1266, 55, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 570–571, 1745, 871, 1754, 826, 829, 872, 827, 1888, 1842–1845, 1889–1890, 66, 1849, 1891, 2053, 1756–1757, 1793, 1797, 2056, 1052, 2057–2059, 1640–1641, 1155, 2060, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054–2055, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 2061–2062
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 368, 968, 920, 45, 969, 47–48, 53, 1163, 1156, 1164, 821, 1265–1266, 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 826, 872, 827, 1888, 829, 1842–1845, 2766, 1847, 1890, 66, 1849, 1891, 2053, 2767–2768, 882–885, 2769, 1793, 1797, 2056, 1052, 2057–2059, 1640–1641, 1155, 2060, 1644, 1653, 1171, 1654–1655, 1085, 1656, 1648, 1657, 1650–1651, 1658–1659, 1654–1655, 2054, 2770, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1806–1807, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1808–1813, 1809, 1814, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1821, 326, 340, 1816–1817, 1822, 1811–1813, 1809, 1814, 1823, 462–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 468, 1815–1817, 1824–1825, 1818–1821, 326, 340, 1816–1817, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1826, 461, 468–471, 296, 472–473, 326, 474–480, 478–479, 481, 326, 340, 482, 1827–1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834–1835, 1833, 486–488, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1833, 486–488, 1827–1831, 1834, 1768–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773, 1835, 1833, 486–488, 2061–2062
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 382–385, 324, 386–390, 361, 391–392, 867, 393, 868, 394–395, 869–870, 401–404, 871, 827, 1755, 2767–2768, 882–885, 2769, 1758–1762, 2771–2772, 1765–1769, 1768, 1770, 1768, 1771, 1768, 1772, 1768, 1773
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 207, 2773–2775
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2776, 2773
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2777–2778, 232–233, 2779–2793, 1804
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2794–2797, 232, 2798, 259, 2799–2800, 2785, 2801–2810, 1804
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2811–2813, 2257–2258, 2814–2818, 1804
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2794–2795, 2819–2821, 2257–2258, 2814–2816, 2822–2823, 1804
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2794–2795, 2819–2821, 2257–2258, 2814–2816, 2822–2828
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2829–2831, 2807–2808, 2814–2816, 2832, 2818, 2793, 1804
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2829–2831, 2807–2808, 2814–2816, 2832, 2818, 2824, 2833–2834, 2825–2826, 2835, 2793, 2836, 2828
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2794–2795, 2819–2820, 2837, 2807–2808, 2814–2816, 2838, 2823, 1804
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2794–2795, 2819–2820, 2837, 2807–2808, 2814–2816, 2838, 2823–2826, 2839, 2828, 2840–2842
* `Refine.StarkVerifier.FixedSource.count` — 968, 921–922, 1033, 977, 2843–2846
* `Refine.StarkVerifier.FixedSource.pairs` — 968, 921–922, 1033, 977, 2847, 1124, 2844, 2848–2849
* `Refine.StarkVerifier.FixedSource.rows` — 968, 921–922, 1033, 977, 920, 969, 1178, 2850, 1465, 2851, 1111, 2785, 2844, 2852–2857
* `Refine.StarkVerifier.FixedSource.transfer` — 968, 921–922, 1033, 977, 2858–2859, 2844, 2860–2861
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 920, 1052, 1057, 1053, 2078
* `WireBridge.FixedChild.pinned_of_domain` — 920, 1052, 1057, 1178, 1053, 2078, 2862–2863
* `WireBridge.FixedChild.pinned_of_log23` — 920, 1052, 1057, 1053, 2078, 2864
* `WireBridge.FixedChild.reject_claim_change` — 969, 920, 1052, 1057, 2865–2869
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2870–2885, 920, 1052, 1057, 1178, 2886–2888, 2862, 2889–2894
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2895–2896, 920, 1052, 1057, 1178, 2897–2906, 2862, 2889, 2907–2908, 2890, 2909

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
[243] open  {key} : CertiFri.P3.Wire.Key
[244] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[245] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[246] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[247] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[248] open  hbl : key.params.logBlowup = 2
[249] open  hqn : 128 ≤ key.params.numQueries
[250] open  hqpow : key.params.queryPowBits = 20
[251] open (local)  d : CertiFri.P3.Digest
[252] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[253] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[254] open (local)  output : A → ByteArray × ByteArray × ByteArray
[255] open  {Pf} : CertiFri.Stark.Profile
[256] open  {pre} : CertiFri.Stark.Preset
[257] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[258] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[259] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[260] open  hdec : CertiFri.P3.Wire.decodeKey vkBytes = some key
[261] open  hsys : key.toSystem = some sys
[262] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[263] open  hT : CertiFri.Stark.KeyChecks.fixedTraceOk sys T = true
[264] open  hRoot : key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T]
[265] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[266] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[267] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[268] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[269] open  env : Ix.Environment
[270] open  roots : List Ix.Name
[271] open  sub : Ix.Environment
[272] open  ixe : Ixon.Env
[273] open  failures : Ix.Cert.Failures
[274] open  t : Ix.Kernel.RoleTable
[275] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[276] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[277] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[278] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[279] open  a : Ix.Cert.NoFailure failures sub
[280] open  a : Ix.Cert.PublishedRolesBound t ixe
[281] open  a : Ix.Cert.PublishedAgree ixe
[282] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[283] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[284] open (local)  n : Ix.Name
[285] open (local)  ci : Ix.ConstantInfo
[286] open (local)  a : sub.consts.get? n = some ci
[287] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[288] open (local)  a : c ∈ envQ.consts
[289] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[290] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[291] open (local)  V : Type w
[292] open (local)  [inst] : Ix.Kernel.SetTheory V
[293] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[294] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[295] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[296] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[297] open (local)  ρ : Ix.Kernel.BVarIdx → V
[298] open (local)  a : (n, ci) ∈ sub.consts.toList
[299] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[300] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[301] open  {vk} : ByteArray
[302] open  {k₀} : CertiFri.P3.Wire.Key
[303] open  hk₀ : CertiFri.P3.Wire.decodeKey vk = some k₀
[304] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[305] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[306] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[307] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[308] open  hw : CertiFri.Stark.Model.keyWeight sys ≤ 32768
[309] open  {Pub} : Type
[310] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[311] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[312] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[313] open  {advU} : ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[314] open  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[315] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[316] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[317] open  attempt : CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[318] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel sys false (CertiFri.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬CertiFri.Qrom.BatchHasWitness CertiFri.P3.GoldilocksExt3.starkModel sys (attempt a)
[319] open  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ CertiFri.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (CertiFri.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ CertiFri.Stark.Model.statementOk sys (CertiFri.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬CertiFri.Exec.Stark.BatchStatementHoldsBase CertiFri.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[320] open  V : Type u
[321] open  [inst] : Ix.Kernel.SetTheory V
[322] open  {statement} : Ix.HostAdmission.Statement
[323] open  {artifact} : Ixon.Env
[324] open  {limits} : Ix.Kernel.Admission.Limits
[325] open  checked : Ix.HostAdmission.Checked statement artifact limits
[326] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[327] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[328] open (local)  T : V
[329] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[330] open (local)  a : T = Ix.Kernel.SetTheory.empty
[331] open  V : Type v
[332] open  {hash} : ByteArray → Address
[333] open  {binding} : Ix.Kernel.Admission.Binding
[334] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[335] open  {records} : Ix.Kernel.Admission.Records
[336] open  {blobs} : Ix.Kernel.Ingress.Blobs
[337] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[338] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[339] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[340] open (local)  a : ci ∈ env.consts
[341] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[342] open  {md} : Ix.Kernel.Mode
[343] open  [inst] : md.Certified
[344] open  V : Type w
[345] open  ev : Ix.Kernel.Evidences md
[346] open  ds : Array (Ix.Kernel.Declaration md)
[347] open  env : Ix.Kernel.Env md
[348] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[349] open  cfg : Ix.Kernel.Cached.FoldConfig
[350] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[351] open  {cfg} : IxCC.Recheck.Config
[352] open  {c} : IxCC.Recheck.Cert
[353] open  {f} : IxCC.Recheck.FrontFir
[354] open  {g} : IxCC.Fir.FunId
[355] open  {view} : IxCC.Correct.View
[356] open  {target} : IxCC.Ixon.Address
[357] open  {rootC} : IxCC.Src.CId
[358] open  {abi} : IxCC.Correct.Abi
[359] open  {shapes} : IxCC.SrcShape.Cert
[360] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[361] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[362] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[363] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[364] open  {prepared} : Aiur.Modules.Prepared modProg
[365] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[366] open  {ns} : List ℕ
[367] open  {n} : ℕ
[368] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[369] open  {env} : IxCC.Ixon.V3.Env
[370] open  {inp} : IxCC.Recheck.Input
[371] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[372] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[373] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[374] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[375] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[376] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[377] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[378] open  hlen : ns.length = abi.arity
[379] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[380] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[381] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[382] open  {bytes} : ByteArray
[383] open  {equations} : Json
[384] open  {roots} : List String
[385] open  {noInlineAddrs} : List IxCC.Ixon.Address
[386] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[387] open  {fr} : IxCC.AiurBackend.Driver.Front
[388] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[389] open  {env?} : Option IxCC.Ixon.V3.Env
[390] open  {rootIdx} : ℕ
[391] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[392] open  {fuelErase} : Bool
[393] open  {deadFieldErase} : Bool
[394] open  {partialEvalTargeted} : Bool
[395] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[396] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true = Except.ok l
[397] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[398] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[399] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[400] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[401] open  {manifestRoot} : IxCC.Src.CId
[402] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[403] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[404] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[405] open  {compCfg} : Aiur.Optimized.Config
[406] open  {perChipDegreeBudget} : Bool
[407] open  {logBlowup} : ℕ
[408] open  {extDegree} : ℕ
[409] open  {isZk} : Bool
[410] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[411] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2438
[412] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[413] open  {finalGroups} : List (String × List String)
[414] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[415] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[416] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[417] open  {trace} : ByteArray
[418] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[419] open  {bindings} : List (IxCC.Fir.FunId × String)
[420] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[421] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[422] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[423] open  valid : rom.Valid
[424] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 47127817145548800
[425] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[426] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[427] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[428] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[429] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[430] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[431] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[432] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[433] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[434] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[435] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[436] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[437] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[438] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[439] open  {refClaim} : ByteArray
[440] open  {refRoleBytes} : ByteArray
[441] open  {refConstBytes} : ByteArray
[442] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[443] open  {falseAddr} : IxCCAiur.IxVM.Wire.DigestWords
[444] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[445] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[446] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[447] open  hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[448] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[449] open  hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[450] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[451] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × List UInt8
[452] open (local)  a : x ∈ p.consts
[453] open (local)  a : x ∈ p.blobs
[454] open (local)  a : x ∈ p.roles
[455] open (local)  a : x ∈ p.trees
[456] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × ℕ
[457] open (local)  a : x ∈ p.hints
[458] open (local)  a : x ∈ p.advice
[459] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[460] open (local)  a : IxCCAiur.IxVM.claimStoreFrontier (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).index (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w0 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w1 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w2 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w3 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w4 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w5 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w6 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w7 = none
[461] open (local)  a : env.consts = []
[462] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[463] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[464] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[465] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[466] open (local)  a : caps.eta = true
[467] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[468] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[469] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[470] open (local)  hint : Ix.Kernel.ReducibilityHint
[471] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[472] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[473] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[474] open (local)  a : env.find? n = some ci
[475] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[476] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[477] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[478] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[479] open (local)  a : c ∈ env.consts
[480] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[481] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[482] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[483] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[484] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim
[485] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim = refClaim
[486] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw = refRoleBytes
[487] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw' = refConstBytes
[488] open (local)  a : image = refConstBytes
[489] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true = Except.ok l
[490] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[491] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[492] open  {K} : Type
[493] open  [inst] : Field K
[494] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[495] open  β : K
[496] open  γ : K
[497] open  {P0} : IxCC.Fir.Program
[498] open  {P1} : IxCC.Fir.Program
[499] open  {P2} : IxCC.Fir.Program
[500] open  {P3} : IxCC.Fir.Program
[501] open  {P4} : IxCC.Fir.Program
[502] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[503] open  {minFuel} : ℕ
[504] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[505] open  {origOf} : Array IxCC.Fir.FunId
[506] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[507] open  {cert} : IxCC.Fir.Shape.ShapeCert
[508] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[509] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[510] open  prepared : Aiur.Modules.Prepared moduleProg
[511] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[512] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[513] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[514] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[515] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[516] open  {external} : String
[517] open  {entryNm} : String
[518] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[519] open  selected : prepared.find? external = some entry
[520] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[521] open  {root} : IxCC.Fir.FunId
[522] open  {fd} : IxCC.Fir.Fun
[523] open  hfun : P4.fun? root = some fd
[524] open  hsz : root < P4.size
[525] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[526] open  hexp0 : root ∈ P0.exports
[527] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[528] open  hdesc : desc.matches P4 cert root = true
[529] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[530] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[531] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[532] open  {recheckCfg} : IxCC.Recheck.Config
[533] open  {Psrc} : IxCC.Src.Program
[534] open  {recheckCert} : IxCC.Recheck.Cert
[535] open  {front} : IxCC.Recheck.FrontFir
[536] open  {rootAddr} : IxCC.Ixon.Address
[537] open  {srcRoot} : IxCC.Src.CId
[538] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[539] open  hP0 : front.fir = P0
[540] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[541] open  hexpFront : front.fir.exports[rootIdx]? = some root
[542] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[543] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[544] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[545] open  outside : rootMsg.channel ∉ cfg.names
[546] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[547] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[548] open  callableId : String → ℕ
[549] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[550] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[551] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[552] open  romWidths : List ℕ
[553] open  hndRom : romWidths.Nodup
[554] open  logBlowup : ℕ
[555] open  extDegree : ℕ
[556] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[557] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[558] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[559] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[560] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[561] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[562] open  acc : ℕ → ℕ → ℕ → K
[563] open  accInitial : ℕ → K
[564] open  accFinal : ℕ → K
[565] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[566] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[567] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[568] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[569] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[570] open  {bindSlope} : ℕ
[571] open  {bindSlack} : ℕ
[572] open  {ptrSlope} : ℕ
[573] open  {ptrSlack} : ℕ
[574] open  {romDepth} : ℕ
[575] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[576] open  hRowCap : rowCap ≤ 2 ^ 39
[577] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[578] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[579] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[580] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[581] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[582] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[583] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[584] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[585] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[586] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[587] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[588] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[589] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[590] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[591] open (local)  a : a ∈ rom.entries
[592] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[593] open (local)  a : b ∈ rom.entries
[594] open (local)  a : a.1 = b.1
[595] open (local)  a : a.2.length = b.2.length
[596] open  {pB} : IxCCAiur.IxVM.VerifyParams
[597] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[598] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[599] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[600] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[601] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[602] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[603] open  preB : Bool
[604] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[605] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.DigestWords × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[606] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[607] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[608] open  {F} : Type
[609] open  [inst] : Field F
[610] open  [inst] : DecidableEq F
[611] open  {encoder} : IxCC.Fir.FunId
[612] open  {P} : IxCC.Fir.Program
[613] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[614] open  {s} : Aiur.Generic.Source F
[615] open  {skip} : List String
[616] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[617] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[618] open  {ids} : List IxCC.Fir.FunId
[619] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[620] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[621] open  {closed} : List String
[622] open  {extSet} : List String
[623] open  {sub} : List String
[624] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[625] open  {slope} : ℕ
[626] open  {slack} : ℕ
[627] open  {cap} : ℕ
[628] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[629] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[630] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[631] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[632] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[633] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[634] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[635] open  hs : 63 ≤ slope
[636] open  ht : 139 ≤ slack
[637] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[638] open  g : IxCC.Fir.FunId
[639] open  a : g ∈ ids
[640] open  fd : IxCC.Fir.Fun
[641] open  a : P.fun? g = some fd
[642] open  a : g < P.size
[643] open  n : ℕ
[644] open  a : n < cap
[645] open  vs : List IxCC.Fir.Val
[646] open  ws : List (Aiur.SourceValue F)
[647] open  h : Aiur.Heap F
[648] open  r : Aiur.SourceValue F
[649] open  h' : Aiur.Heap F
[650] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[651] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[652] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[653] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[654] open  {fuel} : ℕ
[655] open  {front} : Option IxCC.AiurBackend.Driver.Front
[656] open  {fold} : Bool
[657] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[658] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[659] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[660] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[661] open  a : l.loweredRaw? = some lp
[662] open  a : l.loweredPreFuse? = some run
[663] open  a : l.paramsDesc? = some desc
[664] open  a : l.bigNatPlan.isEmpty = false
[665] open (local)  f : IxCC.Fir.FunId
[666] open (local)  a : f ∉ l.boundFunIds
[667] open (local)  vs : List IxCC.Fir.Val
[668] open (local)  a : f ∈ l.boundFunIds
[669] open (local)  fd : IxCC.Fir.Fun
[670] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[671] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[672] open (local)  d' : ℕ
[673] open (local)  a : d' < cap
[674] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[675] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[676] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[677] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[678] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[679] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[680] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[681] open (local)  a : guard.allowed f vs
[682] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[683] open  f : IxCC.Fir.FunId
[684] open  a : f ∈ ids
[685] open  a : P.fun? f = some fd
[686] open  a : f < P.size
[687] open  d' : ℕ
[688] open  a : d' < cap
[689] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[690] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[691] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[692] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[693] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[694] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[695] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[696] open (local)  a : l.loweredRaw? = some lp
[697] open (local)  a : l.loweredPreFuse? = some run
[698] open (local)  a : l.paramsDesc? = some desc
[699] open (local)  a : l.bigNatPlan.isEmpty = false
[700] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[701] open (local)  a : sp ∈ w.2.2.2.2.2
[702] open (local)  g : IxCC.Fir.FunId
[703] open (local)  a : g ∈ l.boundFunIds
[704] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[705] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[706] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[707] open  a : f ∈ l.boundFunIds
[708] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[709] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[710] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[711] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[712] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[713] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[714] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[715] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[716] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[717] open  {w} : Aiur.Generic.SourceSemantics.World F
[718] open  {vs} : List IxCC.Fir.Val
[719] open  {ws} : List (Aiur.SourceValue F)
[720] open  {h} : Aiur.Heap F
[721] open  {h'} : Aiur.Heap F
[722] open  {r} : Aiur.SourceValue F
[723] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[724] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[725] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[726] open  hf : P.fun? g = some fd
[727] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[728] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[729] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[730] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[731] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[732] open  {exe} : ByteArray
[733] open  {bin} : ByteArray
[734] open  {thm} : ByteArray
[735] open  {eqs} : Option ByteArray
[736] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[737] open  {out} : IxCC.Correct.Ep1Bridge.Checked
[738] open  h : IxCC.Correct.Ep1Bridge.verify pins exe bin thm eqs limits theoremLimits = some out
[739] open (local)  args : List (List ℕ)
[740] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[741] open (local)  s₀ : IxCC.X86.ByteEval.State
[742] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[743] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[744] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[745] open (local)  e : IxCC.X86.Exe.Process.Sys
[746] open (local)  a : e ∈ σ
[747] open (local)  s : IxCC.X86.ByteEval.State
[748] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[749] open (local)  a : IxCC.X86.Word
[750] open (local)  a : ¬IxCC.Correct.Writable exe a
[751] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[752] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[753] open (local)  fd : IxCC.X86.Word
[754] open (local)  b : List UInt8
[755] open (local)  r : IxCC.X86.Word
[756] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[757] open (local)  a : fd = 0
[758] open (local)  N : Ix.Kernel.Model V out.t.kenv
[759] open  {front} : IxCC.AiurBackend.Driver.Front
[760] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[761] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[762] open  {groups} : List (String × List String)
[763] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[764] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[765] open  {entryIdx} : ℕ
[766] open  {packageBytes} : ByteArray
[767] open  {sourceBytes} : ByteArray
[768] open  {pinnedPkgDigest} : ByteArray
[769] open  {pinnedVkDigest} : ByteArray
[770] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[771] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[772] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[773] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[774] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[775] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[776] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[777] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[778] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[779] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[780] open (local)  out : A → ByteArray × ByteArray × ByteArray
[781] open (local)  a : work ≤ 2 ^ 60
[782] open (local)  a : work ≤ 2 ^ 80
[783] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[784] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[785] open  {frontF} : IxCC.AiurBackend.Driver.Front
[786] open  {idxF} : ℕ
[787] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[788] open  {ptrSlopeF} : ℕ
[789] open  {ptrSlackF} : ℕ
[790] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[791] open  {groupsF} : List (String × List String)
[792] open  {idF} : String → Except String ℕ
[793] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[794] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[795] open  {entryIdxF} : ℕ
[796] open  {keyF} : CertiFri.P3.Wire.Key
[797] open  {sysF} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[798] open  {packageBytesF} : ByteArray
[799] open  {vkBytesF} : ByteArray
[800] open  {sourceBytesF} : ByteArray
[801] open  {pinnedPkgDigestF} : ByteArray
[802] open  {pinnedVkDigestF} : ByteArray
[803] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[804] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[805] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[806] open  hsysF : keyF.toPinnedSystem = some sysF
[807] open  hdecF : CertiFri.P3.Wire.decodeKey vkBytesF = some keyF
[808] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[809] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[810] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[811] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[812] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[813] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[814] open  hTF : CertiFri.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[815] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[816] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[817] open  hblF : keyF.params.logBlowup = 2
[818] open  hqnF : 128 ≤ keyF.params.numQueries
[819] open  hqpowF : keyF.params.queryPowBits = 20
[820] open  {frontV} : IxCC.AiurBackend.Driver.Front
[821] open  {idxV} : ℕ
[822] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[823] open  {ptrSlopeV} : ℕ
[824] open  {ptrSlackV} : ℕ
[825] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[826] open  {groupsV} : List (String × List String)
[827] open  {idV} : String → Except String ℕ
[828] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[829] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[830] open  {entryIdxV} : ℕ
[831] open  {keyV} : CertiFri.P3.Wire.Key
[832] open  {packageBytesV} : ByteArray
[833] open  {vkBytesV} : ByteArray
[834] open  {sourceBytesV} : ByteArray
[835] open  {pinnedPkgDigestV} : ByteArray
[836] open  {pinnedVkDigestV} : ByteArray
[837] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[838] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[839] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[840] open  hsysV : keyV.toPinnedSystem = some sysV
[841] open  hdecV : CertiFri.P3.Wire.decodeKey vkBytesV = some keyV
[842] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[843] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[844] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[845] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[846] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[847] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[848] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[849] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[850] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[851] open  hblV : keyV.params.logBlowup = 2
[852] open  hqnV : 128 ≤ keyV.params.numQueries
[853] open  hqpowV : keyV.params.queryPowBits = 20
[854] open (local)  adv : ByteArray × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[855] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[856] open (local)  a : ∀ (vks : ByteArray × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[857] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[858] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[859] open (local)  a : work2 ≤ 2 ^ 60
[860] open (local)  a : work2 ≤ 2 ^ 80
[861] open  {rowCapF} : ℕ
[862] open  {rowCapV} : ℕ
[863] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[864] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[865] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[866] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[867] open  {fuelEraseMin} : ℕ
[868] open  {constFold} : Bool
[869] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true = Except.ok l
[870] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[871] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[872] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[873] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[874] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[875] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[876] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[877] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[878] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[879] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[880] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2438
[881] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[882] open  hFuel : fuelEraseMin = 4611686018427387903
[883] open  hFold : constFold = true
[884] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[885] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[886] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 47127817145548800
[887] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[888] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[889] open  {u32D} : ℕ
[890] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[891] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[892] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[893] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[894] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[895] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[896] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[897] open  compiled : Aiur.Optimized.GenericArtifact specialized
[898] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[899] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[900] open  a : cfg.bits ≤ 24
[901] open  a : plan.WellFormedActivation
[902] open  {rom} : Aiur.WidthROM IxVM_A.F
[903] open  a : rom.Valid
[904] open  a : rom.entries.length ≤ 2 ^ 39
[905] open  d : IxVM.Refinement.Digest
[906] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[907] open  {output} : Aiur.WireValue IxVM_A.F
[908] open  {result} : Aiur.Value IxVM_A.F
[909] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[910] open  {root} : Aiur.Circuit.Message IxVM_A.F
[911] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[912] open  a : root.channel ∉ cfg.names
[913] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[914] open  a : rows.length ≤ 2 ^ 39
[915] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[916] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[917] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[918] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[919] open (local)  v : Aiur.SourceValue IxVM_A.F
[920] open  {kb} : ByteArray
[921] open  {r} : Aiur.SourceValue MultiStark.F
[922] open  {h} : Aiur.Heap MultiStark.F
[923] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[924] open (local)  c : StarkWire.U64List
[925] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[926] open (local)  a : StarkWire.u64ListLen c ≤ 18
[927] open (local)  hd : StarkWire.ShardHeader
[928] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[929] open (local)  b : ℕ
[930] open (local)  a : b ∈ hd.active.toL
[931] open (local)  a : b ∈ hd.logDegrees.toL
[932] open (local)  xs : StarkWire.U64List
[933] open (local)  a : xs ∈ hd.claims.toL
[934] open (local)  x : StarkWire.U64Bytes
[935] open (local)  a : x ∈ xs.toL
[936] open (local)  m : StarkWire.BatchMessage
[937] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[938] open (local)  a : x ∈ m.args.toL
[939] open (local)  p : StarkWire.ShardProof
[940] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[941] open (local)  a : b ∈ p.active.toL
[942] open (local)  e : StarkWire.ExtGl
[943] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[944] open (local)  a : b ∈ p.logDegrees.toL
[945] open (local)  c : StarkWire.DigestBytesList
[946] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[947] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[948] open (local)  bo : StarkWire.BatchMultiOpening
[949] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[950] open (local)  xss : StarkWire.U64ListList
[951] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[952] open (local)  a : xs ∈ xss.toL
[953] open (local)  d : StarkWire.DigestBytes
[954] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[955] open (local)  st : StarkWire.CommitPhaseMultiStep
[956] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[957] open (local)  es : StarkWire.ExtGlList
[958] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[959] open (local)  a : e ∈ Refine.ProofDes.extsL es
[960] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[961] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[962] open (local)  ess : StarkWire.ExtGlListList
[963] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[964] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[965] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[966] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[967] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[968] open  {s} : Aiur.Generic.Source MultiStark.F
[969] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[970] open  {C} : StarkWire.SysCircuitList
[971] open  {I} : StarkWire.OptIdxList
[972] open  {A} : StarkWire.NatList
[973] open  {av} : Aiur.SourceValue MultiStark.F
[974] open  {idv} : Aiur.SourceValue MultiStark.F
[975] open  {prv} : Aiur.SourceValue MultiStark.F
[976] open  {t} : Aiur.Heap MultiStark.F
[977] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[978] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[979] open  ha : Refine.RepNatList h A av
[980] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[981] open  {vi} : Aiur.SourceValue MultiStark.F
[982] open  {ai} : Aiur.SourceValue MultiStark.F
[983] open  {aidx} : Aiur.SourceValue MultiStark.F
[984] open  {vb} : Aiur.SourceValue MultiStark.F
[985] open  {dh} : Aiur.SourceValue MultiStark.F
[986] open  {vpd} : Aiur.SourceValue MultiStark.F
[987] open  {addr1} : Aiur.SourceValue MultiStark.F
[988] open  {as1} : Aiur.SourceValue MultiStark.F
[989] open  {w1} : Aiur.SourceValue MultiStark.F
[990] open  {as2} : Aiur.SourceValue MultiStark.F
[991] open  {addr2} : Aiur.SourceValue MultiStark.F
[992] open  {as3} : Aiur.SourceValue MultiStark.F
[993] open  {w2} : Aiur.SourceValue MultiStark.F
[994] open  {astop} : Aiur.SourceValue MultiStark.F
[995] open  {vP} : Aiur.SourceValue MultiStark.F
[996] open  {sP} : Aiur.SourceValue MultiStark.F
[997] open  {mV} : Aiur.Heap MultiStark.F
[998] open  {mA} : Aiur.Heap MultiStark.F
[999] open  {m1} : Aiur.Heap MultiStark.F
[1000] open  {mh} : Aiur.Heap MultiStark.F
[1001] open  {mpd} : Aiur.Heap MultiStark.F
[1002] open  {m2} : Aiur.Heap MultiStark.F
[1003] open  {m3} : Aiur.Heap MultiStark.F
[1004] open  {m4} : Aiur.Heap MultiStark.F
[1005] open  {m5} : Aiur.Heap MultiStark.F
[1006] open  {mP} : Aiur.Heap MultiStark.F
[1007] open  {mS} : Aiur.Heap MultiStark.F
[1008] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1009] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1010] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1011] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1012] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1013] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1014] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1015] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1016] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1017] open  {cP} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1018] open  {cS} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1019] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 80] h vb m1 cs1
[1020] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [vb] m1 dh mh csh
[1021] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh] mh vpd mpd cspd
[1022] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1023] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1024] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1025] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1026] open  epa1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP
[1027] open  epa2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS
[1028] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] mS vi mV cV
[1029] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1030] open  {B} : StarkWire.BatchProof
[1031] open  {bv} : Aiur.SourceValue MultiStark.F
[1032] open  {found} : Aiur.SourceValue MultiStark.F
[1033] open  {h'} : Aiur.Heap MultiStark.F
[1034] open  checked : Refine.Aggr.FixedBatch.check s = true
[1035] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1036] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1037] open  rep : Refine.RepBatch h B bv
[1038] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1039] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1040] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1041] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1042] open (local)  a : a ∈ bounds
[1043] open (local)  a : a ∈ budget
[1044] open (local)  a : a ∈ widths
[1045] open (local)  a : a ∈ unseg
[1046] open (local)  a : a ∈ challenges
[1047] open (local)  a : a ∈ messages
[1048] open (local)  a : a ∈ shards
[1049] open (local)  a : a ∈ zero
[1050] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1051] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1052] open  {cb} : ByteArray
[1053] open  key : WireBridge.FixedChild.checkKey kb = true
[1054] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1055] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1056] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1057] open  {pb} : ByteArray
[1058] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1059] open  {dv} : Aiur.SourceValue MultiStark.F
[1060] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1061] open (local)  name : String
[1062] open (local)  a : name ∈ Refine.retainedNames
[1063] open (local)  j : ℕ
[1064] open (local)  a : a ∈ vc
[1065] open (local)  X : StarkWire.U64ListList
[1066] open (local)  a : Refine.RepU64ListList t X found
[1067] open (local)  a : a ∈ bs
[1068] open  {d} : StarkWire.Digest32Words
[1069] open  {key} : Aiur.SourceValue MultiStark.F
[1070] open  {da} : Aiur.SourceValue MultiStark.F
[1071] open  {ad} : Aiur.SourceValue MultiStark.F
[1072] open  {out} : Aiur.SourceValue MultiStark.F
[1073] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.keyDigest kb.data.toList) = true
[1074] open  canon : Refine.Aggr.WordsCanon d
[1075] open  index : Refine.Canon idx
[1076] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, Refine.Aggr.wordsV d, da, Refine.natV idx, ai, ad] h out h' cs
[1077] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1078] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1079] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1080] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1081] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1082] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1083] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1084] open (local)  a : kb.size < 2 ^ 40
[1085] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1086] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1087] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1088] open  klen : kb.size < 2 ^ 40
[1089] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1090] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1091] open  bound : kb.size < 2 ^ 64
[1092] open  {spec} : Aiur.SourceValue MultiStark.F
[1093] open  {binding} : Aiur.SourceValue MultiStark.F
[1094] open  {cert} : Aiur.SourceValue MultiStark.F
[1095] open  ok : Refine.Aggr.FixedBinding.check s = true
[1096] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1097] open (local)  a : a ∈ calls
[1098] open  {od} : Aiur.SourceValue MultiStark.F
[1099] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1100] open (local)  a : a ∈ cl
[1101] open (local)  a : a ∈ cr
[1102] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1103] open  {kind} : Aiur.SourceValue MultiStark.F
[1104] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1105] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1106] open (local)  a : a ∈ external
[1107] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1108] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1109] open  valid : WireBridge.FixedChild.checkKey kb = true
[1110] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1111] open  {hv} : Aiur.SourceValue MultiStark.F
[1112] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1113] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1114] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1115] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1116] open  hh : Refine.RepShardHeaderList h B.headers hv
[1117] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1118] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1119] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1120] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1121] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1122] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1123] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1124] open  {mv} : Aiur.SourceValue MultiStark.F
[1125] open  {nv} : Aiur.SourceValue MultiStark.F
[1126] open  {z} : Aiur.SourceValue MultiStark.F
[1127] open  {l} : Aiur.SourceValue MultiStark.F
[1128] open  {f} : Aiur.SourceValue MultiStark.F
[1129] open  {input} : Aiur.SourceValue MultiStark.F
[1130] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1131] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1132] open  sample : Refine.Lenient.SampleBound 64 calls
[1133] open  hm : Refine.RepBatchMessageList h B.messages mv
[1134] open  hn : Refine.RepOpenedRound h B.pinned nv
[1135] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1136] open  {NA} : ℕ
[1137] open  {NV} : ℕ
[1138] open  {vA} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1139] open  {vV} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1140] open  {hvA} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1141] open  {hvV} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1142] open  {d₀} : CertiFri.P3.Digest
[1143] open  {dA} : CertiFri.P3.Digest
[1144] open  {l} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1145] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1146] open  hrA : kA.preprocessedCommit = some #[d₀]
[1147] open  hwA : kA.wireOk = true
[1148] open  hckA : (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1149] open  hkey : node.1 = vkA
[1150] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1151] open  hroot : ∀ (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest), (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → CertiFri.Merkle.root (CertiFri.P3.ByteOracle.baseHasherOf CertiFri.P3.DomainSep.v6Batch G) (CertiFri.Exec.Stark.fixedMatsF CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1152] open  hne : dA ≠ d₀
[1153] open  {ap} : AggregatePure.AllowedParams
[1154] open  {ad} : StarkWire.Digest32Words
[1155] open  {od} : StarkWire.Digest32Words
[1156] open  {rootV} : CertiFri.P3.Digest
[1157] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1158] open  hdecV : CertiFri.P3.Wire.decodeKey kb = some kV
[1159] open  hrV : kV.preprocessedCommit = some #[rootV]
[1160] open  hidxV : ap.verifyIdx = idxV
[1161] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1162] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1163] open  {rootA} : CertiFri.P3.Digest
[1164] open  {idxA} : ℕ
[1165] open  hrA : kA.preprocessedCommit = some #[rootA]
[1166] open  hpinA : ap.selfVkDigest = Refine.Aggr.keyDigest vkA.data.toList
[1167] open  hidxA : ap.aggrIdx = idxA
[1168] open  hkSize : vkA.size < 2 ^ 40
[1169] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1170] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1171] open (local)  a : a = b
[1172] open (local)  a : node.2.2.size < 2 ^ 40
[1173] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1174] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1175] open  hsize : node.2.2.size < 2 ^ 40
[1176] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1177] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1178] open  {k} : CertiFri.P3.Wire.Key
[1179] open  hd : CertiFri.P3.Wire.decodeKey vk = some k
[1180] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1181] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1182] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1183] open  {m} : Aiur.Heap MultiStark.F
[1184] open  {n} : Aiur.Heap MultiStark.F
[1185] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1186] open  {v} : Aiur.SourceValue MultiStark.F
[1187] open  {a} : Aiur.Heap MultiStark.F
[1188] open  {b} : Aiur.Heap MultiStark.F
[1189] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1190] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1191] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1192] open  claims : Refine.Aggr.FixedClaims.check s = true
[1193] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1194] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1195] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1196] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1197] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1198] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1199] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1200] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1201] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1202] open  {sys} : Aiur.SourceValue MultiStark.F
[1203] open  {allowed} : Aiur.SourceValue MultiStark.F
[1204] open  {unit} : Aiur.SourceValue MultiStark.F
[1205] open  {mid} : Aiur.Heap MultiStark.F
[1206] open  {child} : Aiur.Heap MultiStark.F
[1207] open  {d} : Aiur.Heap MultiStark.F
[1208] open  {e} : Aiur.Heap MultiStark.F
[1209] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1210] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1211] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1212] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1213] open  canon : Refine.Aggr.WordsCanon ap.selfVkDigest
[1214] open  idx : Refine.Canon ap.aggrIdx
[1215] open  adOk : Refine.Aggr.WordsCanon ad
[1216] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest] h sys mid loadCalls
[1217] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1218] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1219] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1220] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1221] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1222] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1223] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1224] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1225] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1226] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1227] open (local)  a : pb.size < 2 ^ 40
[1228] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey (kb, cb, pb).1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1229] open  ok : Refine.Aggr.FixedComp.check s = true
[1230] open  steps : Refine.Aggr.FixedComp.Steps s
[1231] open  {c} : StarkWire.SysCircuit
[1232] open  {row} : Array ℕ
[1233] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1234] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1235] open  hw : Refine.StarkVerifier.CircuitWf c
[1236] open  {ctx} : CompressWrapPure.EvalCtx
[1237] open  {lch} : StarkWire.ExtGl
[1238] open  {fch} : StarkWire.ExtGl
[1239] open  {accp} : StarkWire.ExtGl
[1240] open  {naccp} : StarkWire.ExtGl
[1241] open  {alpha} : StarkWire.ExtGl
[1242] open  {inorm} : ℕ
[1243] open  {vm} : Aiur.SourceValue MultiStark.F
[1244] open  {vmn} : Aiur.SourceValue MultiStark.F
[1245] open  {vp} : Aiur.SourceValue MultiStark.F
[1246] open  {vpn} : Aiur.SourceValue MultiStark.F
[1247] open  {vs2} : Aiur.SourceValue MultiStark.F
[1248] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1249] open  {vpub} : Aiur.SourceValue MultiStark.F
[1250] open  {vf} : Aiur.SourceValue MultiStark.F
[1251] open  {vl} : Aiur.SourceValue MultiStark.F
[1252] open  {vt} : Aiur.SourceValue MultiStark.F
[1253] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1254] open  hfch : Refine.ExtOk fch
[1255] open  halpha : Refine.ExtOk alpha
[1256] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1257] open  code : Refine.Aggr.FixedDispatch.check s = true
[1258] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1259] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1260] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1261] open (local)  a : a ∈ child
[1262] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1263] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1264] open  sample : Refine.Lenient.SampleBound 64 cs
[1265] open  {blob} : List UInt8
[1266] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1267] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od cs 17
[1268] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1269] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1270] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1271] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1272] open  hfalse : ¬ExtStmt od
[1273] open (local)  kind : Bool
[1274] open (local)  d : StarkWire.Digest32Words
[1275] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1276] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1277] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1278] open  {shape} : ℕ
[1279] open  hlo : 2 ≤ shape
[1280] open  hhi : shape ≤ 9
[1281] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od shape
[1282] open  ok : Refine.Aggr.FixedEntry.check s = true
[1283] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1284] open  {base} : ℕ
[1285] open  {ns} : StarkWire.SysNodeList
[1286] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1287] open  ok : Refine.Aggr.FixedEval.check s = true
[1288] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1289] open  i : ℕ
[1290] open  {f} : ℕ
[1291] open  hi : i < StarkWire.sysNodeListLen ns
[1292] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1293] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1294] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1295] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1296] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1297] open  samples : Refine.Lenient.SampleBound 64 cs
[1298] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1299] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1300] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1301] open  {start} : ℕ
[1302] open  {args} : StarkWire.NatList
[1303] open  {gv} : CompressWrapPure.ExtTriple
[1304] open  {vg0} : Aiur.SourceValue MultiStark.F
[1305] open  {vg1} : Aiur.SourceValue MultiStark.F
[1306] open  {vg2} : Aiur.SourceValue MultiStark.F
[1307] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1308] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1309] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1310] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1311] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1312] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1313] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1314] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1315] open  {i} : ℕ
[1316] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1317] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1318] open  hb : base < 2 ^ 32
[1319] open  hi : Refine.Canon i
[1320] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1321] open  {expected} : StarkWire.Digest32Words
[1322] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1323] open  hd : Refine.Aggr.WordsCanon d
[1324] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [Refine.Aggr.wordsV d] h r h' calls
[1325] open  {tl} : StarkWire.U64List
[1326] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1327] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1328] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1329] open (local)  i : ℕ
[1330] open (local)  a : i < 8
[1331] open  {lcount} : ℕ
[1332] open  {k} : ℕ
[1333] open  {inj} : CompressWrapPure.ExtTriple
[1334] open  {bv} : CompressWrapPure.ExtTriple
[1335] open  ok : Refine.Aggr.FixedLogup.check s = true
[1336] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1337] open  hlc : lcount < 2 ^ 16
[1338] open  hk1 : 1 ≤ k
[1339] open  hk : k ≤ 8
[1340] open  hgv : Refine.StarkVerifier.TripOk gv
[1341] open  lks : StarkWire.SysLookupList
[1342] open  {acc} : StarkWire.ExtGl
[1343] open  {j} : ℕ
[1344] open  {g} : ℕ
[1345] open  {rem} : ℕ
[1346] open  {p0} : StarkWire.ExtGl
[1347] open  {p1} : StarkWire.ExtGl
[1348] open  {p2} : StarkWire.ExtGl
[1349] open  {r0} : StarkWire.ExtGl
[1350] open  {r1} : StarkWire.ExtGl
[1351] open  {r2} : StarkWire.ExtGl
[1352] open  hacc : Refine.ExtOk acc
[1353] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1354] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1355] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1356] open  hg : g ≤ j
[1357] open  hr1 : 1 ≤ rem
[1358] open  hrk : rem ≤ k
[1359] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1360] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1361] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1362] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1363] open  hi : i < tbl.circuits.size
[1364] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1365] open  {base} : Aiur.SourceValue MultiStark.F
[1366] open  {zeros} : Aiur.SourceValue MultiStark.F
[1367] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1368] open  {md} : Aiur.SourceValue MultiStark.F
[1369] open  {lookup} : Aiur.SourceValue MultiStark.F
[1370] open  {nlk} : Aiur.SourceValue MultiStark.F
[1371] open  {k} : Aiur.SourceValue MultiStark.F
[1372] open  {mw} : Aiur.SourceValue MultiStark.F
[1373] open  {pw} : Aiur.SourceValue MultiStark.F
[1374] open  {ph} : Aiur.SourceValue MultiStark.F
[1375] open  {s2w} : Aiur.SourceValue MultiStark.F
[1376] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1377] open  atCircuit : C.toL[i]? = some c
[1378] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1379] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1380] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1381] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1382] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1383] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1384] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1385] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1386] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1387] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1388] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1389] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1390] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1391] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1392] open  a : i < StarkWire.sysNodeListLen ns
[1393] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1394] open  {S} : StarkWire.SysKey
[1395] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1396] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1397] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1398] open  {ids} : StarkWire.NatList
[1399] open  {circs} : StarkWire.SysCircuitList
[1400] open  {pis} : StarkWire.OptIdxList
[1401] open  {lds} : StarkWire.NatList
[1402] open  {accs} : StarkWire.ExtGlList
[1403] open  {s1} : StarkWire.OpenedRound
[1404] open  {s2} : StarkWire.OpenedRound
[1405] open  {q} : StarkWire.OpenedRound
[1406] open  {po} : StarkWire.PreprocessedOpt
[1407] open  {zeta} : StarkWire.ExtGl
[1408] open  {vc} : Aiur.SourceValue MultiStark.F
[1409] open  {va} : Aiur.SourceValue MultiStark.F
[1410] open  {v1} : Aiur.SourceValue MultiStark.F
[1411] open  {v2} : Aiur.SourceValue MultiStark.F
[1412] open  {vpo} : Aiur.SourceValue MultiStark.F
[1413] open  {vq} : Aiur.SourceValue MultiStark.F
[1414] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1415] open  {vlch} : Aiur.SourceValue MultiStark.F
[1416] open  {vfch} : Aiur.SourceValue MultiStark.F
[1417] open  {valpha} : Aiur.SourceValue MultiStark.F
[1418] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1419] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1420] open  _hc : Refine.RepNatList h ids vc
[1421] open  _hp : Refine.RepOptIdxList h pis vp
[1422] open  _hl : Refine.RepNatList h lds vl
[1423] open  _ha : Refine.RepExtList h accs va
[1424] open  _h1 : Refine.RepOpenedRound h s1 v1
[1425] open  _h2 : Refine.RepOpenedRound h s2 v2
[1426] open  _hpo : Refine.RepPrepOpt h po vpo
[1427] open  _hq : Refine.RepOpenedRound h q vq
[1428] open  _haccp : Refine.RepExt h accp vaccp
[1429] open  _hlch : Refine.RepExt h lch vlch
[1430] open  _hfch : Refine.RepExt h fch vfch
[1431] open  _halpha : Refine.RepExt h alpha valpha
[1432] open  _hzeta : Refine.RepExt h zeta vzeta
[1433] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1434] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1435] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1436] open  {lk} : Aiur.SourceValue MultiStark.F
[1437] open  {rk} : Aiur.SourceValue MultiStark.F
[1438] open  ok : Refine.Aggr.FixedPair.check s = true
[1439] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1440] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1441] open  {out} : StarkWire.Digest32Words
[1442] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1443] open (local)  a : child = Refine.Aggr.wordsV d
[1444] open (local)  a : Refine.Aggr.WordsCanon d
[1445] open (local)  a : Refine.Aggr.WordsCanon out
[1446] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1447] open  dv : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1448] open  da : Refine.Aggr.WordsCanon ap.selfVkDigest
[1449] open  vi : Refine.Canon ap.verifyIdx
[1450] open  ai : Refine.Canon ap.aggrIdx
[1451] open  auth : Refine.Aggr.WordsCanon ad
[1452] open  recursive : Bool
[1453] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1454] open  {c} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns α
[1455] open  hc : c.QueryBound Q
[1456] open  code : Refine.Aggr.FixedParent.check s = true
[1457] open  output : Refine.Aggr.WordsCanon od
[1458] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1459] open (local)  a : shape < 10
[1460] open (local)  a : 10 ≤ shape
[1461] open (local)  a : shape ≤ 12
[1462] open (local)  a : 13 ≤ shape
[1463] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1464] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1465] open  {H} : StarkWire.ShardHeaderList
[1466] open  {P} : StarkWire.OpenedRound
[1467] open  {pv} : Aiur.SourceValue MultiStark.F
[1468] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1469] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1470] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1471] open  hP : Refine.StarkVerifier.RepRound h P pv
[1472] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1473] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1474] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1475] open  {pins} : StarkWire.ExtGlListList
[1476] open  a : Refine.RepNatList h A av
[1477] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1478] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1479] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1480] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1481] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1482] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1483] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1484] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1485] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1486] open  {c} : StarkWire.DigestBytesList
[1487] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1488] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1489] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1490] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1491] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1492] open (local)  a : a ∈ lc
[1493] open (local)  a : a ∈ rc
[1494] open  {vk} : StarkWire.Digest32Words
[1495] open  {selfVk} : StarkWire.Digest32Words
[1496] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1497] open  canon : Refine.Aggr.WordsCanon vk
[1498] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [Refine.Aggr.wordsV vk, Refine.Aggr.wordsV selfVk, od] h r t cs
[1499] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1500] open  vk : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1501] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1502] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1503] open  {out} : StarkWire.ByteList
[1504] open  {pb} : StarkWire.ByteList
[1505] open  {pre} : Refine.Range.Preamble
[1506] open  {c} : Aiur.Heap MultiStark.F
[1507] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1508] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1509] open  stmt : (AggregatePure.aggrParseRange out).ok = 1
[1510] open  addr : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1511] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1512] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1513] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1514] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1515] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1516] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (AggregatePure.aggrParseRange out).lo) (Refine.u64V (AggregatePure.aggrParseRange out).hi) (Refine.extV (AggregatePure.aggrParseRange out).residual) hv pv z l f input c t
[1517] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1518] open (local)  a : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) ≤ 65536
[1519] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1520] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1521] open (local)  a : k.size < 2 ^ 40
[1522] open (local)  a : p.size < 2 ^ 40
[1523] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1524] open (local)  {l} : StarkWire.ByteList
[1525] open (local)  {r} : StarkWire.ByteList
[1526] open (local)  {ls} : List StarkWire.ByteList
[1527] open (local)  {rs} : List StarkWire.ByteList
[1528] open (local)  a : Refine.Range.stmtDigest j.leftBytes = Refine.Range.stmtDigest l
[1529] open (local)  a : Refine.Range.stmtDigest j.rightBytes = Refine.Range.stmtDigest r
[1530] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1531] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1532] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1533] open  {bytes} : List StarkWire.ByteList
[1534] open  {xs} : List StarkWire.ByteList
[1535] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1536] open  nc : ¬Refine.Range.Collision xs
[1537] open  sub : bytes ⊆ xs
[1538] open (local)  {pb} : StarkWire.ByteList
[1539] open (local)  {pre} : Refine.Range.Preamble
[1540] open (local)  a : pb ∈ xs
[1541] open (local)  a : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1542] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1543] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1544] open (local)  {out} : StarkWire.ByteList
[1545] open (local)  {bytes} : List StarkWire.ByteList
[1546] open (local)  a : Refine.Range.stmtDigest bs = Refine.Range.stmtDigest out
[1547] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1548] open  {da} : StarkWire.Digest32Words
[1549] open  {c} : StarkWire.U64List
[1550] open  canon : Refine.Aggr.WordsCanon da
[1551] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, Refine.Aggr.wordsV da] h sys mid loadCalls
[1552] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1553] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1554] open  width : StarkWire.u64ListLen c = 18
[1555] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1556] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1557] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1558] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1559] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1560] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1561] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1562] open  baseOk : base < 2 ^ 32
[1563] open  canon : Refine.Canon i
[1564] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1565] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1566] open  hit : tbl.circuits[i]? = some row
[1567] open  {zs} : StarkWire.NatList
[1568] open  ok : Refine.Aggr.FixedRoots.check s = true
[1569] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1570] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1571] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1572] open  hacc : Refine.RepExt h acc va
[1573] open  halpha : Refine.RepExt h alpha valpha
[1574] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1575] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1576] open  {st} : CompressWrapPure.ChallengerState
[1577] open  {ip} : Aiur.SourceValue MultiStark.F
[1578] open  {op} : Aiur.SourceValue MultiStark.F
[1579] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1580] open  a : ∀ c ∈ cs', c ∈ cs
[1581] open  a : Refine.Transcript.ChRep h st ip op
[1582] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1583] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1584] open (local)  a : j < k
[1585] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1586] open (local)  a : j ≤ k
[1587] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1588] open  {hd} : StarkWire.ShardHeader
[1589] open  {shard} : ℕ
[1590] open  {q} : StarkWire.ShardProof
[1591] open  {inp} : StarkWire.ByteList
[1592] open  {z0} : StarkWire.ExtGl
[1593] open  {qv} : Aiur.SourceValue MultiStark.F
[1594] open  {iv} : Aiur.SourceValue MultiStark.F
[1595] open  {lv} : Aiur.SourceValue MultiStark.F
[1596] open  {fv} : Aiur.SourceValue MultiStark.F
[1597] open  {zv} : Aiur.SourceValue MultiStark.F
[1598] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1599] open  ood : Refine.Aggr.FixedShard.Ood s S
[1600] open  hSok : Refine.StarkVerifier.SysOk S
[1601] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1602] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1603] open  hHd : Refine.RepShardHeader h hd hv
[1604] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1605] open  hShard : shard < 2 ^ 32
[1606] open  hQ : Refine.RepProof h q qv
[1607] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1608] open  hInp : Refine.RepBytes h inp iv
[1609] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1610] open  hLch : Refine.RepExt h lch lv
[1611] open  hFch : Refine.RepExt h fch fv
[1612] open  hZ0 : Refine.RepExt h z0 zv
[1613] open  hPins : Refine.RepExtListList h pins nv
[1614] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1615] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1616] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1617] open  hb : Refine.StarkVerifier.Bounded cs
[1618] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1619] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1620] open  {acc} : Aiur.SourceValue MultiStark.F
[1621] open  a : calls ⊆ cs
[1622] open  a : Refine.RepShardHeaderList h B.headers hv
[1623] open  a : Refine.RepProofList h B.proofs pv
[1624] open  a : Refine.RepOpenedRound h B.pinned nv
[1625] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1626] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1627] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1628] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1629] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1630] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1631] open  {active} : StarkWire.SysCircuitList
[1632] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1633] open  ha : Refine.RepNatList h ids idv
[1634] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1635] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1636] open  hp : Refine.RepExtListList h pins pv
[1637] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1638] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1639] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1640] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1641] open  {d} : ℕ
[1642] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1643] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1644] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1645] open (local)  a : cs ∈ traces
[1646] open (local)  ⦃a⦄ : StarkWire.ByteList
[1647] open (local)  a : a ∈ bytes
[1648] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1649] open (local)  a : rn ∈ recNodes
[1650] open (local)  a : rn.2.2.size < 2 ^ 40
[1651] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1652] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1653] open (local)  a : cs ∈ sum.traces
[1654] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1655] open (local)  a : lf ∈ sum.leaves
[1656] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1657] open (local)  a : rn ∈ sum.recNodes
[1658] open (local)  ex : StarkWire.Digest32Words
[1659] open (local)  a : ex ∈ sum.externals
[1660] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1661] open  hsome : read n = some step
[1662] open  hne : step.od ≠ od
[1663] open  hnone : read n = none
[1664] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1665] open  vkA : ByteArray
[1666] open  blob : List UInt8
[1667] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1668] open  od : StarkWire.Digest32Words
[1669] open  hread : read n = some step
[1670] open  had : step.ad = Refine.Aggr.keyDigest blob
[1671] open  hod : step.od = od
[1672] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Range.stmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Range.stmtDigest j.rightBytes))
[1673] open (local)  a : blob' = blob
[1674] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1675] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes)
[1676] open (local)  a : nL.1 = vkA
[1677] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1678] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes)
[1679] open (local)  a : nR.1 = vkA
[1680] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od 12
[1681] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1682] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1683] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1684] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1685] open  hrecRange : ∀ {blob' : List UInt8} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1686] open  hinv : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) < Refine.Range.rangeLo (AggregatePure.aggrParseRange out)
[1687] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision (out :: hashed)
[1688] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1689] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Range.rangeHi (AggregatePure.aggrParseRange j.leftBytes) ≠ Refine.Range.rangeLo (AggregatePure.aggrParseRange j.rightBytes)
[1690] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1691] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1692] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1693] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1694] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1695] open  {cd} : StarkWire.Digest32Words
[1696] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → read c = none
[1697] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1698] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1699] open  hdec : CertiFri.P3.Wire.decodeKey vkA = some kA
[1700] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true = true
[1701] open  hs : kA.toPinnedSystem = some sysA
[1702] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1703] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1704] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1705] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1706] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1707] open (local)  a : c ∈ cs
[1708] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1709] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1710] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1711] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1712] open  {P} : CertiFri.Stark.Profile
[1713] open  {balance} : Bool
[1714] open  {plain} : Bool
[1715] open  checked : P.keyChecksPinnedImported CertiFri.Stark.Preset.binary kb T balance plain = true
[1716] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1717] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1718] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1719] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1720] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1721] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1722] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1723] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1724] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1725] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1726] open  a : i < 65536
[1727] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1728] open  a : Refine.RepShardHeader h hd hv
[1729] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1730] open  a : Refine.RepProof h q pv
[1731] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1732] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1733] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1734] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1735] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1736] open  a : Refine.RepExtListList h pins nv
[1737] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1738] open  ok : Refine.Aggr.FixedWeights.check s = true
[1739] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1740] open  count : Refine.Canon tbl.circuits.size
[1741] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1742] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1743] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true = Except.ok l
[1744] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1745] open  {maxDepth} : ℕ
[1746] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1747] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1748] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1749] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1750] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1751] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1752] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1753] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1754] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1755] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1756] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1757] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1758] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1759] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1760] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1761] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1762] open (local)  a : rom.Valid
[1763] open (local)  a : rom.entries.length ≤ rowCap
[1764] open (local)  a : rows.length ≤ rowCap
[1765] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1766] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1767] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1768] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1769] open (local)  a : kv ∈ p.consts
[1770] open (local)  a : kv ∈ p.blobs
[1771] open (local)  a : kv ∈ p.roles
[1772] open (local)  a : kv ∈ p.trees
[1773] open (local)  a : kv ∈ p.advice
[1774] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1775] open  root : n.1 = CertiFri.P3.Wire.encodeKey kA
[1776] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1777] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1778] open  log : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1779] open (local)  {ap} : AggregatePure.AllowedParams
[1780] open (local)  {w} : AggregatePure.ChildProofWitness
[1781] open (local)  {dig} : StarkWire.Digest32Words
[1782] open (local)  a : AggregateSpec.TreeUsesChild t w
[1783] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1784] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1785] open  {blob} : ByteArray
[1786] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1787] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1788] open  {allow} : StarkWire.ByteList
[1789] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1790] open  canonical : CompressWrapSpec.ValidBytes allow
[1791] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1792] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1793] open  {pre} : ByteArray × ByteArray → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1794] open  {Valid} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1795] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1796] open  {ko} : CertiFri.P3.Digest
[1797] open  {cp} : ByteArray × ByteArray
[1798] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1799] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1800] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (CertiFri.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1801] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1802] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1803] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1804] open (local)  a : cb.size < 2 ^ 35
[1805] open (local)  a : n.2.1.size < 2 ^ 35
[1806] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1807] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1808] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1809] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1810] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1811] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1812] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1813] open (local)  a : evalLeaves = []
[1814] open (local)  a : pCtx.hasAxioms = true
[1815] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1816] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1817] open (local)  a : c₀ ∈ block
[1818] open (local)  addr : IxCCAiur.IxVM.Wire.DigestWords
[1819] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1820] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1821] open (local)  a : p.advice = []
[1822] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1823] open (local)  a : seeds = []
[1824] open (local)  a : IxCCAiur.IxVM.Wire.DigestWords
[1825] open (local)  a : a ∈ seeds
[1826] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1827] open (local)  refClaim : ByteArray
[1828] open (local)  refRoleBytes : ByteArray
[1829] open (local)  refConstBytes : ByteArray
[1830] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1831] open (local)  falseAddr : IxCCAiur.IxVM.Wire.DigestWords
[1832] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1833] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1834] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1835] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.DigestWords), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1836] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1837] open  {entryA} : String
[1838] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1839] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1840] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1841] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1842] open  {pkgBytesV} : ByteArray
[1843] open  {srcBytesV} : ByteArray
[1844] open  {pinnedPkgV} : ByteArray
[1845] open  {pinnedVkV} : ByteArray
[1846] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1847] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1848] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1849] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1850] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1851] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1852] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1853] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1854] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1855] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1856] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1857] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1858] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1859] open (local)  {tbl} : List ByteArray
[1860] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1861] open (local)  t : AggregatePure.AggrTreeWitness
[1862] open (local)  a : t.rootStep = w
[1863] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1864] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1865] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1866] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1867] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1868] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1869] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1870] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1871] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1872] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1873] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1874] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1875] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1876] open (local)  tbl : List ByteArray
[1877] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1878] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1879] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1880] open  view : IxVM.Refinement.View
[1881] open  hashedBlobs : List ByteArray
[1882] open  refs : List ByteArray
[1883] open  b₀ : Address
[1884] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1885] open  Dep : Address → Address → Prop
[1886] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1887] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1888] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1889] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1890] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1891] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1892] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1893] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1894] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1895] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1896] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1897] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1898] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1899] open  {root} : CertiFri.P3.Digest
[1900] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1901] open  hk : n.1 = CertiFri.P3.Wire.encodeKey k
[1902] open  hd : CertiFri.P3.Wire.decodeKey n.1 = some k
[1903] open  hr : k.preprocessedCommit = some #[root]
[1904] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1905] open (local)  a : kind = 1
[1906] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1907] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1908] open  {s} : AggregatePure.AggrStepWitness
[1909] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1910] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1911] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1912] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1913] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1914] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1915] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1916] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1917] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1918] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1919] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1920] open  hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1921] open  hvV : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1922] open  l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1923] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1924] open (local)  s : AggregatePure.AggrStepWitness
[1925] open (local)  a : raw m = some s
[1926] open (local)  idxV : ℕ
[1927] open (local)  blob : ByteArray
[1928] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1929] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1930] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[1931] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[1932] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[1933] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[1934] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[1935] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[1936] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1937] open  {entryV} : String
[1938] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[1939] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[1940] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1941] open  {ι} : Type
[1942] open  {setup} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K
[1943] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1944] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1945] open  {wt} : ι → CertiFri.P3.DomainSep.KeyedInput → ℕ
[1946] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1947] open  {κ} : ℕ → ℕ → ℝ
[1948] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1949] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1950] open  {A} : Type
[1951] open  adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1952] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1953] open  {W} : ι → ℕ
[1954] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1955] open  hcl : Class A adv root
[1956] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1957] open  depth : ℕ
[1958] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1959] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1960] open  {pA} : CertiFri.Stark.Profile
[1961] open  {pV} : CertiFri.Stark.Profile
[1962] open  {sA} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1963] open  {sV} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1964] open  {tA} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1965] open  {tV} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1966] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1967] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[1968] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[1969] open (local)  i : Bool
[1970] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[1971] open  {pkgBytesF} : ByteArray
[1972] open  {srcBytesF} : ByteArray
[1973] open  {pinnedPkgF} : ByteArray
[1974] open  {pinnedVkF} : ByteArray
[1975] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[1976] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[1977] open  {keyO} : CertiFri.P3.Wire.Key
[1978] open  {sysO} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1979] open  {TO} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1980] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1981] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[1982] open  hsysO : keyO.toSystem = some sysO
[1983] open  hckO : keyO.check = true
[1984] open  hwO : keyO.wireOk = true
[1985] open  hrootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[1986] open  hkcO : Pf.keyChecksOneShardImported pre (CertiFri.P3.Wire.encodeKey keyO) TO false true = true
[1987] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1988] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1989] open (local)  WF : ℕ
[1990] open (local)  WO : ℕ
[1991] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[1992] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[1993] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[1994] open (local)  outF : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[1995] open (local)  outerOut : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[1996] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[1997] open (local)  a : Class (((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[1998] open (local)  WI : Bool → ℕ
[1999] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2000] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2001] open  {vkBytesO} : ByteArray
[2002] open  {keyO} : CertiFri.P3.Wire.ZkKey
[2003] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2004] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2005] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2006] open  hsrcO : LO.base.source = prepO.environment.source
[2007] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2008] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2009] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2010] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2011] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2012] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2013] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some keyO
[2014] open  hTO : CertiFri.Exec.Stark.fixedTraceOkZk sysO TO = true
[2015] open  hRootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2016] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2017] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2018] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2019] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2020] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2021] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (CertiFri.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2022] open (local)  a : Class ((CertiFri.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2023] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2024] open  vkDigest : Address
[2025] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2026] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2027] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2028] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2029] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2030] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2031] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2032] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2033] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2034] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2035] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2036] open (local)  i : Fin 7
[2037] open (local)  i : Fin (7 + 1)
[2038] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2039] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2040] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2041] open (local)  hopOut : Fin (7 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2042] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2043] open (local)  a : Class (((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2044] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2045] open  {Node} : Type
[2046] open  {NS} : ℕ
[2047] open  hS : setup.QueryBound NS
[2048] open  V : Ix.Cert.Aggr.Recursion.RomVerifier CertiFri.P3.ByteOracle.ByteAns Node
[2049] open  root : K × A → Node
[2050] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2051] open  hcol : Refine.Range.Collision xs
[2052] open (local)  a : e₁.fst = e₂.fst
[2053] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2054] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2055] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2056] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2057] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2058] open  hlen : cb.size < 2 ^ 35
[2059] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2060] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2061] open (local)  a : x = vkA
[2062] open (local)  a : x = cb
[2063] open  {leafOd} : StarkWire.Digest32Words
[2064] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2065] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2066] open  hfit : leafNode.2.2.size < 2 ^ 40
[2067] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2068] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2069] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2070] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2071] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2072] open (local)  a : (read m).isSome = true
[2073] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2074] open (local)  {d} : ℕ
[2075] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2076] open (local)  {od} : StarkWire.Digest32Words
[2077] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2078] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2079] open  {bytesV} : ByteArray
[2080] open  {equationsV} : Json
[2081] open  {rootsV} : List String
[2082] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2083] open  {limitsV} : Ix.Kernel.Admission.Limits
[2084] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2085] open  {frV} : IxCC.AiurBackend.Driver.Front
[2086] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2087] open  {envV?} : Option IxCC.Ixon.V3.Env
[2088] open  {rootIdxV} : ℕ
[2089] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2090] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2091] open  {fuelEraseV} : Bool
[2092] open  {fuelEraseMinV} : ℕ
[2093] open  {deadFieldEraseV} : Bool
[2094] open  {constFoldV} : Bool
[2095] open  {partialEvalTargetedV} : Bool
[2096] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2097] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true = Except.ok lV
[2098] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2099] open  {manifestRootV} : IxCC.Src.CId
[2100] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2101] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2102] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2103] open  {bindSlopeV} : ℕ
[2104] open  {bindSlackV} : ℕ
[2105] open  {maxDepthV} : ℕ
[2106] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2107] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2108] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2109] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2110] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2111] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2112] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2113] open  hsysA : kA.toPinnedSystem = some sysA
[2114] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2115] open  hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true
[2116] open  hTA : CertiFri.Exec.Stark.fixedTraceOk sysA TA = true
[2117] open  {BF} : CertiFri.Stark.BatchBounds
[2118] open  {BV} : CertiFri.Stark.BatchBounds
[2119] open  {BA} : CertiFri.Stark.BatchBounds
[2120] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2121] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2122] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2123] open  {BO} : CertiFri.Stark.BatchBounds
[2124] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2125] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2126] open  hplainCO : CertiFri.Stark.Admissible.constraintsPlainOk sysO = true
[2127] open  hTO : CertiFri.Exec.Stark.fixedTraceOk sysO TO = true
[2128] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2129] open (local)  s₀ : CertiFri.P3.Digest
[2130] open (local)  {fslots} : ℕ
[2131] open (local)  {slots} : ℕ
[2132] open (local)  {width} : ℕ
[2133] open (local)  _hfslots : 32 ≤ fslots
[2134] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2135] open (local)  _hwidth : 32 ≤ width
[2136] open (local)  {W_aux} : Type
[2137] open (local)  [inst] : Fintype W_aux
[2138] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2139] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2140] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2141] open (local)  _hψ0 : CertiFri.Qrom.IsUnitState ψ0
[2142] open (local)  {Q} : ℕ
[2143] open (local)  {NvF} : ℕ
[2144] open (local)  {NvV} : ℕ
[2145] open (local)  {NvA} : ℕ
[2146] open (local)  {NvO} : ℕ
[2147] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2148] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2149] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2150] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2151] open (local)  _hNvF : BF.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2152] open (local)  _hNvV : BV.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2153] open (local)  _hNvA : BA.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2154] open (local)  _hNvO : BO.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2155] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2156] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2157] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2158] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2159] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2160] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2161] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2162] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2163] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2164] open (local)  m : ℕ
[2165] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2166] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2167] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2168] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2169] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2170] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2171] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.BatchBounds
[2172] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2173] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2174] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2175] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2176] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2177] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2178] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2179] open (local)  {advU} : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2180] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2181] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2182] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2183] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2184] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2185] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2186] open (local)  attemptV : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2187] open (local)  attemptO : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2188] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2189] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2190] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2191] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2192] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2193] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2194] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2195] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2196] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2197] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2198] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2199] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2200] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2201] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2202] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2203] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2204] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2205] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2206] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2207] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2208] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2209] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2210] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2211] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2212] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2213] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true = Except.ok lV
[2214] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2215] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2216] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2217] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2218] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2219] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2220] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2221] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2222] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2223] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2224] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2225] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2226] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2227] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2228] open (local)  _hAdvU : ∀ (d : CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU d k)
[2229] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2230] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2231] open (local)  attemptBind : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2232] open (local)  attemptShard : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2233] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2234] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2235] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2236] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2237] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2238] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2239] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2240] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2241] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2242] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2243] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2244] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2245] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2246] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2247] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2248] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2249] open  {rA} : CertiFri.P3.Digest
[2250] open  hkey : kA.preprocessedCommit = some #[rA]
[2251] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (CertiFri.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2252] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2253] open (local)  a : x = CertiFri.P3.Wire.encodeKey kA
[2254] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2255] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2256] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2257] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2258] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2259] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2260] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2261] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2262] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2263] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2264] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv vk) WO
[2265] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2266] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2267] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2268] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2269] open  {pre} : CertiFri.Stark.HidingPreset
[2270] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2271] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2272] open  hwO : keyO.key.wireOk = true
[2273] open  hrwO : keyO.randomizerWidth < 65536
[2274] open  hmlO : keyO.minLogDegree < 65536
[2275] open  hrootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2276] open  hkcO : Pf.zkKeyChecksSingleImported pre (CertiFri.P3.Wire.encodeZkKey keyO) TO false true = true
[2277] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2278] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2279] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[2280] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2281] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2282] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2283] open (local)  keyO : CertiFri.P3.Wire.Key
[2284] open (local)  sysO : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2285] open (local)  TO : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2286] open (local)  a : CertiFri.P3.Wire.decodeKey vkBytes = some keyO
[2287] open (local)  a : keyO.toSystem = some sysO
[2288] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2289] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2290] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2291] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2292] open  Vview : IxVM.Refinement.View
[2293] open  seeds : List Address
[2294] open  AxHolds : Address → Address → Prop
[2295] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2296] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2297] open  LiteralClassOf : Address → Address → Prop
[2298] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2299] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2300] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2301] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2302] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2303] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2304] open  shardCount : ℕ → ℕ
[2305] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2306] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2307] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2308] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2309] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some keyO
[2310] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2311] open  hTO : CertiFri.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2312] open  hRootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[2313] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2314] open  {rejectInactive} : Bool
[2315] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2316] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2317] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2318] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2319] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2320] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2321] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (CertiFri.P3.Wire.encodeKey kV) = Except.ok progA
[2322] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2323] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2324] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => CertiFri.Exec.Stark.SAttemptPrunedZk.preamble (CertiFri.P3.CompactZkTransfer.compactZkSingleOf (CertiFri.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2325] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2326] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2327] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2328] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2329] open (local)  i : Fin 0
[2330] open (local)  predKey : ByteArray
[2331] open (local)  hsz : predKey.size < 2 ^ 64
[2332] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2333] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2334] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2335] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2336] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2337] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2338] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2339] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2340] open (local)  cb : Fin (0 + 1) → ByteArray
[2341] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2342] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2343] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2344] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2345] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2346] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2347] open  {view} : IxVM.Refinement.View
[2348] open  {hashedBlobs} : List ByteArray
[2349] open  {refs} : List ByteArray
[2350] open  {b₀} : Address
[2351] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2352] open  {Dep} : Address → Address → Prop
[2353] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2354] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2355] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2356] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2357] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2358] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2359] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2360] open (local)  cb : Fin (7 + 1) → ByteArray
[2361] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2362] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2363] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2364] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2365] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2366] open  {m} : ℕ
[2367] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2368] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2369] open (local)  i : Fin m
[2370] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2371] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2372] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2373] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2374] open (local)  vkDig : Fin (m + 1) → ByteArray
[2375] open (local)  cb : Fin (m + 1) → ByteArray
[2376] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2377] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2378] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2379] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2380] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2381] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2382] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2383] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2384] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2385] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2386] open (local)  _hQA : (Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2387] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2388] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2389] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2390] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2391] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2392] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2393] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2394] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2395] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2396] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2397] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2398] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2399] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2400] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2401] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2402] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2403] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2404] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2405] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2406] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2407] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2408] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2409] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2410] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2411] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2412] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2413] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2414] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2415] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ CertiFri.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2416] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2417] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2418] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2419] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2420] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2421] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2422] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2423] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2424] open (local)  _hQV : (Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2425] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2426] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2427] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2428] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2429] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2430] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2431] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2432] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2433] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2434] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2435] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2436] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2437] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2438] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2439] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2440] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2441] open (local)  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2442] open (local)  {Nv} : ℕ
[2443] open (local)  _hQ : (Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2444] open (local)  _hNv : B.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2445] open (local)  attempt : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2446] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2447] open  {B} : CertiFri.Stark.BatchBounds
[2448] open (local)  _hQ : Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2449] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2450] open (local)  attemptB : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2451] open (local)  attemptA : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2452] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2453] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2454] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2455] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2456] open  {q} : ℕ
[2457] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2458] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2459] open  {δ} : ℝ
[2460] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2461] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (CertiFri.Oracle.OracleComp.run H G.keygen) p
[2462] open  {q'} : ℕ
[2463] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2464] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2465] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2466] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2467] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2468] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2469] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2470] open  {budget} : ℕ
[2471] open  {κ} : ℝ
[2472] open  {ε} : ℝ
[2473] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2474] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2475] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2476] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2477] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2478] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2479] open  cost : c.total q ≤ n
[2480] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2481] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2482] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2483] open  loss : δ + ε ≤ κ
[2484] open  vk₀ : CertiFri.P3.Wire.Key
[2485] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2486] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2487] open (local)  q' : ℕ
[2488] open (local)  δ : ℝ
[2489] open (local)  a : δ < 1
[2490] open  m : ℕ
[2491] open  hm2 : 2 ≤ m
[2492] open  hdvd : m ∣ 2 ^ 32
[2493] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2494] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2495] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2496] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2497] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2498] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2499] open  queries : n ^ 2 ≤ 2 ^ 125
[2500] open  err : δ < 1 / 512
[2501] open (local)  q : ℕ
[2502] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2503] open  V : Type u_1
[2504] open  {keyL} : CertiFri.P3.Wire.Key
[2505] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2506] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2507] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2508] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2509] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2510] open  fixed : cL.sys.FixedOk
[2511] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk cL.sys = true
[2512] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2513] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2514] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2515] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2516] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2517] open  cap : n ≤ 2 ^ 64
[2518] open  costL : cL.total Q ≤ n
[2519] open  costO : cO.total Q ≤ n
[2520] open  d : Ix.Cert.IxVMBridge.Digest8
[2521] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2522] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2523] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2524] open  queries : n ^ 2 ≤ 2 ^ 127
[2525] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2526] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2527] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2528] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2529] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2530] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2531] open  cap : n ^ 2 ≤ 2 ^ 123
[2532] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2533] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2534] open  queries : n ≤ 2 ^ 61
[2535] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2536] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2537] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2538] open  fixed : c.sys.FixedOk
[2539] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk c.sys = true
[2540] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2541] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2542] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2543] open  fit : c.Fits budget
[2544] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2545] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2546] open  cost : c.total budget ≤ n
[2547] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2548] open  err : κ < 1 / 512
[2549] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2550] open  cost : c.total Q ≤ n
[2551] open  {tot} : ℝ
[2552] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2553] open  hsys : key.toPinnedSystem = some c.sys
[2554] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2555] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2556] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2557] open  queries : n ≤ 2 ^ 60
[2558] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2559] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2560] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2561] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2562] open  PO : CertiFri.Stark.Profile
[2563] open  {kO} : CertiFri.P3.Wire.Key
[2564] open  {d₀O} : CertiFri.P3.Digest
[2565] open  hwO : kO.wireOk = true
[2566] open  hckO : kO.check = true
[2567] open  hksO : kO.toSystem = some sysO
[2568] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2569] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2570] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2571] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2572] open  hmO : outerProg.Matches prepO
[2573] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2574] open  hfindO : prepO.find? outerProg.entry = some selO
[2575] open  hresO : selO.resolved.name = outerProg.entry
[2576] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2577] open (local)  _hfslots : max 32 (CertiFri.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2578] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2579] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2580] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2581] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2582] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2583] open (local)  _hNvO : CertiFri.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2584] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2585] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2586] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2587] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2588] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2589] open  {kO} : CertiFri.P3.Wire.ZkKey
[2590] open  hwO : kO.key.wireOk = true
[2591] open  hrwO : kO.randomizerWidth < 65536
[2592] open  hmlO : kO.minLogDegree < 65536
[2593] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2594] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2595] open (local)  _hfslots : max 32 CertiFri.Stark.defaultTensorChallengeCap ≤ fslots
[2596] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2597] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2598] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2599] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2600] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2601] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2602] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2603] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2604] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2605] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2606] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2607] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2608] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2609] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2610] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2611] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2612] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2613] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2614] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2615] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2616] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2617] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2618] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2619] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2620] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2621] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2622] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2623] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2624] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2625] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2626] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2627] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2628] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2629] open  {PO} : CertiFri.Stark.Profile
[2630] open  preO : CertiFri.Stark.Preset
[2631] open  hpreO : preO = CertiFri.Stark.Preset.balanced ∨ preO = CertiFri.Stark.Preset.fast ∨ preO = CertiFri.Stark.Preset.ultraZk
[2632] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some kO
[2633] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2634] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2635] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2636] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2637] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2638] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2639] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2640] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2641] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2642] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2643] open  preO : CertiFri.Stark.HidingPreset
[2644] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some kO
[2645] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2646] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2647] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2648] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2649] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2650] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2651] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2652] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2653] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2654] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2655] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2656] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2657] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2658] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2659] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2660] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2661] open  hTF : CertiFri.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2662] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2663] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2664] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2665] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2666] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2667] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2668] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2669] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2670] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2671] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2672] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2673] open  {extNames} : Fin (m + 1) → String
[2674] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2675] open  {pres} : Fin (m + 1) → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2676] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2677] open  vkDig : Fin (m + 1) → ByteArray
[2678] open  cb : Fin (m + 1) → ByteArray
[2679] open  hvk0 : (vkDig 0).size = 32
[2680] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2681] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2682] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2683] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2684] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2685] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2686] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2687] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2688] open (local)  i : Fin (m + 1)
[2689] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (Address.blake3Pure (cb i)).hash
[2690] open (local)  a : cb = cb✝ i
[2691] open  {fuels} : Fin k → ℕ
[2692] open  {extNames} : Fin k → String
[2693] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2694] open  {pres} : Fin k → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2695] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2696] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2697] open  vkDig : Fin k → ByteArray
[2698] open  cb : Fin k → ByteArray
[2699] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2700] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2701] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2702] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2703] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2704] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2705] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (Address.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, CertiFri.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = CertiFri.Stark.Preset.balanced ∨ pre = CertiFri.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ CertiFri.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ CertiFri.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ CertiFri.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (CertiFri.P3.Wire.encodeMessages #[]) pb = true
[2706] open (local)  i : Fin k
[2707] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2708] open (local)  i : Fin 3
[2709] open (local)  i : Fin (3 + 1)
[2710] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2711] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2712] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2713] open (local)  hopOut : Fin (3 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2714] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2715] open (local)  a : Class (((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2716] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2717] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2718] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2719] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2720] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2721] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2722] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2723] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2724] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2725] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2726] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2727] open (local)  hopOut : Fin (m + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2728] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2729] open (local)  a : Class (((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2730] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2731] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2732] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2733] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2734] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2735] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2736] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2737] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2738] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2739] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2740] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2741] open  {TF} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2742] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2743] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2744] open  {JointFails} : ByteArray → (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2745] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2746] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2747] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2748] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2749] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2750] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2751] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2752] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2753] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2754] open (local)  pins : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2755] open (local)  vkDig : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2756] open (local)  cb : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2757] open (local)  rootSpec : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2758] open  {InnerFails} : (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2759] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2760] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2761] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2762] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2763] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2764] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2765] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2766] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2767] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2438
[2768] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[2769] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 47127817145548800
[2770] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2771] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2772] open (local)  a : rows.length ≤ 2 ^ 39
[2773] open  hsz : key.size < 2 ^ 64
[2774] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2775] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2776] open  key : ByteArray
[2777] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2778] open  hm : Refine.Outer.NarrowCW.Matches prep
[2779] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2780] open  hsrc : LO.base.source = prep.environment.source
[2781] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2782] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2783] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2784] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2785] open  {pre} : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2786] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2787] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2788] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2789] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2790] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2791] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2792] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2793] open (local)  i : Fin 8
[2794] open  {predKey} : ByteArray
[2795] open  hsz : predKey.size < 2 ^ 64
[2796] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2797] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2798] open  {T} : CertiFri.P3.FixedKeygen.FixedTrace CertiFri.P3.Goldilocks
[2799] open  hsrc : L.base.source = prep.environment.source
[2800] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2801] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2802] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2803] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2804] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2805] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2806] open  hname : R.name = sel.resolved.name
[2807] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2808] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2809] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2810] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2811] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2812] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2813] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2814] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2815] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2816] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2817] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2818] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2819] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2820] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2821] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2822] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2823] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2824] open  h64 : Refine.Lenient.SampleBound 64 calls
[2825] open  cb₀ : ByteArray
[2826] open  hcb₀ : cb₀.size < 2 ^ 35
[2827] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb₀) = b
[2828] open (local)  a : cb = cb₀
[2829] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2830] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2831] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2832] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2833] open  vkDig₀ : ByteArray
[2834] open  hvk32 : vkDig₀.size = 32
[2835] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig
[2836] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
[2837] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2838] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2839] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2840] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2841] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2842] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2843] open  {x} : MultiStark.F
[2844] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2845] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2846] open (local)  a : ZMod.val x = 0
[2847] open  {ms} : StarkWire.BatchMessageList
[2848] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2849] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2850] open  {ws} : StarkWire.NatList
[2851] open  {wv} : Aiur.SourceValue MultiStark.F
[2852] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2853] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2854] open  weights : Refine.RepNatList h ws wv
[2855] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2856] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2857] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2858] open  {name} : String
[2859] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2860] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2861] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2862] open  hk : CertiFri.P3.Wire.decodeKey kb = some k
[2863] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2864] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2865] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2866] open  {kb'} : ByteArray
[2867] open  {cb'} : ByteArray
[2868] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2869] open  changed : CertiFri.P3.Wire.decodeClaims cb ≠ CertiFri.P3.Wire.decodeClaims cb'
[2870] open  {r0} : ℕ
[2871] open  {r1} : ℕ
[2872] open  {r2} : ℕ
[2873] open  {r3} : ℕ
[2874] open  {r4} : ℕ
[2875] open  {r5} : ℕ
[2876] open  {r6} : ℕ
[2877] open  {r7} : ℕ
[2878] open  {s0} : ℕ
[2879] open  {s1} : ℕ
[2880] open  {s2} : ℕ
[2881] open  {s3} : ℕ
[2882] open  {s4} : ℕ
[2883] open  {s5} : ℕ
[2884] open  {s6} : ℕ
[2885] open  {s7} : ℕ
[2886] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2887] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2888] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2889] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2890] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2891] open (local)  a : CertiFri.P3.Wire.PinnedBatch
[2892] open (local)  S : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2893] open (local)  a : CertiFri.P3.Wire.decodeBatchPinned pb = some a
[2894] open (local)  a : k.toPinnedSystem = some S
[2895] open  {dV} : StarkWire.Digest32Words
[2896] open  {dA} : StarkWire.Digest32Words
[2897] open  {len} : ℕ
[2898] open  {rowsK} : ℕ
[2899] open  {rowsP} : ℕ
[2900] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2901] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2902] open  hkb : kb.size ≤ 8 * rowsK + 7
[2903] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2904] open  hpb : pb.size ≤ 8 * rowsP + 7
[2905] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2906] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2907] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2908] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2909] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
