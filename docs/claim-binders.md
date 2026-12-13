# Claim binder inventory

499 theorems, 43605 binder occurrences.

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
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 370, 384–387, 327, 388–392, 363, 393–454, 453, 455, 453, 456, 453, 457–459, 453, 460, 458–459, 461–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 480–481, 483, 485–490
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 370, 384–387, 327, 388–392, 363, 393–397, 491–492, 400–422, 493, 424–454, 453, 455, 453, 456, 453, 457–459, 453, 460, 458–459, 461–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 480–481, 483, 485–490
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 370, 494–509, 363–364, 510, 421, 511, 144, 512–515, 139–141, 145, 516–537, 392, 538–544, 427–436, 159, 545–558, 150, 559–575, 55, 576–591, 441–452, 592–597, 453–454, 453, 455, 453, 456, 453, 457–459, 453, 460, 458–459, 461–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 480–481, 483, 485–490
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 346, 324, 598, 135, 599–609
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 610–614, 509, 615–617, 364, 618–655
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 397, 656, 54, 627–629, 657–660, 637–639, 661–662, 529, 663–669, 667, 670–675, 669, 676–683
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 610–612, 614, 509, 615–617, 364, 618–629, 684, 631–639, 685–686, 642, 687–690, 647–651, 691–693
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 397, 694–706, 704–705, 707–708, 695–706, 704–705, 707–708
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 397, 656, 54, 627–629, 657–658, 694, 660, 637–639, 661–662, 529, 663–666, 685, 709, 642, 710–711, 689–690, 647, 712–718
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 610–612, 614, 509, 615, 719, 356, 524, 369, 627–628, 720–731
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 397, 732, 695–706, 704–705, 707–708, 695–706, 704–705, 707–708
* `IxCC.Correct.Ep1Bridge.verify_sound` — 733–737, 327, 738–748, 745, 749–752, 294–295, 741–746, 753–759, 294–295, 760, 299–300
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 761, 54, 762, 574–575, 763–764, 144, 765–767, 246, 232, 768, 193, 769–774, 190, 263, 189, 247–248, 775–780, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 55, 761, 54, 762, 574–575, 763–764, 144, 765–767, 246, 232, 768, 193, 769–774, 190, 263, 189, 247–248, 775–778, 785–786, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 370, 787–833, 53, 834–855, 6, 79, 856, 81, 223, 857–862
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 370, 863–864, 787–816, 865–866, 819–833, 53, 834–850, 867–868, 853–855, 6, 79, 856, 81, 223, 857–862
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–782
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 659, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–782
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–782
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 659, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–782
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–782
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 659, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–782
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 659, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 659, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 659, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 346, 324, 55, 891, 761, 54, 892–893, 574–575, 763–764, 766, 874, 144, 894, 767, 246, 232, 768, 193, 769–771, 895, 878, 190, 263, 189, 247–248, 775, 879–881, 896–897, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890
* `IxVM.Refinement.Endpoint.circuitComposed` — 144, 898–900, 141, 901–902, 145, 903–920, 176, 921, 178
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 144, 898–900, 141, 901–902, 145, 903–920, 176, 921, 178
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 144, 898–900, 141, 901–902, 145, 903–920, 176, 921, 178
* `Refine.Aggr.ChildObserved.single` — 922–924, 656, 925–932, 931, 933–937, 934–939, 936, 940, 936, 940–942, 931, 943–945, 931, 946–948, 936, 949–953, 934, 954, 936–937, 955–960, 944, 961, 955, 962, 944, 963–965, 959, 966, 944, 961, 964, 967, 959, 966, 944, 961, 964, 968, 959, 966, 944, 961, 964, 969, 959, 966, 944, 961
* `Refine.Aggr.FixedActive.result` — 970–977, 924, 978–982
* `Refine.Aggr.FixedAllowed.entry_blob` — 983–1000, 924, 1001–1031
* `Refine.Aggr.FixedBatch.body` — 970, 1032–1034, 924, 1035, 979, 1036–1044, 1043, 1045, 1043, 1046, 1043, 1047, 1043, 1048, 1043, 1049, 1043, 1050, 1043, 1051
* `Refine.Aggr.FixedBatch.calculations` — 970, 922, 1032, 924, 978–979, 1052–1053
* `Refine.Aggr.FixedBatch.canonical` — 922, 1054, 1032, 1055–1058
* `Refine.Aggr.FixedBatch.canonical_size` — 1059, 1032, 1060
* `Refine.Aggr.FixedBatch.entry` — 970, 1061, 923, 1054, 924, 1035, 979, 1036–1037, 1062, 929–932, 931, 933–937, 934–939, 936, 940, 936, 940–942, 931, 943–945, 931, 946–948, 936, 949–953, 934, 954, 936–937, 955–960, 944, 961, 955, 962, 944, 963–965, 959, 966, 944, 961, 964, 967, 959, 966, 944, 961, 964, 968, 959, 966, 944, 961, 964, 969, 959, 966, 944, 961, 1063–1065, 1043, 1066–1068, 1043, 1069
* `Refine.Aggr.FixedBatch.extract` — 970, 922, 1070, 54, 1071–1072, 984, 1073–1074, 924, 1035, 979, 1075–1079, 1043–1044, 1043, 1045, 1043, 1046, 1043, 1047, 1043, 1048, 1043, 1049, 1043, 1050, 1043, 1051, 1043, 1066, 1063–1065, 1080–1082, 1043, 1069, 1083–1087
* `Refine.Aggr.FixedBatch.pinned` — 922, 1054, 1032, 971, 1055–1058, 1088–1091
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 922, 971, 1092–1093
* `Refine.Aggr.FixedBinding.bridge` — 970, 1061, 1072, 983–984, 1073, 923–924, 978–979, 1094–1098, 1079, 1043, 1099
* `Refine.Aggr.FixedBinding.catalog` — 970, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1097, 1101, 1079, 1043, 1102, 1043, 1103
* `Refine.Aggr.FixedBinding.cross` — 970, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1097, 1104, 1079, 1043, 1102, 1043, 1103
* `Refine.Aggr.FixedBinding.discharge` — 970, 1105, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1097, 1106, 1079, 1043, 1102, 1043, 1103
* `Refine.Aggr.FixedBinding.dynamic` — 970, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1097, 1107, 1079, 1043, 1108, 1043, 1099, 1043, 1099
* `Refine.Aggr.FixedBinding.eval` — 970, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1097, 1109, 1079, 1043, 1102, 1043, 1103
* `Refine.Aggr.FixedBudget.extract` — 970, 922, 971, 1070, 54, 1071–1072, 984, 1073–1074, 924, 1035, 979, 1110–1111, 1088, 1090, 1076–1079, 1043–1044, 1043, 1045, 1043, 1046, 1043, 1047, 1043, 1048, 1043, 1049, 1043, 1050, 1043, 1051, 1043, 1066, 1063–1065, 1112, 1087
* `Refine.Aggr.FixedBudget.result` — 970, 922, 971, 1032, 924, 978, 1113, 979, 1114–1115, 1111, 1088, 1116, 1040, 1117–1119
* `Refine.Aggr.FixedChallenge.transcript` — 922, 1054, 971, 1032, 970, 1120, 1111, 1088, 1056, 1121, 1057, 1117, 1122–1125, 924, 978, 1113, 1126–1134, 1118, 1135–1137
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1138–1143, 45, 1144–1147, 61, 1148–1154
* `Refine.Aggr.FixedChildBridge.of_leaf` — 922, 1155–1157, 47–48, 1158, 823, 1159–1163, 1087, 1164
* `Refine.Aggr.FixedChildBridge.of_recursive` — 922, 45, 1155–1157, 47–48, 1165–1166, 1159, 61, 1167–1175
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1138–1143, 1166, 45, 1156–1157, 1146–1147, 1176–1179
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 304, 1054, 1059, 1180–1183
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 304, 1054, 1059, 1180–1182, 1184
* `Refine.Aggr.FixedClaims.leaf` — 924, 1185–1186, 1035, 979, 1187, 923, 1188, 970, 54, 1054, 1074, 1189–1194, 1077, 1195–1203
* `Refine.Aggr.FixedClaims.recursive` — 924, 1185–1186, 1035, 979, 1187, 923, 1188, 970, 1155–1156, 1204, 1071, 1205–1206, 1074, 1207–1208, 1189–1190, 1209–1212, 1191–1192, 1213–1214, 1193, 1037, 1194, 1215–1220, 1200, 1221–1228, 1086, 1229–1230
* `Refine.Aggr.FixedComp.result` — 970, 1231–1232, 924, 1035, 979, 1233–1254, 923, 1255–1258
* `Refine.Aggr.FixedDispatch.leaf` — 970, 1061, 1071, 924, 1035, 979, 54, 1072, 984, 1073–1074, 1259–1260, 1194, 1077, 1261–1262, 1043, 1263, 1063–1065, 1043, 1069
* `Refine.Aggr.FixedDispatch.recursive` — 970, 1155–1156, 1071, 1074, 924, 1035, 979, 1259, 1037, 1194, 1215–1217, 1264–1266, 1086, 1229–1230
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267, 1157, 979, 1268–1269, 1043, 1108, 1043, 1099
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 970, 922, 45, 1155–1157, 979, 47–48, 1165, 1158, 1166, 823, 1159, 61, 1160, 1167, 1161, 1168–1169, 1162, 1170–1171, 1270–1271, 1173, 1087, 1164, 1174–1175
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 970, 1157, 979, 1272–1274, 1043, 1108, 1043, 1099, 1275–1276
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1277–1279
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267, 1157, 1280, 1268, 1281–1283
* `Refine.Aggr.FixedEntry.result` — 970, 1073, 1100, 923–924, 978–979, 1284–1285, 1043, 1099
* `Refine.Aggr.FixedEval.result` — 970, 1286–1287, 1238, 1288–1292, 923–924, 1035, 979, 1293–1296
* `Refine.Aggr.FixedExecution.calls` — 970, 922, 1054, 971, 1032, 979, 1297, 1111, 1088, 1298, 1117, 1079, 1299–1300
* `Refine.Aggr.FixedExecution.extract` — 970, 922, 971, 1070, 54, 1071–1072, 984, 1073–1074, 924, 1035, 979, 1297, 1111, 1088, 1090, 1076–1079, 1043–1044, 1043, 1045, 1043, 1046, 1043, 1047, 1043, 1048, 1043, 1049, 1043, 1050, 1043, 1051, 1043, 1066, 1063–1065, 1301–1302, 1087
* `Refine.Aggr.FixedFingerprint.result` — 970, 1287, 1238, 1288, 1303, 1286, 656, 1304–1308, 923–924, 978–979, 1309–1312, 1295, 1313–1316
* `Refine.Aggr.FixedInputs.pull` — 970–971, 1286, 1317, 924, 978, 1074, 979, 1318–1322
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 970, 924, 1035, 1132, 923, 1070, 1323–1326
* `Refine.Aggr.FixedLimbs.result` — 970, 1327, 924, 978, 1074, 979, 1328–1329
* `Refine.Aggr.FixedLoader.load_sys_one` — 1061, 1072, 923–924, 1035, 979, 1330, 1262, 1331–1332
* `Refine.Aggr.FixedLogup.result` — 970, 1286, 1303, 656, 1333–1334, 1287, 1238, 1243, 1335–1336, 1305, 924, 1245–1254, 1337, 1290, 1338, 1255, 1339–1353, 923, 1035, 979, 1354–1361
* `Refine.Aggr.FixedLookup.lookup` — 970–971, 1286, 1317, 924, 978, 1074, 979, 1362, 1320–1321, 1363
* `Refine.Aggr.FixedMaps.circuit` — 970, 924, 978, 1074, 979, 1317, 971, 1364–1366
* `Refine.Aggr.FixedMeta.read` — 970–972, 1317, 1233, 924, 978–979, 1074, 1367–1379, 1366, 1380–1390
* `Refine.Aggr.FixedNode.circuit` — 970–972, 1317, 1233, 924, 978, 1074, 979, 1391, 1379, 1366
* `Refine.Aggr.FixedNode.reads` — 970–971, 1286–1287, 1392–1393, 1317, 924, 978, 1074, 979, 1394–1395
* `Refine.Aggr.FixedOodLoop.result` — 970–971, 1396–1408, 1241, 1239–1240, 1243, 1409–1410, 1247, 1253, 1411–1420, 923–924, 1035, 1132, 1421–1437
* `Refine.Aggr.FixedPair.pair` — 970, 1438–1439, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1440–1441, 1079, 1043, 1102, 1043, 1103
* `Refine.Aggr.FixedPair.structural` — 970, 1438–1439, 1061, 1072, 983–984, 1073, 1100, 923–924, 978–979, 1440, 1442, 1079, 1043, 1102, 1043, 1103
* `Refine.Aggr.FixedPair.wrap` — 970, 1105, 1061, 1072, 983–984, 1073, 923–924, 978–979, 1443, 1440, 1444, 1043, 1099, 1276, 1445–1447
* `Refine.Aggr.FixedParent.child` — 970, 922, 971, 1155–1156, 1071, 1074, 924, 978–979, 1448, 1111, 1088, 1090, 1449–1455, 1079, 1299
* `Refine.Aggr.FixedParent.covered_miss_le` — 121, 1456, 26, 1457
* `Refine.Aggr.FixedParent.extract` — 970, 922, 971, 1156–1157, 924, 978–979, 923, 1458, 1448, 1111, 1088, 1090, 1453, 1459–1460, 1079, 1299, 1043, 1099, 1461–1464
* `Refine.Aggr.FixedParent.of_replay` — 970, 922, 971, 1156–1157, 924, 978, 923, 979, 1465–1466, 1043, 1099, 1461–1464
* `Refine.Aggr.FixedPinLoop.result` — 970, 972–973, 1467–1468, 1113, 1469, 923–924, 978–979, 1470–1475
* `Refine.Aggr.FixedPinRows.result` — 970–973, 1476, 974, 1477, 975, 1127, 924, 978–979, 1478–1481
* `Refine.Aggr.FixedPolicy.extract` — 970, 922, 971, 1070, 54, 1071–1072, 984, 1073–1074, 924, 1035, 979, 1482, 1111, 1088, 1090, 1076–1079, 1043–1044, 1043, 1045, 1043, 1046, 1043, 1047, 1043, 1048, 1043, 1049, 1043, 1050, 1043, 1051, 1043, 1066, 1063–1065, 1081, 1483, 1087
* `Refine.Aggr.FixedPolicy.tableFacts` — 970–971, 979, 1032, 924, 978, 922, 1484, 1037, 1055, 1088, 1485, 1052
* `Refine.Aggr.FixedPolicy.widths` — 970–971, 979, 1032, 924, 978, 1486, 1040, 1052, 1487
* `Refine.Aggr.FixedPrep.merkle` — 970, 924, 978, 1188, 979, 1488–1490
* `Refine.Aggr.FixedPrep.result` — 970, 924, 978, 1188, 979, 1488–1490
* `Refine.Aggr.FixedRangeEntry.child` — 970, 1155–1156, 924, 978, 923, 979, 1071, 1491, 1215–1217, 1492, 1265–1266, 1043, 1099, 1086, 1229–1230
* `Refine.Aggr.FixedRangeEntry.join` — 970, 1155–1156, 924, 978, 923, 1100, 979, 1491, 1215–1217, 1493, 1265–1266, 1043, 1494, 1043, 1495, 1043, 1099, 1086, 1229–1230, 1043, 1099, 1086, 1229–1230, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099
* `Refine.Aggr.FixedRangeEntry.leaf` — 970, 924, 978, 923, 1100, 979, 1496–1497, 1323, 1491, 1498–1500, 1265, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099
* `Refine.Aggr.FixedRangeEntry.output` — 970, 924, 978, 923, 1100, 979, 1491, 1501, 1079
* `Refine.Aggr.FixedRangeEntry.root` — 970, 1155–1156, 924, 978, 923, 1100, 979, 1323, 1491, 1498, 1502, 1215–1217, 1503, 1265–1266, 1043, 1494, 1043, 1099, 1086, 1229–1230, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099, 1043, 1099
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 121, 1456, 26, 1457
* `Refine.Aggr.FixedRangeExecution.extract` — 970, 922, 971, 1156–1157, 924, 978, 923, 979, 1504, 1465, 1299, 1043, 1099, 1461–1464
* `Refine.Aggr.FixedRangeExecution.of_replay` — 970, 922, 971, 1156–1157, 924, 978, 923, 979, 1504, 1465–1466, 1043, 1099, 1461–1464
* `Refine.Aggr.FixedRangeLeaf.verify` — 970, 922, 971, 979, 978, 1505–1507, 1190, 1508, 1113, 1126, 1469, 1128–1131, 1509–1510, 1111, 1088, 1511–1518, 1079, 1299, 1519–1521, 1043, 1099, 1043, 1099
* `Refine.Aggr.FixedRangeTree.join` — 922, 971, 1155–1157, 1522–1525, 1523–1533
* `Refine.Aggr.FixedRangeTree.leaf` — 922, 971, 1155–1157, 1534
* `Refine.Aggr.FixedRangeTree.reconstruct` — 922, 971, 1155–1156, 1505, 1535–1544, 1519–1520
* `Refine.Aggr.FixedRangeTree.result` — 922, 971, 1155–1157, 1111, 1088, 1056, 1090, 1545, 1523–1525, 1546–1549, 1173, 1087
* `Refine.Aggr.FixedRecursive.extract_lenient` — 970, 1061, 1204, 1071, 923, 1550, 924, 1207, 1035, 1211–1212, 1551, 1037, 1552–1554, 1226–1227, 1555–1556, 929–932, 931, 933–937, 934–939, 936, 940, 936, 940–942, 931, 943–945, 931, 946–948, 936, 949–953, 934, 954, 936–937, 955–960, 944, 961, 955, 962, 944, 963–965, 959, 966, 944, 961, 964, 967, 959, 966, 944, 961, 964, 968, 959, 966, 944, 961, 964, 969, 959, 966, 944, 961
* `Refine.Aggr.FixedRecursive.extract_pinned` — 970, 1061, 1204, 1071, 923, 1550, 924, 1207, 1035, 1211–1212, 1551, 1037, 1552–1554, 1226–1228, 1555–1557, 1086, 1229
* `Refine.Aggr.FixedRecursive.result` — 970, 1204, 1071, 923–924, 1207, 1035, 1211–1212, 1551, 1155–1156, 1037, 1215, 1218, 1554, 1226–1228, 1555–1556, 1558–1560, 1086, 1229–1230
* `Refine.Aggr.FixedRomPull.result` — 970–971, 1286, 1317, 924, 978, 1074, 979, 1561–1566
* `Refine.Aggr.FixedRoots.facts` — 970–971, 1317, 972, 1233–1234, 1567, 1379, 1568
* `Refine.Aggr.FixedRoots.result` — 970, 1286, 1303, 656, 1287, 1569, 1238, 1288, 1344, 1243, 1411, 1419, 923–924, 978–979, 1570–1571, 1338, 1572–1575, 1295, 1576
* `Refine.Aggr.FixedSamples.bound` — 979, 1577–1580, 923–924, 1035, 1581–1584
* `Refine.Aggr.FixedSamples.covered_failure_le` — 121, 1456, 26, 1457
* `Refine.Aggr.FixedSamples.failure` — 979, 1585, 1065, 1586–1587, 1065, 1588
* `Refine.Aggr.FixedSamples.twoRejected` — 1146, 979, 1589, 1585
* `Refine.Aggr.FixedShard.result` — 656, 970–971, 1396, 1590–1593, 1239–1240, 1594, 1477, 1113, 1595–1599, 1127, 923–924, 1035, 979, 1600–1620
* `Refine.Aggr.FixedShardLoop.shards` — 970, 922, 1054, 1032, 979, 1621, 1298, 1300, 924, 978, 1113, 1469, 1127, 1131, 1128–1130, 1622, 1074, 1132, 1623–1632
* `Refine.Aggr.FixedSplit.result` — 970–972, 1633, 1400, 973, 1477, 924, 978, 976–977, 1469, 1598, 1126, 979, 1634–1640
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 970, 922, 45, 971, 1166, 823, 1267, 1641
* `Refine.Aggr.FixedTraversal.extract_range` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267–1268, 1642–1644, 1157, 1645–1647, 1173, 1648–1653
* `Refine.Aggr.FixedTraversal.extract_tree` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267–1268, 1642–1644, 1157, 1654, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1662–1664
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1665
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 970, 922, 971, 1166, 1666–1670
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1662, 1671–1674, 1043, 1099, 1675, 1519–1520, 1523–1525, 1523–1525, 1676–1681
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267–1268, 1642–1643, 1157, 1682–1683, 1646–1647, 1173, 1087, 1684, 1650–1653
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1662, 1671–1673, 1685–1687, 1043, 1099, 1675
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 922, 47–48, 823, 1157, 1147, 1152
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267–1268, 1642–1644, 1505, 1688–1689
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1662, 1671, 1690–1691
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1662, 1671, 1692
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1166, 1156–1157, 1147, 1693
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1166, 823, 1694, 1156–1157, 1147, 1695
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 970, 922, 45, 971, 1166, 1267, 1642–1644, 1157, 1662, 1671, 1696
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 970, 922, 45, 971, 47–48, 1165, 1158, 1166, 823, 1267–1268, 1642–1643, 1697–1699, 1173
* `Refine.Aggr.FixedVerifiedNode.extract` — 1700, 922, 971, 54, 47–48, 52–53, 50–51, 1138–1143, 1146, 45, 1644, 1701–1704, 1504, 1448, 1111, 1088, 1090, 1705–1706, 593, 1707, 595–597, 1708–1710, 178, 1711–1712, 1043, 1099, 1461–1464
* `Refine.Aggr.FixedVerifier.acceptance` — 970, 922, 1054, 971, 1032, 979, 924, 978, 1297, 1111, 1088, 1090, 1298, 1117, 1079, 1052, 1713, 1299–1300, 1087
* `Refine.Aggr.FixedVerifier.extract` — 970, 922, 971, 1070, 54, 1071–1072, 984, 1073–1074, 924, 1035, 979, 1448, 1111, 1088, 1090, 1076–1079, 1043–1044, 1043, 1045, 1043, 1046, 1043, 1047, 1043, 1048, 1043, 1049, 1043, 1050, 1043, 1051, 1043, 1066, 1063–1065, 1301, 1087
* `Refine.Aggr.FixedVerifier.gates` — 970, 922, 971, 1070, 54, 1071–1072, 984, 1073–1074, 924, 1035, 979, 1448, 1111, 1088, 1090, 1076–1079, 1266, 1714, 233, 1715–1717, 1087, 1718
* `Refine.Aggr.FixedVerifier.ood` — 970–971, 1396, 1719, 1400–1408, 1241, 1239–1240, 1243, 1409–1410, 1247, 1253, 1411–1420, 923–924, 1035, 1132, 1421–1437
* `Refine.Aggr.FixedVerifier.output` — 922, 1054, 1032, 54, 1551, 1074, 1298, 1720–1723
* `Refine.Aggr.FixedVerifier.shards` — 970, 922, 1054, 971, 1032, 979, 924, 978, 1724–1725, 1111, 1088, 1298, 1117, 1079, 1299, 1052, 1726, 1590, 1317, 1592, 1477, 1113, 1469, 1596, 1599, 1597–1598, 1127, 923–924, 978, 1132, 1727, 1623, 1728–1738, 1480, 1739
* `Refine.Aggr.FixedWeights.weights` — 970–971, 979, 924, 1035, 1074, 1740–1744
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1752–1753, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1752–1753, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1752–1753, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 346, 324, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1754–1755, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1752–1753, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890, 861–862
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1752–1753, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890, 861–862
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1752–1753, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890, 861–862
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 346, 324, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 247–248, 775–778, 1754–1755, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890, 861–862
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 829, 1757–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1166, 823, 1644, 1156, 1776, 1643, 43–44, 1159, 1777–1785
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1166, 823, 1644, 1786, 1643, 43–44, 1787–1789, 1780–1785
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1166, 823, 1790, 1644, 1786, 1643, 43–44, 1791–1792, 1789, 1793
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1166, 823, 1644, 1146, 1643, 1794–1800, 1159, 1801, 1777, 1802–1806, 1803–1805, 1807, 1781–1785, 1781–1785, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856–1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856–1868, 74–77, 1869, 1876, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 370, 101–102, 1877, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856–1860, 1863, 1878, 1864–1867, 1173, 1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1863, 1878, 1864–1867, 1173, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 370, 101–102, 1877, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856–1860, 1863, 1878, 1864–1867, 1173, 1868, 74–77, 1869, 1876, 79–91, 88–90, 1871, 1863, 1878, 1864–1867, 1173, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 370, 101–102, 1879, 104, 1880, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 1857–1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 370, 1881–1887, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 1857–1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 370, 1881–1887, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1857–1868, 74–77, 1869, 1876, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 370, 1881–1887, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 1857–1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 346, 324, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856–1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808, 1888, 463, 470–473, 299–300, 475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299–300, 475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299–300, 475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 346, 324, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856–1868, 74–77, 1869, 1876, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808, 1888, 463, 470–473, 299–300, 475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299–300, 475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299–300, 475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856–1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856–1868, 74–77, 1869, 1876, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 1868, 74–77, 1869–1870, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 370, 101–102, 1879, 104, 1880, 49, 45, 47, 50, 52, 61–63, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856, 71–77, 1889, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1879, 67–70, 67–69, 1856, 71–77, 1895, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 370, 123, 101–102, 1896, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856, 71–77, 1895, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 123, 101–102, 67–70, 67–69, 1856, 71–77, 1895, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 370, 101–102, 1897, 104, 1898, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856, 71–77, 1895, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1897, 67–70, 67–69, 1856, 71–77, 1895, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 370, 1881–1887, 49, 45, 47, 50, 52, 61–63, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856, 71–77, 1889, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 1881–1887, 67–70, 67–69, 1856, 71–77, 1895, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 370, 101–102, 1879, 104, 1880, 45, 47, 50, 52, 61–63, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856, 96, 72–77, 1899, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1879, 67–70, 67–69, 1856, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 370, 123, 101–102, 1896, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 123, 101–102, 67–70, 67–69, 1856, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 370, 101–102, 1897, 104, 1898, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1897, 67–70, 67–69, 1856, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 370, 1881–1887, 45, 47, 50, 52, 61–63, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856, 96, 72–77, 1899, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 1881–1887, 67–70, 67–69, 1856, 96, 72–77, 1900, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1644, 1155–1156, 1180, 1901–1907
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1644, 1908
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1644, 47–48, 52–53, 50–51, 1138–1143, 1146, 45, 1701–1703, 1909
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1644, 43–44, 1156–1157, 1910–1915
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1644, 47–48, 52–53, 50–51, 1138–1143, 1146, 45, 43–44, 1701–1703, 1916–1918, 1909, 1919–1921, 1915
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1138–1141, 45, 43–44, 1922–1923, 1701–1703, 1916–1918, 1924–1925, 1925–1927, 1919–1921, 1915, 1928–1929, 87, 1930–1931, 1781–1785
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1156–1157, 1910
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1166, 823, 1156–1157, 43–44, 1932, 1146, 1933, 1643, 1934–1937, 1781–1785
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1166, 43–44, 370, 55, 1938–1939, 828, 831, 874, 829, 1940–1941, 823, 46, 48, 53, 1844–1847, 1942, 1892, 66, 64, 1851, 1893–1894, 494, 1943–1953, 26, 1954–1959, 88–90, 1871, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1644, 1156–1157, 1910
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1644, 1960, 47–48, 1961–1967, 1146, 1968–1972
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1644, 1960, 47–48, 1961, 1968–1969
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 370, 101–102, 1897, 104, 1898, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 6, 71–77, 1989, 79, 1990, 81, 1991–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 370, 123, 101–102, 1896, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 6, 96, 72–77, 2002, 79, 1990, 81, 1991–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1897, 104, 1898, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 6, 71–77, 1989, 79, 1990, 81, 1991, 1993–1994, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 370, 123, 101–102, 1896, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 6, 96, 72–77, 2002, 79, 1990, 81, 1991, 1993–1994, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1897, 104, 1898, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 6, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1989, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 370, 123, 101–102, 1896, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 6, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 2002, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 370, 2026, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 6, 2027–2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 71–77, 1989, 79, 1990, 81, 1991, 1993–1994, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 370, 2026, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 6, 2027–2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 96, 72–77, 2002, 79, 1990, 81, 1991, 1993–1994, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 370, 2026, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 2036–2037, 2027–2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2038–2039, 71–77, 1989, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 370, 2026, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2036–2037, 2027–2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2032, 593, 2033, 595–597, 2034–2035, 2038–2039, 96, 72–77, 2002, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 494, 1952, 2047, 1944, 2048–2050, 1953, 26, 1954, 2051
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 121, 1456, 26, 1457
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 121, 1456, 26, 1457
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 121, 1456, 26, 1457
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1146, 1536, 2052–2054
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 970, 922, 45, 971, 47–48, 53, 1165, 1158, 1166, 823, 1267, 370, 1268, 55, 1938–1939, 828, 831, 874, 829, 1940–1941, 1844–1847, 1942, 1892, 66, 1851, 1893, 2055, 1642–1644, 1157, 1654, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056–2057, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 970, 922, 45, 971, 47–48, 53, 1165, 1158, 1166, 823, 1267, 370, 1268, 55, 1938–1939, 828, 831, 874, 829, 1940–1941, 1844–1847, 1942, 1892, 66, 1851, 1893, 2055, 1795, 1799, 2058, 1054, 2059–2061, 1642–1643, 1157, 2062, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056–2057, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 2063–2064
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 922, 47–48, 53, 823, 370, 55, 1938–1939, 828, 831, 874, 829, 1940–1941, 1844–1847, 1942, 1892, 66, 1160, 1851, 1893, 2055, 2065–2069, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808, 2070, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1833, 2071, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 2072, 1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 2072, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 970, 922, 45, 971, 47–48, 52–53, 50–51, 1138–1141, 1165, 1158, 1166, 823, 1267, 1922–1923, 1268, 62–63, 2073, 1924–1925, 2074, 1925, 2075–2079, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 922, 1054, 1059, 54, 1714, 233, 1715–1716, 1055, 2080, 1720, 1717–1718
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 863, 787–810, 812–815, 865–866, 816, 2119–2124, 1980–1981, 2125–2126, 2006–2012, 2127–2129, 101–102, 1879, 104, 2130–2161
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2119–2124, 2127, 101–102, 1879, 104, 2130–2160, 2162
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2119–2124, 2127, 123, 101–102, 1896, 2131–2160, 2163
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2119–2124, 2127, 101–102, 1897, 104, 2164, 2131–2160, 2165
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2119–2124, 2127, 2131–2148, 2166, 2149, 2167, 2151–2157, 2168, 2159–2160, 2169–2170
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2120, 2123, 2171–2174, 2006–2007, 2175, 2009–2011, 2176–2179, 2131–2135, 2180, 2137–2139, 2181–2183, 2143–2144, 2146, 2184–2186, 2154, 2187–2190
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 2121, 2120, 2124, 2123, 2171–2174, 2006–2007, 2175, 2009–2011, 2176–2179, 101–102, 1879, 104, 2130–2135, 2191, 2137–2139, 2192–2194, 2143–2144, 2147, 2146, 2184, 2195–2197, 2155, 2154, 2187, 2198–2201
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 2121, 2120, 2124, 2123, 2171–2174, 2006–2007, 2175, 2009–2011, 2176–2179, 123, 101–102, 1896, 2131–2135, 2191, 2137–2139, 2192–2194, 2143–2144, 2147, 2146, 2184, 2195–2197, 2155, 2154, 2187, 2198–2200, 2202
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 2121, 2120, 2124, 2123, 2171–2174, 2006–2007, 2175, 2009–2011, 2176–2179, 101–102, 1897, 104, 2164, 2131–2135, 2191, 2137–2139, 2192–2194, 2143–2144, 2147, 2146, 2184, 2195–2197, 2155, 2154, 2187, 2198–2200, 2203
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 2121, 2120, 2124, 2123, 1980–1981, 2125–2126, 2006–2012, 2127–2129, 2131–2135, 2191, 2137–2139, 2204–2206, 2143–2144, 2147, 2146, 2148, 2166, 2207–2209, 2155, 2154, 2156, 2210–2214
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 370, 864, 2081–2098, 2215–2216, 2101–2107, 2217–2218, 828, 831, 2219, 829, 2220, 832–833, 53, 834–838, 2221–2222, 842–844, 846–847, 2223–2227, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 2121, 2120, 2124, 2123, 1980–1981, 2125–2126, 2006–2012, 2127–2129, 2131–2135, 2191, 2137–2139, 2204–2206, 2143–2144, 2147, 2146, 2148, 2166, 2207–2209, 2155, 2154, 2156, 2210–2214
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2120, 2123, 2131–2135, 2228, 2137–2139, 2229–2231, 2143–2144, 2146, 2166, 2232, 2154, 2233–2235
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2120, 2123, 1980–1981, 2125–2126, 2006–2012, 2127–2129, 2131–2135, 2236, 2137–2139, 2237–2239, 2143–2144, 2148, 2146, 2240–2241, 2156, 2154, 2242–2245
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 346, 324, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 764, 766, 874, 144, 875, 767, 246, 232, 768, 193, 769–771, 2246, 878, 190, 263, 189, 2247, 775, 879–881, 2248–2249, 6, 79, 216, 81, 224, 782
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1794–1795, 47–48, 1166, 823, 1796–1799, 1643, 1146, 2250–2252, 1054, 2060, 2253–2254, 1781–1785, 1781–1785, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 2255, 2064
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1166, 823, 1156–1157, 1910, 2256–2257
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1166, 2258, 1917–1918, 1644, 2259–2261
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 370, 206, 258–259, 1978, 261, 1979–1988, 43–44, 47, 1166, 55, 1938–1939, 828, 831, 874, 829, 1940–1941, 823, 46, 48, 53, 1844–1847, 1942, 1892, 66, 64, 1851, 1893–1894, 2262–2264, 77, 2265, 79, 216, 81, 1992, 224, 2266, 226, 2267, 87–88, 2268, 90, 2269, 88, 2268, 92–93, 2269, 88, 2268, 2270
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 370, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 43–44, 47, 1166, 55, 1938–1939, 828, 831, 874, 829, 1940–1941, 823, 46, 48, 53, 1844–1847, 1942, 1892, 66, 64, 1851, 1893–1894, 2262–2264, 77, 2265, 79, 216, 81, 224, 226, 2267, 87–88, 2268, 90, 2269, 88, 2268, 92–93, 2269, 88, 2268, 2270
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 239, 2279, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 1868, 74–77, 2280, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 1868, 74–77, 2280, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2282–2283, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 239, 2284, 241, 2285–2287, 242, 2288–2291, 1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 239, 2279, 241, 2285–2287, 242, 2288–2290, 2292, 1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 370, 2293–2294, 1883–1885, 2295, 1887, 2296–2309, 102, 206, 258–259, 1978, 261, 1979–1988, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1857–1861, 2310, 1863–1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861, 2310, 1863–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 206, 258–259, 1978, 261, 1979–1988, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 258–259, 1978, 261, 1979–1988, 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1879, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 258–259, 1978, 261, 1979–1988, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 258–259, 1978, 261, 1979–1988, 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 1881–1887, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 206, 258–259, 1978, 261, 1979–1988, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 96, 72–77, 1900, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 258–259, 1978, 261, 1979–1988, 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1879, 96, 72–77, 1900, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 258–259, 1978, 261, 1979–1988, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 96, 72–77, 1900, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 258–259, 1978, 261, 1979–1988, 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 1881–1887, 96, 72–77, 1900, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 370, 101–102, 206, 258–259, 1978, 261, 1979–1988, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856–1868, 74–77, 1869–1870, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 258–259, 1978, 261, 1979–1988, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856–1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1857–1868, 74–77, 1869, 1876, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 71–77, 1895, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 71–77, 1895, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 96, 72–77, 1900, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 96, 72–77, 1900, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1895, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1879, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1895, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 1874–1875, 6, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1895, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 1881–1887, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 71–77, 1895, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1900, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 101–102, 1879, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1900, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1900, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 206, 2003, 208–209, 2004, 1980–1981, 2018, 1983, 2019, 2014–2015, 1984, 2016–2017, 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 1881–1887, 213–218, 88, 2020, 230, 221, 67, 222, 79, 216, 81, 224, 226, 96, 72–77, 1900, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 370, 101–102, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1855, 6, 67–70, 67–69, 1856–1868, 74–77, 1869–1870, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 67–70, 67–69, 1856–1868, 74–77, 1869, 1876, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 258–261, 2003, 1979–1981, 2005–2012, 2311, 1984, 2312–2314, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 258–261, 2003, 1979–1981, 2005, 2315, 2311, 1984, 2312–2314, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1715, 2316, 206, 258–259, 2317, 261, 2003, 1979–1981, 2126, 2006–2012, 2311, 1984, 2318, 2313–2314, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 2003, 208–210, 1979–1981, 2126, 2319–2321, 2311, 1984, 2322, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 2003, 208–209, 2004, 1980–1981, 2005, 2315, 2013–2015, 1984, 2016–2017, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 2003, 208–209, 2004, 1980–1981, 2126, 2006–2012, 2019, 2014–2015, 1984, 2016–2017, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 206, 2003, 208–209, 2004, 1980–1981, 2126, 2319, 2019, 2014–2015, 1984, 2016–2017, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1868, 74–77, 1869, 1876, 79, 2021, 81, 2022, 1997, 2023–2024, 2000, 2025, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 370, 206, 258–259, 1978, 261, 1979–1988, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 48, 53, 1848–1850, 66, 1852, 1874–1875, 49, 2323–2324, 71–73, 2262–2264, 77, 2325, 79, 216, 81, 1992, 224, 2266, 226, 2267, 87–88, 2268, 90, 2269, 88, 2268, 92–93, 2269, 88, 2268, 2270
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 370, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 48, 53, 1848–1850, 66, 1852, 1874–1875, 49, 2323–2324, 71–73, 2262–2264, 77, 2326, 79, 216, 81, 224, 226, 2267, 87–88, 2268, 90, 2269, 88, 2268, 92–93, 2269, 88, 2268, 2270
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 370, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 47, 2327, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 48, 53, 1848–1850, 66, 1852, 1874–1875, 96, 72–73, 2262–2264, 77, 2326, 79, 216, 81, 224, 226, 2267, 87–88, 2268, 90, 2269, 88, 2268, 92–93, 2269, 88, 2268, 2270
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 101–102, 1879, 104, 1880, 49, 57, 2324, 2328–2331, 2331–2334, 2331–2333, 2335, 71–73, 2336–2338, 77, 2339, 79, 216, 81, 1992, 224, 2266, 226, 2340–2343, 87–88, 2344, 90, 2345, 88, 2344, 92–93, 2345, 88, 2344, 2346–2347
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 101–102, 1897, 104, 1898, 49, 57, 2324, 2328–2331, 2331–2334, 2331–2333, 2335, 71–73, 2336–2338, 77, 2339, 79, 216, 81, 1992, 224, 2266, 226, 2340–2343, 87–88, 2344, 90, 2345, 88, 2344, 92–93, 2345, 88, 2344, 2346–2347
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 2348–2354, 49, 57, 2324, 2328–2331, 2331–2334, 2331–2333, 2335, 71–73, 2336–2338, 77, 2339, 79, 216, 81, 1992, 224, 2266, 226, 2340–2343, 87–88, 2344, 90, 2345, 88, 2344, 92–93, 2345, 88, 2344, 2346–2347
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 101–102, 1879, 104, 1880, 2327–2331, 2331–2334, 2331–2333, 2335, 96, 72–73, 2336–2338, 77, 2339, 79, 216, 81, 1992, 224, 2266, 226, 2340–2343, 87–88, 2344, 90, 2345, 88, 2344, 92–93, 2345, 88, 2344, 2346–2347
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 2348–2354, 2327–2331, 2331–2334, 2331–2333, 2335, 96, 72–73, 2336–2338, 77, 2339, 79, 216, 81, 1992, 224, 2266, 226, 2340–2343, 87–88, 2344, 90, 2345, 88, 2344, 92–93, 2345, 88, 2344, 2346–2347
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 48, 53, 1848–1850, 66, 1852, 1874–1875, 49, 2323–2324, 2355–2356, 2330, 2038, 2038, 2332–2334, 2038, 2332–2333, 2335, 71–73, 2357–2359, 77, 2360, 79, 216, 81, 1992, 224, 2266, 226, 2340, 2361–2363, 87–88, 2364, 90, 2365, 88, 2364, 92–93, 2365, 88, 2364, 2366–2367
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 48, 53, 1848–1850, 66, 1852, 1874–1875, 101–102, 1897, 104, 1898, 49, 2323–2324, 2368–2370, 2330, 2371, 2371, 2332–2334, 2371, 2332–2333, 2335, 71–73, 2372–2374, 77, 2375, 79, 216, 81, 1992, 224, 2266, 226, 2340, 2376–2378, 87–88, 2379, 90, 2380, 88, 2379, 92–93, 2380, 88, 2379, 2381–2382
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 370, 47, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 48, 53, 1848–1850, 66, 1852, 1874–1875, 2348–2354, 49, 2323–2324, 2368–2370, 2330, 2371, 2371, 2332–2334, 2371, 2332–2333, 2335, 71–73, 2372–2374, 77, 2375, 79, 216, 81, 1992, 224, 2266, 226, 2340, 2376–2378, 87–88, 2379, 90, 2380, 88, 2379, 92–93, 2380, 88, 2379, 2381–2382
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 863, 787–810, 812–815, 865–866, 816, 101–102, 1879, 104, 2130–2135, 2383, 2137–2139, 2384, 2205, 2385, 2143–2147, 2386–2388, 2153–2155, 2389–2392
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 863, 787–810, 812–815, 865–866, 816, 123, 101–102, 1896, 2131–2135, 2383, 2137–2139, 2384, 2205, 2385, 2143–2147, 2386–2388, 2153–2155, 2389–2391, 2393
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 863, 787–810, 812–815, 865–866, 816, 101–102, 1897, 104, 2394, 2131–2135, 2383, 2137–2139, 2384, 2205, 2385, 2143–2147, 2386–2388, 2153–2155, 2389–2391, 2395
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 2119–2120, 2125, 2122–2123, 1979–1982, 2396–2397, 2128–2129, 2131–2135, 2398, 2137–2139, 2399, 2205, 2400, 2143–2146, 2148, 2401–2403, 2153–2154, 2156, 2404–2407
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 2119–2120, 2125, 2122–2123, 1980–1981, 2126, 2006–2012, 2127–2129, 2131–2135, 2398, 2137–2139, 2399, 2205, 2400, 2143–2146, 2148, 2401–2403, 2153–2154, 2156, 2404–2406, 2408
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2121, 2120, 2124, 2123, 2127, 101–102, 1879, 104, 2130–2135, 2191, 2137–2139, 2204–2206, 2143–2144, 2147, 2146, 2148, 2207, 2409, 2209, 2155, 2154, 2156, 2210, 2410, 2212, 2411
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 370, 864, 2081–2098, 2215–2216, 2101–2107, 2217–2218, 828, 831, 2219, 829, 2220, 832–833, 53, 834–838, 2221–2222, 842–844, 846–847, 2223–2227, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2121, 2120, 2124, 2123, 2127, 101–102, 1879, 104, 2130–2135, 2191, 2137–2139, 2204–2206, 2143–2144, 2147, 2146, 2148, 2207, 2409, 2209, 2155, 2154, 2156, 2210, 2410, 2212, 2411
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2121, 2120, 2124, 2123, 2127, 123, 101–102, 1896, 2131–2135, 2191, 2137–2139, 2204–2206, 2143–2144, 2147, 2146, 2148, 2207, 2409, 2209, 2155, 2154, 2156, 2210, 2410, 2212, 2412
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1838–1839, 47, 52, 50, 1166, 1840–1842, 2115–2118, 1980–1981, 2125–2126, 2006–2012, 2128–2129, 2121, 2120, 2124, 2123, 2127, 101–102, 1897, 104, 2394, 2131–2135, 2191, 2137–2139, 2204–2206, 2143–2144, 2147, 2146, 2148, 2207, 2409, 2209, 2155, 2154, 2156, 2210, 2410, 2212, 2413
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1980–1981, 2125, 2005–2012, 2414, 2128–2129, 2120, 2123, 2131–2135, 2236, 2137–2139, 2237–2239, 2143–2144, 2148, 2146, 2240, 2415, 2156, 2154, 2242, 2416–2417
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1980–1981, 2125–2126, 2006–2012, 2127–2129, 2120, 2123, 2131–2135, 2236, 2137–2139, 2237–2239, 2143–2144, 2148, 2146, 2240, 2415, 2156, 2154, 2242, 2416, 2418
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 1980–1981, 2125–2126, 2006–2012, 2127–2129, 2120, 2123, 2131–2135, 2236, 2137–2139, 2237–2239, 2143–2144, 2148, 2146, 2240–2241, 2156, 2154, 2242–2244, 2419
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 370, 787–810, 812–818, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–850, 2420–2421, 2131–2135, 2422, 2137–2139, 2423, 2238, 2424, 2143–2146, 2425–2426, 2153–2154, 2427–2430
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 370, 787–799, 2119, 800–810, 812–816, 2122, 817–818, 2081–2109, 828–829, 2110, 831–833, 53, 2120, 834–838, 2111–2112, 841–844, 846–850, 2123, 2420–2421, 2131–2135, 2422, 2137–2139, 2423, 2238, 2424, 2143–2146, 2431–2432, 2153–2154, 2427–2429, 2433
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 370, 787–810, 812–818, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–850, 2420–2421, 2131–2135, 2422, 2137–2139, 2423, 2238, 2424, 2143–2146, 2425–2426, 2153–2154, 2427–2429, 2434
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 370, 787–799, 2119, 800–810, 812–816, 2122, 817–818, 2081–2109, 828–829, 2110, 831–833, 53, 2120, 834–838, 2111–2112, 841–844, 846–850, 2123, 2420–2421, 2131–2135, 2422, 2137–2139, 2423, 2238, 2424, 2143–2146, 2431–2432, 2153–2154, 2427–2429, 2435
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 370, 787–810, 812–818, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–850, 2420–2421, 2131–2135, 2422, 2137–2139, 2423, 2238, 2424, 2143–2146, 2425, 2436, 2153–2154, 2427, 2437–2438
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 370, 787–799, 2119, 800–810, 812–816, 2122, 817–818, 2081–2109, 828–829, 2110, 831–833, 53, 2120, 834–838, 2111–2112, 841–844, 846–850, 2123, 2420–2421, 2131–2135, 2422, 2137–2139, 2423, 2238, 2424, 2143–2146, 2431, 2439, 2153–2154, 2427, 2437, 2440
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 248, 775–778, 1752–1753, 2131–2135, 2441, 2137–2139, 2442, 2230, 2443, 2143–2144, 2444–2448
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 346, 324, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 2449, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 248, 775–778, 180, 1752–1753, 2131–2135, 2441, 2137–2139, 2442, 2230, 2443, 2143–2144, 2444, 2450, 2446–2447, 2451
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 2449, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 248, 775–778, 180, 1752–1753, 2131–2135, 2441, 2137–2139, 2442, 2230, 2443, 2143–2144, 2444, 2450, 2446, 2452–2454
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 370, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 764, 766, 874, 144, 875, 767, 246, 232, 2449, 768, 193, 769–771, 2246, 878, 190, 263, 189, 248, 775, 879–881, 180, 2248–2249, 2131–2135, 2441, 2137–2139, 2442, 2230, 2443, 2143–2144, 2444, 2450, 2446, 2452–2453, 2455
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 764, 144, 1750, 766–767, 246, 232, 768, 193, 769–771, 1751, 877, 774, 190, 263, 189, 248, 775–778, 1752–1753, 2131–2135, 2441, 2137–2139, 2442, 2230, 2443, 2143–2144, 2444–2446, 2452–2453, 2456
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2457–2462
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2457–2458, 2461, 2459–2460, 2463
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2457–2458, 2464, 2461, 2459–2460, 2465–2466
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2457–2461, 2467, 2466, 2468
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2457–2458, 2466, 2469–2471
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2457–2458, 2466, 2469–2470
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2457–2458, 2460, 369, 2472, 1334, 2473, 2461, 2474–2484
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2457–2458, 2461, 2460, 369, 2472, 1334, 2473–2483, 2485
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2457, 2469–2470
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2486–2491
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2492–2494, 2486–2488, 2495–2497
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2486–2488, 2495–2497
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2457–2460, 2466, 2498
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2457–2458, 2368, 2466, 2469–2470, 2499–2500
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 369, 2461, 2501–2502
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2457, 2469–2470
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2457, 2469–2470, 2503–2504
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2457, 26, 369, 2461, 2474, 2505, 324, 43–44, 2506, 54–55, 2507–2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2457, 26, 369, 2461, 2474, 2505, 324, 43–44, 2506, 54–55, 2507–2518, 2526, 2520–2524, 2527, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2457, 26, 369, 2461, 2474, 2505, 324, 43–44, 2506, 54–55, 2507–2513, 2528–2531, 2515, 2517, 2532–2533, 2520–2522, 2534–2535, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2457, 26, 369, 2461, 2474, 2505, 324, 43–44, 2506, 54–55, 2507–2513, 2528–2531, 2515, 2517, 2532, 2536, 2520–2522, 2534–2535, 2537, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2457, 26, 2505, 324, 43–44, 246, 54–55, 2472, 1334, 2474, 2507, 2538–2539, 2510–2511, 2540–2545, 2522, 2546–2547, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2457, 26, 369, 2461, 2505, 324, 43–44, 246, 54–55, 2472, 2507, 2538–2539, 2510–2511, 2540–2544, 2519, 2548, 2522, 2546, 2549, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2457, 26, 369, 2473, 2505, 324, 43–44, 246, 54–55, 2472, 2507, 2538–2539, 2510–2511, 2540–2544, 2501, 2548, 2550, 2522, 2546, 2551, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2457, 26, 369, 2505, 324, 43–44, 246, 54–55, 2507, 2538–2539, 2510–2511, 2540–2544, 2519, 2552, 2522, 2546, 2553–2554, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2457, 26, 369, 2473, 2505, 324, 43–44, 246, 54–55, 2472, 2507, 2538–2539, 2510–2511, 2540–2541, 189, 2555–2557, 2543, 2533, 2548, 2522, 2546, 2558, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2457, 26, 369, 2473, 2505, 324, 43–44, 246, 54–55, 2472, 2507, 2538–2539, 2510–2511, 2540–2541, 189, 2555–2557, 2543, 2559, 2548, 2550, 2522, 2546, 2558, 2525
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2457, 26, 369, 2461, 2474, 2505, 324, 43–44, 2506, 54–55, 2507–2517, 2560, 2479, 2522, 2561, 2519–2521, 2562–2563, 2525
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 2119, 2122, 2120, 2123, 2564–2565, 1980–1981, 2566–2570, 2129, 2571–2574, 2126, 2008, 2575–2578, 2131–2134, 2579–2580, 2137–2139, 2581–2583, 2143–2146, 2148, 2401, 2584, 2403, 2153–2154, 2585–2590
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 863, 787–810, 812–815, 865–866, 816, 2119, 2122, 2120, 2123, 2564, 2591, 1980–1981, 2566, 2592–2594, 2568–2569, 2595, 2016, 2596, 2572–2574, 2126, 2008, 2575–2578, 2131–2134, 2597, 2580, 2137–2139, 2598, 2582, 2599, 2143–2146, 2148, 2600–2602, 2153–2154, 2585, 2603–2607
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2608, 2131–2134, 2609–2610, 2137–2139, 2611–2613, 2143–2144, 2146, 2614–2616, 2154, 2617–2620
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2120, 2123, 2621, 2131–2134, 2622–2623, 2137–2139, 2624, 2612, 2625, 2143–2144, 2146, 2614, 2626–2627, 2154, 2617, 2628–2630
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 370, 864, 2081–2098, 2215–2216, 2101–2107, 2217–2218, 828, 831, 2219, 829, 2220, 832–833, 53, 834–838, 2221–2222, 842–844, 846–847, 2223–2227, 2120, 2123, 2621, 2131–2134, 2622–2623, 2137–2139, 2624, 2612, 2625, 2143–2144, 2146, 2614, 2626–2627, 2154, 2617, 2628–2630
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2631–2633, 2003, 2565, 1980–1981, 2634, 2569, 2635, 2572–2574, 2126, 2008, 2575–2578, 2131–2134, 2579, 2636, 2137–2139, 2637–2639, 2143–2144, 2146, 2148, 2640–2641, 2154, 2585, 2642–2644
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2631, 2645, 2003, 2591, 1980–1981, 2646, 2569, 2647, 2572–2574, 2126, 2008, 2575–2578, 2131–2134, 2597, 2636, 2137–2139, 2648, 2638, 2649, 2143–2144, 2146, 2148, 2650–2651, 2154, 2585, 2652–2654
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2120, 2123, 2564–2565, 1980–1981, 2566–2570, 2129, 2571–2574, 2126, 2008, 2575–2578, 2131–2134, 2579, 2636, 2137–2139, 2637–2639, 2143–2144, 2146, 2148, 2241, 2240, 2154, 2585, 2655–2656, 2643, 2657
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 370, 864, 2081–2109, 828–829, 2110, 831–833, 53, 834–838, 2111–2112, 841–844, 846–849, 2113–2114, 850, 2120, 2123, 2564, 2591, 1980–1981, 2566, 2592–2594, 2568–2569, 2595, 2016, 2596, 2572–2574, 2126, 2008, 2575–2578, 2131–2134, 2597, 2636, 2137–2139, 2648, 2638, 2649, 2143–2144, 2146, 2148, 2658–2659, 2154, 2585, 2660–2661, 2653, 2662
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 101–102, 1897, 104, 1898, 49, 57, 2664, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 1881–1887, 49, 57, 2664, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 101–102, 1897, 104, 1898, 2664, 2039, 96, 72–77, 2002, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 1881–1887, 2664, 2039, 96, 72–77, 2002, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 1881–1887, 49, 57, 2664, 2672, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 101–102, 1897, 104, 1898, 49, 57, 2673, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 1881–1887, 49, 57, 2673, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 101–102, 1897, 104, 1898, 2673, 2039, 96, 72–77, 2002, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 1881–1887, 2673, 2039, 96, 72–77, 2002, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 1881–1887, 49, 57, 2673, 2672, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1881–1887, 49, 57, 2673, 2039, 71–77, 1989, 79, 2040, 81, 1992, 2041, 2674, 2043–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2368, 2675–2678, 2370, 2679–2692
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1334, 2693–2708, 2691–2692
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 101–102, 1879, 104, 1880, 49, 57, 2036–2039, 71–77, 1989, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 101–102, 1897, 104, 1898, 49, 57, 2036–2039, 71–77, 1989, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 123, 101–102, 1896, 2036–2039, 96, 72–77, 2002, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 1881–1887, 2036–2039, 96, 72–77, 2002, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2709, 2037, 2710–2711, 1868, 74–77, 1869, 1876, 79, 2712, 81, 1992, 2713–2717, 2000, 2718, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2036–2039, 1868, 74–77, 1869, 1876, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2719–2720, 2038–2039, 1868, 74–77, 1869, 1876, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2721–2722, 2038–2039, 1868, 74–77, 1869, 1876, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2719, 2723, 2038–2039, 1868, 74–77, 1869, 1876, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2721, 2724, 2038–2039, 1868, 74–77, 1869, 1876, 79, 2040, 81, 1992, 2041–2045, 2000, 2046, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 2368, 2725, 2037, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 2371, 2690, 1868, 74–77, 1869, 1876, 79, 2726, 81, 1992, 2727–2731, 2000, 2732, 87–91, 88–90, 1871, 1861–1867, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 49, 57, 101–102, 1879, 104, 1880, 2036–2037, 6, 2038–2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666, 2733–2734, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 49, 57, 101–102, 1897, 104, 1898, 2036–2037, 6, 2038–2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666, 2733–2734, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 123, 101–102, 1896, 2036–2037, 6, 2038–2039, 96, 72–77, 2002, 79, 2665, 81, 1991–1992, 2666, 2733–2734, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 1881–1887, 2036–2037, 6, 2038–2039, 96, 72–77, 2002, 79, 2665, 81, 1991–1992, 2666, 2733–2734, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 49, 57, 1881–1887, 2036–2037, 2672, 6, 2038–2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666, 2733–2734, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 1868, 74–77, 1869, 2737, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 370, 101–102, 1879, 104, 1880, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 370, 101–102, 1879, 104, 1880, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–259, 1978, 261, 1979–1988, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 1838–1839, 1166, 45, 47, 50, 52, 61–63, 1840–1842, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 1868, 74–77, 1869, 2737, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–90, 94, 94, 1872–1873, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258, 2271–2273, 2004, 1980–1981, 2018, 1983–1985, 2274–2278, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–261, 2003, 1979–1981, 2005–2012, 2311, 1984, 2312–2314, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 370, 101–102, 1879, 104, 1880, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 258–261, 2003, 1979–1981, 2005–2012, 2311, 1984, 2312–2314, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 1715, 2316, 206, 258–259, 2317, 261, 2003, 1979–1981, 2126, 2006–2012, 2311, 1984, 2318, 2313–2314, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991–1993, 2738, 1995–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 370, 101–102, 1879, 104, 1880, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2005–2015, 1984, 2016–2017, 49, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1847, 57, 1848–1850, 66, 64, 1851–1853, 2735–2736, 6, 71–77, 2739, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 370, 1881–1887, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 816, 865–866, 819–821, 206, 2003, 208–209, 2004, 1980–1981, 2126, 2006–2012, 2019, 2014–2015, 1984, 2016–2017, 45, 47, 50, 52, 61–63, 864, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 2735–2736, 6, 96, 72–77, 2740, 79, 1990, 81, 1991, 1993, 2738, 1996–2001, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2741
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 49, 57, 101–102, 1879, 104, 1880, 2742, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 49, 57, 123, 101–102, 1896, 2742, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 49, 57, 101–102, 1897, 104, 1898, 2742, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 863, 787–799, 1973, 801, 1974–1976, 805–814, 1977, 2663, 865–866, 819–821, 6, 49, 57, 1881–1887, 2742, 2039, 71–77, 1989, 79, 2665, 81, 1991–1992, 2666–2668, 1996, 2043, 2669–2670, 2000, 2671, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 49, 57, 101–102, 1879, 104, 1880, 2742, 2039, 71–77, 1989, 79, 2040, 81, 1992, 2041, 2674, 2043–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 49, 57, 123, 101–102, 1896, 2742, 2039, 71–77, 1989, 79, 2040, 81, 1992, 2041, 2674, 2043–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 49, 57, 101–102, 1897, 104, 1898, 2742, 2039, 71–77, 1989, 79, 2040, 81, 1992, 2041, 2674, 2043–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 370, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 1745–1746, 403–406, 572–573, 1747–1749, 828–829, 1843, 831, 823, 46, 48, 53, 1844–1850, 66, 64, 1851–1853, 1874–1875, 6, 49, 57, 1881–1887, 2742, 2039, 71–77, 1989, 79, 2040, 81, 1992, 2041, 2674, 2043–2045, 2000, 2046, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 863, 797–799, 2743, 2368, 2744, 49, 47, 50, 52, 48, 51, 53, 823, 55, 2745–2747, 2690, 71–77, 2748, 79, 2749, 81, 1991–1992, 2750–2752, 1996, 2729, 2753–2754, 2000, 2755–2759, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2368, 2744, 49, 47, 50, 52, 48, 51, 53, 823, 55, 2745, 2760–2761, 2690, 71–77, 2748, 79, 2726, 81, 1992, 2727, 2762, 2729–2731, 2000, 2732, 2756–2759, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2368, 2744, 2763–2764, 2370, 2679–2680, 2765–2766, 2371, 2371, 2690–2692
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 2247, 775, 879–888, 6, 79, 216, 81, 224, 782
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 370, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 764, 766, 874, 144, 875, 767, 246, 232, 768, 193, 769–771, 2246, 878, 190, 263, 189, 2247, 775, 879–881, 2248–2249, 6, 79, 216, 81, 224, 782
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 370, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 764, 766, 874, 144, 875, 767, 246, 232, 768, 193, 769–771, 2246, 878, 190, 263, 189, 247–248, 775, 879–881, 2248–2249, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781–784
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 370, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 764, 766, 874, 144, 875, 767, 246, 232, 768, 193, 769–771, 2246, 878, 190, 263, 189, 247–248, 775, 879–881, 2248–2249, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890, 861–862
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 370, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 764, 874, 144, 875, 766–767, 246, 232, 768, 193, 769–771, 876–878, 190, 263, 189, 247–248, 775, 879–888, 251–253, 6, 79, 216, 81, 223–224, 781, 889–890, 861–862
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 239, 2279, 241–242, 213–218, 88, 219–221, 67, 222, 79, 216, 81, 223–226, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94, 221, 67, 222, 79, 216, 81, 223–226, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2282–2283, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 206, 258–261, 2003, 1979–1981, 2005–2012, 2311, 1984, 2312–2314, 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1715, 2316, 206, 258–259, 2317, 261, 2003, 1979–1981, 2126, 2006–2012, 2311, 1984, 2318, 2313–2314, 370, 49, 45, 47, 50, 52, 61–63, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 823, 46, 48, 53, 1844–1847, 57, 1891–1892, 66, 64, 1851, 1893–1894, 1758–1759, 6, 71–77, 1895, 79, 2021, 81, 1992, 2022, 2281, 1997, 2023–2024, 2000, 2025, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 370, 970, 922, 45, 971, 47–48, 52–53, 50–51, 1138–1141, 1922–1923, 1165, 1158, 1166, 823, 1267–1268, 62–63, 2073, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 1844–1847, 1891–1892, 66, 1851, 1893, 2055, 1758–1759, 1780, 1925, 2074, 1925, 2767, 2076–2079, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056–2057, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 370, 970, 922, 45, 971, 47–48, 53, 1165, 1158, 1166, 823, 1267–1268, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 1844–1847, 1891–1892, 66, 1851, 1893, 2055, 1758–1759, 1642–1644, 1157, 1654, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056–2057, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 370, 970, 922, 45, 971, 47–48, 53, 1165, 1158, 1166, 823, 1267–1268, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 828, 874, 829, 1890, 831, 1844–1847, 2768, 1849, 1892, 66, 1851, 1893, 2055, 2769–2770, 884–887, 2771, 1642–1644, 1157, 1654, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056, 2772, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 370, 922, 47–48, 53, 823, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 1844–1847, 1891–1892, 66, 1160, 1851, 1893, 2055, 1758–1759, 2065–2069, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808, 2070, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1833, 2071, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 2072, 1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 2072, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 370, 970, 922, 45, 971, 47–48, 53, 1165, 1158, 1166, 823, 1267–1268, 55, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 572–573, 1747, 873, 1756, 828, 831, 874, 829, 1890, 1844–1847, 1891–1892, 66, 1851, 1893, 2055, 1758–1759, 1795, 1799, 2058, 1054, 2059–2061, 1642–1643, 1157, 2062, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056–2057, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 2063–2064
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 370, 970, 922, 45, 971, 47–48, 53, 1165, 1158, 1166, 823, 1267–1268, 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 828, 874, 829, 1890, 831, 1844–1847, 2768, 1849, 1892, 66, 1851, 1893, 2055, 2769–2770, 884–887, 2771, 1795, 1799, 2058, 1054, 2059–2061, 1642–1643, 1157, 2062, 1646, 1655, 1173, 1656–1657, 1087, 1658, 1650, 1659, 1652–1653, 1660–1661, 1656–1657, 2056, 2772, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1808–1809, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1810–1815, 1811, 1816, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1823, 329, 343, 1818–1819, 1824, 1813–1815, 1811, 1816, 1825, 464–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 470, 1817–1819, 1826–1827, 1820–1823, 329, 343, 1818–1819, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1828, 463, 470–473, 299, 474–475, 329, 476–482, 480–481, 483, 329, 343, 484, 1829–1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836–1837, 1835, 488–490, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1835, 488–490, 1829–1833, 1836, 1770–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775, 1837, 1835, 488–490, 2063–2064
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 384–387, 327, 388–392, 363, 393–394, 869, 395, 870, 396–397, 871–872, 403–406, 873, 829, 1757, 2769–2770, 884–887, 2771, 1760–1764, 2773–2774, 1767–1771, 1770, 1772, 1770, 1773, 1770, 1774, 1770, 1775
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 207, 2775–2777
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2778, 2775
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2779–2780, 232–233, 2781–2795, 1806
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2796–2799, 232, 2800, 262, 2801–2802, 2787, 2803–2812, 1806
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2813–2815, 2259–2260, 2816–2820, 1806
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2796–2797, 2821–2823, 2259–2260, 2816–2818, 2824–2825, 1806
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2796–2797, 2821–2823, 2259–2260, 2816–2818, 2824–2830
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2831–2833, 2809–2810, 2816–2818, 2834, 2820, 2795, 1806
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2831–2833, 2809–2810, 2816–2818, 2834, 2820, 2826, 2835–2836, 2827–2828, 2837, 2795, 2838, 2830
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2796–2797, 2821–2822, 2839, 2809–2810, 2816–2818, 2840, 2825, 1806
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2796–2797, 2821–2822, 2839, 2809–2810, 2816–2818, 2840, 2825–2828, 2841, 2830, 2842–2844
* `Refine.StarkVerifier.FixedSource.count` — 970, 923–924, 1035, 979, 2845–2848
* `Refine.StarkVerifier.FixedSource.pairs` — 970, 923–924, 1035, 979, 2849, 1126, 2846, 2850–2851
* `Refine.StarkVerifier.FixedSource.rows` — 970, 923–924, 1035, 979, 922, 971, 1180, 2852, 1467, 2853, 1113, 2787, 2846, 2854–2859
* `Refine.StarkVerifier.FixedSource.transfer` — 970, 923–924, 1035, 979, 2860–2861, 2846, 2862–2863
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 922, 1054, 1059, 1055, 2080
* `WireBridge.FixedChild.pinned_of_domain` — 922, 1054, 1059, 1180, 1055, 2080, 2864–2865
* `WireBridge.FixedChild.pinned_of_log23` — 922, 1054, 1059, 1055, 2080, 2866
* `WireBridge.FixedChild.reject_claim_change` — 971, 922, 1054, 1059, 2867–2871
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2872–2887, 922, 1054, 1059, 1180, 2888–2890, 2864, 2891–2896
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2897–2898, 922, 1054, 1059, 1180, 2899–2908, 2864, 2891, 2909–2910, 2892, 2911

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
[384] open  {bytes} : ByteArray
[385] open  {equations} : Json
[386] open  {roots} : List String
[387] open  {noInlineAddrs} : List IxCC.Ixon.Address
[388] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[389] open  {fr} : IxCC.AiurBackend.Driver.Front
[390] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[391] open  {env?} : Option IxCC.Ixon.V3.Env
[392] open  {rootIdx} : ℕ
[393] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[394] open  {fuelErase} : Bool
[395] open  {deadFieldErase} : Bool
[396] open  {partialEvalTargeted} : Bool
[397] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[398] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true = Except.ok l
[399] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[400] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[401] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[402] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[403] open  {manifestRoot} : IxCC.Src.CId
[404] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[405] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[406] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[407] open  {compCfg} : Aiur.Optimized.Config
[408] open  {perChipDegreeBudget} : Bool
[409] open  {logBlowup} : ℕ
[410] open  {extDegree} : ℕ
[411] open  {isZk} : Bool
[412] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[413] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2438
[414] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[415] open  {finalGroups} : List (String × List String)
[416] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[417] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[418] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[419] open  {trace} : ByteArray
[420] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[421] open  {bindings} : List (IxCC.Fir.FunId × String)
[422] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[423] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[424] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[425] open  valid : rom.Valid
[426] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 47127817145548800
[427] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[428] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[429] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[430] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[431] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[432] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[433] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[434] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[435] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[436] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[437] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[438] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[439] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[440] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[441] open  {refClaim} : ByteArray
[442] open  {refRoleBytes} : ByteArray
[443] open  {refConstBytes} : ByteArray
[444] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[445] open  {falseAddr} : IxCCAiur.IxVM.Wire.DigestWords
[446] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[447] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[448] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[449] open  hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[450] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[451] open  hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[452] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[453] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × List UInt8
[454] open (local)  a : x ∈ p.consts
[455] open (local)  a : x ∈ p.blobs
[456] open (local)  a : x ∈ p.roles
[457] open (local)  a : x ∈ p.trees
[458] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × ℕ
[459] open (local)  a : x ∈ p.hints
[460] open (local)  a : x ∈ p.advice
[461] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[462] open (local)  a : IxCCAiur.IxVM.claimStoreFrontier (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).index (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w0 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w1 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w2 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w3 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w4 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w5 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w6 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w7 = none
[463] open (local)  a : env.consts = []
[464] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[465] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[466] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[467] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[468] open (local)  a : caps.eta = true
[469] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[470] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[471] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[472] open (local)  hint : Ix.Kernel.ReducibilityHint
[473] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[474] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[475] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[476] open (local)  a : env.find? n = some ci
[477] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[478] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[479] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[480] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[481] open (local)  a : c ∈ env.consts
[482] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[483] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[484] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[485] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[486] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim
[487] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim = refClaim
[488] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw = refRoleBytes
[489] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw' = refConstBytes
[490] open (local)  a : image = refConstBytes
[491] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true = Except.ok l
[492] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[493] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[494] open  {K} : Type
[495] open  [inst] : Field K
[496] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[497] open  β : K
[498] open  γ : K
[499] open  {P0} : IxCC.Fir.Program
[500] open  {P1} : IxCC.Fir.Program
[501] open  {P2} : IxCC.Fir.Program
[502] open  {P3} : IxCC.Fir.Program
[503] open  {P4} : IxCC.Fir.Program
[504] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[505] open  {minFuel} : ℕ
[506] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[507] open  {origOf} : Array IxCC.Fir.FunId
[508] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[509] open  {cert} : IxCC.Fir.Shape.ShapeCert
[510] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[511] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[512] open  prepared : Aiur.Modules.Prepared moduleProg
[513] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[514] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[515] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[516] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[517] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[518] open  {external} : String
[519] open  {entryNm} : String
[520] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[521] open  selected : prepared.find? external = some entry
[522] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[523] open  {root} : IxCC.Fir.FunId
[524] open  {fd} : IxCC.Fir.Fun
[525] open  hfun : P4.fun? root = some fd
[526] open  hsz : root < P4.size
[527] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[528] open  hexp0 : root ∈ P0.exports
[529] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[530] open  hdesc : desc.matches P4 cert root = true
[531] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[532] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[533] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[534] open  {recheckCfg} : IxCC.Recheck.Config
[535] open  {Psrc} : IxCC.Src.Program
[536] open  {recheckCert} : IxCC.Recheck.Cert
[537] open  {front} : IxCC.Recheck.FrontFir
[538] open  {rootAddr} : IxCC.Ixon.Address
[539] open  {srcRoot} : IxCC.Src.CId
[540] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[541] open  hP0 : front.fir = P0
[542] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[543] open  hexpFront : front.fir.exports[rootIdx]? = some root
[544] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[545] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[546] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[547] open  outside : rootMsg.channel ∉ cfg.names
[548] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[549] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[550] open  callableId : String → ℕ
[551] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[552] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[553] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[554] open  romWidths : List ℕ
[555] open  hndRom : romWidths.Nodup
[556] open  logBlowup : ℕ
[557] open  extDegree : ℕ
[558] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[559] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[560] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[561] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[562] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[563] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[564] open  acc : ℕ → ℕ → ℕ → K
[565] open  accInitial : ℕ → K
[566] open  accFinal : ℕ → K
[567] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[568] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[569] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[570] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[571] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[572] open  {bindSlope} : ℕ
[573] open  {bindSlack} : ℕ
[574] open  {ptrSlope} : ℕ
[575] open  {ptrSlack} : ℕ
[576] open  {romDepth} : ℕ
[577] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[578] open  hRowCap : rowCap ≤ 2 ^ 39
[579] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[580] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[581] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[582] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[583] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[584] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[585] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[586] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[587] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[588] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[589] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[590] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[591] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[592] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[593] open (local)  a : a ∈ rom.entries
[594] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[595] open (local)  a : b ∈ rom.entries
[596] open (local)  a : a.1 = b.1
[597] open (local)  a : a.2.length = b.2.length
[598] open  {pB} : IxCCAiur.IxVM.VerifyParams
[599] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[600] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[601] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[602] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[603] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[604] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[605] open  preB : Bool
[606] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[607] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.DigestWords × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[608] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[609] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[610] open  {F} : Type
[611] open  [inst] : Field F
[612] open  [inst] : DecidableEq F
[613] open  {encoder} : IxCC.Fir.FunId
[614] open  {P} : IxCC.Fir.Program
[615] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[616] open  {s} : Aiur.Generic.Source F
[617] open  {skip} : List String
[618] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[619] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[620] open  {ids} : List IxCC.Fir.FunId
[621] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[622] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[623] open  {closed} : List String
[624] open  {extSet} : List String
[625] open  {sub} : List String
[626] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[627] open  {slope} : ℕ
[628] open  {slack} : ℕ
[629] open  {cap} : ℕ
[630] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[631] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[632] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[633] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[634] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[635] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[636] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[637] open  hs : 63 ≤ slope
[638] open  ht : 139 ≤ slack
[639] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[640] open  g : IxCC.Fir.FunId
[641] open  a : g ∈ ids
[642] open  fd : IxCC.Fir.Fun
[643] open  a : P.fun? g = some fd
[644] open  a : g < P.size
[645] open  n : ℕ
[646] open  a : n < cap
[647] open  vs : List IxCC.Fir.Val
[648] open  ws : List (Aiur.SourceValue F)
[649] open  h : Aiur.Heap F
[650] open  r : Aiur.SourceValue F
[651] open  h' : Aiur.Heap F
[652] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[653] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[654] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[655] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[656] open  {fuel} : ℕ
[657] open  {front} : Option IxCC.AiurBackend.Driver.Front
[658] open  {fold} : Bool
[659] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[660] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[661] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[662] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[663] open  a : l.loweredRaw? = some lp
[664] open  a : l.loweredPreFuse? = some run
[665] open  a : l.paramsDesc? = some desc
[666] open  a : l.bigNatPlan.isEmpty = false
[667] open (local)  f : IxCC.Fir.FunId
[668] open (local)  a : f ∉ l.boundFunIds
[669] open (local)  vs : List IxCC.Fir.Val
[670] open (local)  a : f ∈ l.boundFunIds
[671] open (local)  fd : IxCC.Fir.Fun
[672] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[673] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[674] open (local)  d' : ℕ
[675] open (local)  a : d' < cap
[676] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[677] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[678] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[679] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[680] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[681] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[682] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[683] open (local)  a : guard.allowed f vs
[684] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[685] open  f : IxCC.Fir.FunId
[686] open  a : f ∈ ids
[687] open  a : P.fun? f = some fd
[688] open  a : f < P.size
[689] open  d' : ℕ
[690] open  a : d' < cap
[691] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[692] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[693] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[694] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[695] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[696] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[697] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[698] open (local)  a : l.loweredRaw? = some lp
[699] open (local)  a : l.loweredPreFuse? = some run
[700] open (local)  a : l.paramsDesc? = some desc
[701] open (local)  a : l.bigNatPlan.isEmpty = false
[702] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[703] open (local)  a : sp ∈ w.2.2.2.2.2
[704] open (local)  g : IxCC.Fir.FunId
[705] open (local)  a : g ∈ l.boundFunIds
[706] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[707] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[708] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[709] open  a : f ∈ l.boundFunIds
[710] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[711] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[712] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[713] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[714] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[715] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[716] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[717] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[718] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[719] open  {w} : Aiur.Generic.SourceSemantics.World F
[720] open  {vs} : List IxCC.Fir.Val
[721] open  {ws} : List (Aiur.SourceValue F)
[722] open  {h} : Aiur.Heap F
[723] open  {h'} : Aiur.Heap F
[724] open  {r} : Aiur.SourceValue F
[725] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[726] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[727] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[728] open  hf : P.fun? g = some fd
[729] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[730] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[731] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[732] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[733] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[734] open  {exe} : ByteArray
[735] open  {bin} : ByteArray
[736] open  {thm} : ByteArray
[737] open  {eqs} : Option ByteArray
[738] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[739] open  {out} : IxCC.Correct.Ep1Bridge.Checked
[740] open  h : IxCC.Correct.Ep1Bridge.verify pins exe bin thm eqs limits theoremLimits = some out
[741] open (local)  args : List (List ℕ)
[742] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[743] open (local)  s₀ : IxCC.X86.ByteEval.State
[744] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[745] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[746] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[747] open (local)  e : IxCC.X86.Exe.Process.Sys
[748] open (local)  a : e ∈ σ
[749] open (local)  s : IxCC.X86.ByteEval.State
[750] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[751] open (local)  a : IxCC.X86.Word
[752] open (local)  a : ¬IxCC.Correct.Writable exe a
[753] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[754] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[755] open (local)  fd : IxCC.X86.Word
[756] open (local)  b : List UInt8
[757] open (local)  r : IxCC.X86.Word
[758] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[759] open (local)  a : fd = 0
[760] open (local)  N : Ix.Kernel.Model V out.t.kenv
[761] open  {front} : IxCC.AiurBackend.Driver.Front
[762] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[763] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[764] open  {groups} : List (String × List String)
[765] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[766] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[767] open  {entryIdx} : ℕ
[768] open  {packageBytes} : ByteArray
[769] open  {sourceBytes} : ByteArray
[770] open  {pinnedPkgDigest} : ByteArray
[771] open  {pinnedVkDigest} : ByteArray
[772] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[773] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[774] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[775] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[776] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[777] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[778] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[779] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[780] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[781] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[782] open (local)  out : A → ByteArray × ByteArray × ByteArray
[783] open (local)  a : work ≤ 2 ^ 60
[784] open (local)  a : work ≤ 2 ^ 80
[785] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[786] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[787] open  {frontF} : IxCC.AiurBackend.Driver.Front
[788] open  {idxF} : ℕ
[789] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[790] open  {ptrSlopeF} : ℕ
[791] open  {ptrSlackF} : ℕ
[792] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[793] open  {groupsF} : List (String × List String)
[794] open  {idF} : String → Except String ℕ
[795] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[796] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[797] open  {entryIdxF} : ℕ
[798] open  {keyF} : CertiFri.P3.Wire.Key
[799] open  {sysF} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[800] open  {packageBytesF} : ByteArray
[801] open  {vkBytesF} : ByteArray
[802] open  {sourceBytesF} : ByteArray
[803] open  {pinnedPkgDigestF} : ByteArray
[804] open  {pinnedVkDigestF} : ByteArray
[805] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[806] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[807] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[808] open  hsysF : keyF.toPinnedSystem = some sysF
[809] open  hdecF : CertiFri.P3.Wire.decodeKey vkBytesF = some keyF
[810] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[811] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[812] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[813] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[814] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[815] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[816] open  hTF : CertiFri.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[817] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[818] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[819] open  hblF : keyF.params.logBlowup = 2
[820] open  hqnF : 128 ≤ keyF.params.numQueries
[821] open  hqpowF : keyF.params.queryPowBits = 20
[822] open  {frontV} : IxCC.AiurBackend.Driver.Front
[823] open  {idxV} : ℕ
[824] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[825] open  {ptrSlopeV} : ℕ
[826] open  {ptrSlackV} : ℕ
[827] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[828] open  {groupsV} : List (String × List String)
[829] open  {idV} : String → Except String ℕ
[830] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[831] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[832] open  {entryIdxV} : ℕ
[833] open  {keyV} : CertiFri.P3.Wire.Key
[834] open  {packageBytesV} : ByteArray
[835] open  {vkBytesV} : ByteArray
[836] open  {sourceBytesV} : ByteArray
[837] open  {pinnedPkgDigestV} : ByteArray
[838] open  {pinnedVkDigestV} : ByteArray
[839] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[840] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[841] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[842] open  hsysV : keyV.toPinnedSystem = some sysV
[843] open  hdecV : CertiFri.P3.Wire.decodeKey vkBytesV = some keyV
[844] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[845] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[846] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[847] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[848] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[849] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[850] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[851] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[852] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[853] open  hblV : keyV.params.logBlowup = 2
[854] open  hqnV : 128 ≤ keyV.params.numQueries
[855] open  hqpowV : keyV.params.queryPowBits = 20
[856] open (local)  adv : ByteArray × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[857] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[858] open (local)  a : ∀ (vks : ByteArray × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[859] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[860] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[861] open (local)  a : work2 ≤ 2 ^ 60
[862] open (local)  a : work2 ≤ 2 ^ 80
[863] open  {rowCapF} : ℕ
[864] open  {rowCapV} : ℕ
[865] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[866] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[867] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[868] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[869] open  {fuelEraseMin} : ℕ
[870] open  {constFold} : Bool
[871] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true = Except.ok l
[872] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[873] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[874] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[875] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[876] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[877] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[878] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[879] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[880] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[881] open  hT : CertiFri.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[882] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2438
[883] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[884] open  hFuel : fuelEraseMin = 4611686018427387903
[885] open  hFold : constFold = true
[886] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[887] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[888] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 47127817145548800
[889] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[890] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[891] open  {u32D} : ℕ
[892] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[893] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[894] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[895] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[896] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[897] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[898] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[899] open  compiled : Aiur.Optimized.GenericArtifact specialized
[900] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[901] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[902] open  a : cfg.bits ≤ 24
[903] open  a : plan.WellFormedActivation
[904] open  {rom} : Aiur.WidthROM IxVM_A.F
[905] open  a : rom.Valid
[906] open  a : rom.entries.length ≤ 2 ^ 39
[907] open  d : IxVM.Refinement.Digest
[908] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[909] open  {output} : Aiur.WireValue IxVM_A.F
[910] open  {result} : Aiur.Value IxVM_A.F
[911] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[912] open  {root} : Aiur.Circuit.Message IxVM_A.F
[913] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[914] open  a : root.channel ∉ cfg.names
[915] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[916] open  a : rows.length ≤ 2 ^ 39
[917] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[918] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[919] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[920] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[921] open (local)  v : Aiur.SourceValue IxVM_A.F
[922] open  {kb} : ByteArray
[923] open  {r} : Aiur.SourceValue MultiStark.F
[924] open  {h} : Aiur.Heap MultiStark.F
[925] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[926] open (local)  c : StarkWire.U64List
[927] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[928] open (local)  a : StarkWire.u64ListLen c ≤ 18
[929] open (local)  hd : StarkWire.ShardHeader
[930] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[931] open (local)  b : ℕ
[932] open (local)  a : b ∈ hd.active.toL
[933] open (local)  a : b ∈ hd.logDegrees.toL
[934] open (local)  xs : StarkWire.U64List
[935] open (local)  a : xs ∈ hd.claims.toL
[936] open (local)  x : StarkWire.U64Bytes
[937] open (local)  a : x ∈ xs.toL
[938] open (local)  m : StarkWire.BatchMessage
[939] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[940] open (local)  a : x ∈ m.args.toL
[941] open (local)  p : StarkWire.ShardProof
[942] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[943] open (local)  a : b ∈ p.active.toL
[944] open (local)  e : StarkWire.ExtGl
[945] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[946] open (local)  a : b ∈ p.logDegrees.toL
[947] open (local)  c : StarkWire.DigestBytesList
[948] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[949] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[950] open (local)  bo : StarkWire.BatchMultiOpening
[951] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[952] open (local)  xss : StarkWire.U64ListList
[953] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[954] open (local)  a : xs ∈ xss.toL
[955] open (local)  d : StarkWire.DigestBytes
[956] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[957] open (local)  st : StarkWire.CommitPhaseMultiStep
[958] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[959] open (local)  es : StarkWire.ExtGlList
[960] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[961] open (local)  a : e ∈ Refine.ProofDes.extsL es
[962] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[963] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[964] open (local)  ess : StarkWire.ExtGlListList
[965] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[966] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[967] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[968] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[969] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[970] open  {s} : Aiur.Generic.Source MultiStark.F
[971] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[972] open  {C} : StarkWire.SysCircuitList
[973] open  {I} : StarkWire.OptIdxList
[974] open  {A} : StarkWire.NatList
[975] open  {av} : Aiur.SourceValue MultiStark.F
[976] open  {idv} : Aiur.SourceValue MultiStark.F
[977] open  {prv} : Aiur.SourceValue MultiStark.F
[978] open  {t} : Aiur.Heap MultiStark.F
[979] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[980] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[981] open  ha : Refine.RepNatList h A av
[982] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[983] open  {vi} : Aiur.SourceValue MultiStark.F
[984] open  {ai} : Aiur.SourceValue MultiStark.F
[985] open  {aidx} : Aiur.SourceValue MultiStark.F
[986] open  {vb} : Aiur.SourceValue MultiStark.F
[987] open  {dh} : Aiur.SourceValue MultiStark.F
[988] open  {vpd} : Aiur.SourceValue MultiStark.F
[989] open  {addr1} : Aiur.SourceValue MultiStark.F
[990] open  {as1} : Aiur.SourceValue MultiStark.F
[991] open  {w1} : Aiur.SourceValue MultiStark.F
[992] open  {as2} : Aiur.SourceValue MultiStark.F
[993] open  {addr2} : Aiur.SourceValue MultiStark.F
[994] open  {as3} : Aiur.SourceValue MultiStark.F
[995] open  {w2} : Aiur.SourceValue MultiStark.F
[996] open  {astop} : Aiur.SourceValue MultiStark.F
[997] open  {vP} : Aiur.SourceValue MultiStark.F
[998] open  {sP} : Aiur.SourceValue MultiStark.F
[999] open  {mV} : Aiur.Heap MultiStark.F
[1000] open  {mA} : Aiur.Heap MultiStark.F
[1001] open  {m1} : Aiur.Heap MultiStark.F
[1002] open  {mh} : Aiur.Heap MultiStark.F
[1003] open  {mpd} : Aiur.Heap MultiStark.F
[1004] open  {m2} : Aiur.Heap MultiStark.F
[1005] open  {m3} : Aiur.Heap MultiStark.F
[1006] open  {m4} : Aiur.Heap MultiStark.F
[1007] open  {m5} : Aiur.Heap MultiStark.F
[1008] open  {mP} : Aiur.Heap MultiStark.F
[1009] open  {mS} : Aiur.Heap MultiStark.F
[1010] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1011] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1012] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1013] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1014] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1015] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1016] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1017] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1018] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1019] open  {cP} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1020] open  {cS} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1021] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 80] h vb m1 cs1
[1022] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [vb] m1 dh mh csh
[1023] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh] mh vpd mpd cspd
[1024] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1025] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1026] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1027] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1028] open  epa1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr1] m5 vP mP cP
[1029] open  epa2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_pack_address" [addr2] mP sP mS cS
[1030] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] mS vi mV cV
[1031] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1032] open  {B} : StarkWire.BatchProof
[1033] open  {bv} : Aiur.SourceValue MultiStark.F
[1034] open  {found} : Aiur.SourceValue MultiStark.F
[1035] open  {h'} : Aiur.Heap MultiStark.F
[1036] open  checked : Refine.Aggr.FixedBatch.check s = true
[1037] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1038] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1039] open  rep : Refine.RepBatch h B bv
[1040] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1041] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1042] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1043] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1044] open (local)  a : a ∈ bounds
[1045] open (local)  a : a ∈ budget
[1046] open (local)  a : a ∈ widths
[1047] open (local)  a : a ∈ unseg
[1048] open (local)  a : a ∈ challenges
[1049] open (local)  a : a ∈ messages
[1050] open (local)  a : a ∈ shards
[1051] open (local)  a : a ∈ zero
[1052] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1053] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1054] open  {cb} : ByteArray
[1055] open  key : WireBridge.FixedChild.checkKey kb = true
[1056] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1057] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1058] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1059] open  {pb} : ByteArray
[1060] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1061] open  {dv} : Aiur.SourceValue MultiStark.F
[1062] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1063] open (local)  name : String
[1064] open (local)  a : name ∈ Refine.retainedNames
[1065] open (local)  j : ℕ
[1066] open (local)  a : a ∈ vc
[1067] open (local)  X : StarkWire.U64ListList
[1068] open (local)  a : Refine.RepU64ListList t X found
[1069] open (local)  a : a ∈ bs
[1070] open  {d} : StarkWire.Digest32Words
[1071] open  {key} : Aiur.SourceValue MultiStark.F
[1072] open  {da} : Aiur.SourceValue MultiStark.F
[1073] open  {ad} : Aiur.SourceValue MultiStark.F
[1074] open  {out} : Aiur.SourceValue MultiStark.F
[1075] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.keyDigest kb.data.toList) = true
[1076] open  canon : Refine.Aggr.WordsCanon d
[1077] open  index : Refine.Canon idx
[1078] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, Refine.Aggr.wordsV d, da, Refine.natV idx, ai, ad] h out h' cs
[1079] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1080] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1081] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1082] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1083] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1084] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1085] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1086] open (local)  a : kb.size < 2 ^ 40
[1087] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1088] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1089] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1090] open  klen : kb.size < 2 ^ 40
[1091] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1092] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1093] open  bound : kb.size < 2 ^ 64
[1094] open  {spec} : Aiur.SourceValue MultiStark.F
[1095] open  {binding} : Aiur.SourceValue MultiStark.F
[1096] open  {cert} : Aiur.SourceValue MultiStark.F
[1097] open  ok : Refine.Aggr.FixedBinding.check s = true
[1098] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1099] open (local)  a : a ∈ calls
[1100] open  {od} : Aiur.SourceValue MultiStark.F
[1101] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1102] open (local)  a : a ∈ cl
[1103] open (local)  a : a ∈ cr
[1104] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1105] open  {kind} : Aiur.SourceValue MultiStark.F
[1106] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1107] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1108] open (local)  a : a ∈ external
[1109] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1110] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1111] open  valid : WireBridge.FixedChild.checkKey kb = true
[1112] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1113] open  {hv} : Aiur.SourceValue MultiStark.F
[1114] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1115] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1116] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1117] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1118] open  hh : Refine.RepShardHeaderList h B.headers hv
[1119] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1120] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1121] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1122] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1123] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1124] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1125] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1126] open  {mv} : Aiur.SourceValue MultiStark.F
[1127] open  {nv} : Aiur.SourceValue MultiStark.F
[1128] open  {z} : Aiur.SourceValue MultiStark.F
[1129] open  {l} : Aiur.SourceValue MultiStark.F
[1130] open  {f} : Aiur.SourceValue MultiStark.F
[1131] open  {input} : Aiur.SourceValue MultiStark.F
[1132] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1133] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1134] open  sample : Refine.Lenient.SampleBound 64 calls
[1135] open  hm : Refine.RepBatchMessageList h B.messages mv
[1136] open  hn : Refine.RepOpenedRound h B.pinned nv
[1137] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1138] open  {NA} : ℕ
[1139] open  {NV} : ℕ
[1140] open  {vA} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1141] open  {vV} : CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool
[1142] open  {hvA} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1143] open  {hvV} : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1144] open  {d₀} : CertiFri.P3.Digest
[1145] open  {dA} : CertiFri.P3.Digest
[1146] open  {l} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1147] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1148] open  hrA : kA.preprocessedCommit = some #[d₀]
[1149] open  hwA : kA.wireOk = true
[1150] open  hckA : (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1151] open  hkey : node.1 = vkA
[1152] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1153] open  hroot : ∀ (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest), (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → CertiFri.Merkle.root (CertiFri.P3.ByteOracle.baseHasherOf CertiFri.P3.DomainSep.v6Batch G) (CertiFri.Exec.Stark.fixedMatsF CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1154] open  hne : dA ≠ d₀
[1155] open  {ap} : AggregatePure.AllowedParams
[1156] open  {ad} : StarkWire.Digest32Words
[1157] open  {od} : StarkWire.Digest32Words
[1158] open  {rootV} : CertiFri.P3.Digest
[1159] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1160] open  hdecV : CertiFri.P3.Wire.decodeKey kb = some kV
[1161] open  hrV : kV.preprocessedCommit = some #[rootV]
[1162] open  hidxV : ap.verifyIdx = idxV
[1163] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1164] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1165] open  {rootA} : CertiFri.P3.Digest
[1166] open  {idxA} : ℕ
[1167] open  hrA : kA.preprocessedCommit = some #[rootA]
[1168] open  hpinA : ap.selfVkDigest = Refine.Aggr.keyDigest vkA.data.toList
[1169] open  hidxA : ap.aggrIdx = idxA
[1170] open  hkSize : vkA.size < 2 ^ 40
[1171] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1172] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1173] open (local)  a : a = b
[1174] open (local)  a : node.2.2.size < 2 ^ 40
[1175] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1176] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1177] open  hsize : node.2.2.size < 2 ^ 40
[1178] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1179] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1180] open  {k} : CertiFri.P3.Wire.Key
[1181] open  hd : CertiFri.P3.Wire.decodeKey vk = some k
[1182] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1183] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1184] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1185] open  {m} : Aiur.Heap MultiStark.F
[1186] open  {n} : Aiur.Heap MultiStark.F
[1187] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1188] open  {v} : Aiur.SourceValue MultiStark.F
[1189] open  {a} : Aiur.Heap MultiStark.F
[1190] open  {b} : Aiur.Heap MultiStark.F
[1191] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1192] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1193] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1194] open  claims : Refine.Aggr.FixedClaims.check s = true
[1195] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1196] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1197] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1198] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1199] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1200] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1201] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1202] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1203] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1204] open  {sys} : Aiur.SourceValue MultiStark.F
[1205] open  {allowed} : Aiur.SourceValue MultiStark.F
[1206] open  {unit} : Aiur.SourceValue MultiStark.F
[1207] open  {mid} : Aiur.Heap MultiStark.F
[1208] open  {child} : Aiur.Heap MultiStark.F
[1209] open  {d} : Aiur.Heap MultiStark.F
[1210] open  {e} : Aiur.Heap MultiStark.F
[1211] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1212] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1213] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1214] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1215] open  canon : Refine.Aggr.WordsCanon ap.selfVkDigest
[1216] open  idx : Refine.Canon ap.aggrIdx
[1217] open  adOk : Refine.Aggr.WordsCanon ad
[1218] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest] h sys mid loadCalls
[1219] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1220] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1221] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1222] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1223] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1224] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1225] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1226] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1227] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1228] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1229] open (local)  a : pb.size < 2 ^ 40
[1230] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey (kb, cb, pb).1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1231] open  ok : Refine.Aggr.FixedComp.check s = true
[1232] open  steps : Refine.Aggr.FixedComp.Steps s
[1233] open  {c} : StarkWire.SysCircuit
[1234] open  {row} : Array ℕ
[1235] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1236] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1237] open  hw : Refine.StarkVerifier.CircuitWf c
[1238] open  {ctx} : CompressWrapPure.EvalCtx
[1239] open  {lch} : StarkWire.ExtGl
[1240] open  {fch} : StarkWire.ExtGl
[1241] open  {accp} : StarkWire.ExtGl
[1242] open  {naccp} : StarkWire.ExtGl
[1243] open  {alpha} : StarkWire.ExtGl
[1244] open  {inorm} : ℕ
[1245] open  {vm} : Aiur.SourceValue MultiStark.F
[1246] open  {vmn} : Aiur.SourceValue MultiStark.F
[1247] open  {vp} : Aiur.SourceValue MultiStark.F
[1248] open  {vpn} : Aiur.SourceValue MultiStark.F
[1249] open  {vs2} : Aiur.SourceValue MultiStark.F
[1250] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1251] open  {vpub} : Aiur.SourceValue MultiStark.F
[1252] open  {vf} : Aiur.SourceValue MultiStark.F
[1253] open  {vl} : Aiur.SourceValue MultiStark.F
[1254] open  {vt} : Aiur.SourceValue MultiStark.F
[1255] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1256] open  hfch : Refine.ExtOk fch
[1257] open  halpha : Refine.ExtOk alpha
[1258] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1259] open  code : Refine.Aggr.FixedDispatch.check s = true
[1260] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1261] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1262] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1263] open (local)  a : a ∈ child
[1264] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1265] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1266] open  sample : Refine.Lenient.SampleBound 64 cs
[1267] open  {blob} : List UInt8
[1268] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1269] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od cs 17
[1270] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1271] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1272] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1273] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1274] open  hfalse : ¬ExtStmt od
[1275] open (local)  kind : Bool
[1276] open (local)  d : StarkWire.Digest32Words
[1277] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1278] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1279] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1280] open  {shape} : ℕ
[1281] open  hlo : 2 ≤ shape
[1282] open  hhi : shape ≤ 9
[1283] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od shape
[1284] open  ok : Refine.Aggr.FixedEntry.check s = true
[1285] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1286] open  {base} : ℕ
[1287] open  {ns} : StarkWire.SysNodeList
[1288] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1289] open  ok : Refine.Aggr.FixedEval.check s = true
[1290] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1291] open  i : ℕ
[1292] open  {f} : ℕ
[1293] open  hi : i < StarkWire.sysNodeListLen ns
[1294] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1295] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1296] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1297] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1298] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1299] open  samples : Refine.Lenient.SampleBound 64 cs
[1300] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1301] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1302] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1303] open  {start} : ℕ
[1304] open  {args} : StarkWire.NatList
[1305] open  {gv} : CompressWrapPure.ExtTriple
[1306] open  {vg0} : Aiur.SourceValue MultiStark.F
[1307] open  {vg1} : Aiur.SourceValue MultiStark.F
[1308] open  {vg2} : Aiur.SourceValue MultiStark.F
[1309] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1310] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1311] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1312] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1313] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1314] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1315] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1316] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1317] open  {i} : ℕ
[1318] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1319] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1320] open  hb : base < 2 ^ 32
[1321] open  hi : Refine.Canon i
[1322] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1323] open  {expected} : StarkWire.Digest32Words
[1324] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1325] open  hd : Refine.Aggr.WordsCanon d
[1326] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [Refine.Aggr.wordsV d] h r h' calls
[1327] open  {tl} : StarkWire.U64List
[1328] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1329] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1330] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1331] open (local)  i : ℕ
[1332] open (local)  a : i < 8
[1333] open  {lcount} : ℕ
[1334] open  {k} : ℕ
[1335] open  {inj} : CompressWrapPure.ExtTriple
[1336] open  {bv} : CompressWrapPure.ExtTriple
[1337] open  ok : Refine.Aggr.FixedLogup.check s = true
[1338] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1339] open  hlc : lcount < 2 ^ 16
[1340] open  hk1 : 1 ≤ k
[1341] open  hk : k ≤ 8
[1342] open  hgv : Refine.StarkVerifier.TripOk gv
[1343] open  lks : StarkWire.SysLookupList
[1344] open  {acc} : StarkWire.ExtGl
[1345] open  {j} : ℕ
[1346] open  {g} : ℕ
[1347] open  {rem} : ℕ
[1348] open  {p0} : StarkWire.ExtGl
[1349] open  {p1} : StarkWire.ExtGl
[1350] open  {p2} : StarkWire.ExtGl
[1351] open  {r0} : StarkWire.ExtGl
[1352] open  {r1} : StarkWire.ExtGl
[1353] open  {r2} : StarkWire.ExtGl
[1354] open  hacc : Refine.ExtOk acc
[1355] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1356] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1357] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1358] open  hg : g ≤ j
[1359] open  hr1 : 1 ≤ rem
[1360] open  hrk : rem ≤ k
[1361] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1362] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1363] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1364] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1365] open  hi : i < tbl.circuits.size
[1366] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1367] open  {base} : Aiur.SourceValue MultiStark.F
[1368] open  {zeros} : Aiur.SourceValue MultiStark.F
[1369] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1370] open  {md} : Aiur.SourceValue MultiStark.F
[1371] open  {lookup} : Aiur.SourceValue MultiStark.F
[1372] open  {nlk} : Aiur.SourceValue MultiStark.F
[1373] open  {k} : Aiur.SourceValue MultiStark.F
[1374] open  {mw} : Aiur.SourceValue MultiStark.F
[1375] open  {pw} : Aiur.SourceValue MultiStark.F
[1376] open  {ph} : Aiur.SourceValue MultiStark.F
[1377] open  {s2w} : Aiur.SourceValue MultiStark.F
[1378] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1379] open  atCircuit : C.toL[i]? = some c
[1380] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1381] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1382] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1383] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1384] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1385] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1386] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1387] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1388] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1389] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1390] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1391] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1392] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1393] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1394] open  a : i < StarkWire.sysNodeListLen ns
[1395] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1396] open  {S} : StarkWire.SysKey
[1397] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1398] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1399] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1400] open  {ids} : StarkWire.NatList
[1401] open  {circs} : StarkWire.SysCircuitList
[1402] open  {pis} : StarkWire.OptIdxList
[1403] open  {lds} : StarkWire.NatList
[1404] open  {accs} : StarkWire.ExtGlList
[1405] open  {s1} : StarkWire.OpenedRound
[1406] open  {s2} : StarkWire.OpenedRound
[1407] open  {q} : StarkWire.OpenedRound
[1408] open  {po} : StarkWire.PreprocessedOpt
[1409] open  {zeta} : StarkWire.ExtGl
[1410] open  {vc} : Aiur.SourceValue MultiStark.F
[1411] open  {va} : Aiur.SourceValue MultiStark.F
[1412] open  {v1} : Aiur.SourceValue MultiStark.F
[1413] open  {v2} : Aiur.SourceValue MultiStark.F
[1414] open  {vpo} : Aiur.SourceValue MultiStark.F
[1415] open  {vq} : Aiur.SourceValue MultiStark.F
[1416] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1417] open  {vlch} : Aiur.SourceValue MultiStark.F
[1418] open  {vfch} : Aiur.SourceValue MultiStark.F
[1419] open  {valpha} : Aiur.SourceValue MultiStark.F
[1420] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1421] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1422] open  _hc : Refine.RepNatList h ids vc
[1423] open  _hp : Refine.RepOptIdxList h pis vp
[1424] open  _hl : Refine.RepNatList h lds vl
[1425] open  _ha : Refine.RepExtList h accs va
[1426] open  _h1 : Refine.RepOpenedRound h s1 v1
[1427] open  _h2 : Refine.RepOpenedRound h s2 v2
[1428] open  _hpo : Refine.RepPrepOpt h po vpo
[1429] open  _hq : Refine.RepOpenedRound h q vq
[1430] open  _haccp : Refine.RepExt h accp vaccp
[1431] open  _hlch : Refine.RepExt h lch vlch
[1432] open  _hfch : Refine.RepExt h fch vfch
[1433] open  _halpha : Refine.RepExt h alpha valpha
[1434] open  _hzeta : Refine.RepExt h zeta vzeta
[1435] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1436] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1437] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1438] open  {lk} : Aiur.SourceValue MultiStark.F
[1439] open  {rk} : Aiur.SourceValue MultiStark.F
[1440] open  ok : Refine.Aggr.FixedPair.check s = true
[1441] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1442] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1443] open  {out} : StarkWire.Digest32Words
[1444] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1445] open (local)  a : child = Refine.Aggr.wordsV d
[1446] open (local)  a : Refine.Aggr.WordsCanon d
[1447] open (local)  a : Refine.Aggr.WordsCanon out
[1448] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1449] open  dv : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1450] open  da : Refine.Aggr.WordsCanon ap.selfVkDigest
[1451] open  vi : Refine.Canon ap.verifyIdx
[1452] open  ai : Refine.Canon ap.aggrIdx
[1453] open  auth : Refine.Aggr.WordsCanon ad
[1454] open  recursive : Bool
[1455] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1456] open  {c} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns α
[1457] open  hc : c.QueryBound Q
[1458] open  code : Refine.Aggr.FixedParent.check s = true
[1459] open  output : Refine.Aggr.WordsCanon od
[1460] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1461] open (local)  a : shape < 10
[1462] open (local)  a : 10 ≤ shape
[1463] open (local)  a : shape ≤ 12
[1464] open (local)  a : 13 ≤ shape
[1465] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1466] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1467] open  {H} : StarkWire.ShardHeaderList
[1468] open  {P} : StarkWire.OpenedRound
[1469] open  {pv} : Aiur.SourceValue MultiStark.F
[1470] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1471] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1472] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1473] open  hP : Refine.StarkVerifier.RepRound h P pv
[1474] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1475] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1476] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1477] open  {pins} : StarkWire.ExtGlListList
[1478] open  a : Refine.RepNatList h A av
[1479] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1480] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1481] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1482] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1483] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1484] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1485] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1486] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1487] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1488] open  {c} : StarkWire.DigestBytesList
[1489] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1490] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1491] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1492] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1493] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1494] open (local)  a : a ∈ lc
[1495] open (local)  a : a ∈ rc
[1496] open  {vk} : StarkWire.Digest32Words
[1497] open  {selfVk} : StarkWire.Digest32Words
[1498] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1499] open  canon : Refine.Aggr.WordsCanon vk
[1500] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [Refine.Aggr.wordsV vk, Refine.Aggr.wordsV selfVk, od] h r t cs
[1501] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1502] open  vk : Refine.Aggr.WordsCanon ap.ixvmVkDigest
[1503] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [Refine.Aggr.wordsV ap.ixvmVkDigest, Refine.Aggr.wordsV ap.selfVkDigest, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1504] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1505] open  {out} : StarkWire.ByteList
[1506] open  {pb} : StarkWire.ByteList
[1507] open  {pre} : Refine.Range.Preamble
[1508] open  {c} : Aiur.Heap MultiStark.F
[1509] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1510] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1511] open  stmt : (AggregatePure.aggrParseRange out).ok = 1
[1512] open  addr : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1513] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1514] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1515] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1516] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1517] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1518] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (AggregatePure.aggrParseRange out).lo) (Refine.u64V (AggregatePure.aggrParseRange out).hi) (Refine.extV (AggregatePure.aggrParseRange out).residual) hv pv z l f input c t
[1519] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1520] open (local)  a : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) ≤ 65536
[1521] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1522] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1523] open (local)  a : k.size < 2 ^ 40
[1524] open (local)  a : p.size < 2 ^ 40
[1525] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1526] open (local)  {l} : StarkWire.ByteList
[1527] open (local)  {r} : StarkWire.ByteList
[1528] open (local)  {ls} : List StarkWire.ByteList
[1529] open (local)  {rs} : List StarkWire.ByteList
[1530] open (local)  a : Refine.Range.stmtDigest j.leftBytes = Refine.Range.stmtDigest l
[1531] open (local)  a : Refine.Range.stmtDigest j.rightBytes = Refine.Range.stmtDigest r
[1532] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1533] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1534] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1535] open  {bytes} : List StarkWire.ByteList
[1536] open  {xs} : List StarkWire.ByteList
[1537] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1538] open  nc : ¬Refine.Range.Collision xs
[1539] open  sub : bytes ⊆ xs
[1540] open (local)  {pb} : StarkWire.ByteList
[1541] open (local)  {pre} : Refine.Range.Preamble
[1542] open (local)  a : pb ∈ xs
[1543] open (local)  a : AggregatePure.bytesToAddr pb = (AggregatePure.aggrParseRange out).batchDigest
[1544] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1545] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1546] open (local)  {out} : StarkWire.ByteList
[1547] open (local)  {bytes} : List StarkWire.ByteList
[1548] open (local)  a : Refine.Range.stmtDigest bs = Refine.Range.stmtDigest out
[1549] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1550] open  {da} : StarkWire.Digest32Words
[1551] open  {c} : StarkWire.U64List
[1552] open  canon : Refine.Aggr.WordsCanon da
[1553] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, Refine.Aggr.wordsV da] h sys mid loadCalls
[1554] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1555] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1556] open  width : StarkWire.u64ListLen c = 18
[1557] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1558] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1559] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1560] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1561] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1562] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1563] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1564] open  baseOk : base < 2 ^ 32
[1565] open  canon : Refine.Canon i
[1566] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1567] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1568] open  hit : tbl.circuits[i]? = some row
[1569] open  {zs} : StarkWire.NatList
[1570] open  ok : Refine.Aggr.FixedRoots.check s = true
[1571] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1572] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1573] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1574] open  hacc : Refine.RepExt h acc va
[1575] open  halpha : Refine.RepExt h alpha valpha
[1576] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1577] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1578] open  {st} : CompressWrapPure.ChallengerState
[1579] open  {ip} : Aiur.SourceValue MultiStark.F
[1580] open  {op} : Aiur.SourceValue MultiStark.F
[1581] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1582] open  a : ∀ c ∈ cs', c ∈ cs
[1583] open  a : Refine.Transcript.ChRep h st ip op
[1584] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1585] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1586] open (local)  a : j < k
[1587] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1588] open (local)  a : j ≤ k
[1589] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1590] open  {hd} : StarkWire.ShardHeader
[1591] open  {shard} : ℕ
[1592] open  {q} : StarkWire.ShardProof
[1593] open  {inp} : StarkWire.ByteList
[1594] open  {z0} : StarkWire.ExtGl
[1595] open  {qv} : Aiur.SourceValue MultiStark.F
[1596] open  {iv} : Aiur.SourceValue MultiStark.F
[1597] open  {lv} : Aiur.SourceValue MultiStark.F
[1598] open  {fv} : Aiur.SourceValue MultiStark.F
[1599] open  {zv} : Aiur.SourceValue MultiStark.F
[1600] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1601] open  ood : Refine.Aggr.FixedShard.Ood s S
[1602] open  hSok : Refine.StarkVerifier.SysOk S
[1603] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1604] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1605] open  hHd : Refine.RepShardHeader h hd hv
[1606] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1607] open  hShard : shard < 2 ^ 32
[1608] open  hQ : Refine.RepProof h q qv
[1609] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1610] open  hInp : Refine.RepBytes h inp iv
[1611] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1612] open  hLch : Refine.RepExt h lch lv
[1613] open  hFch : Refine.RepExt h fch fv
[1614] open  hZ0 : Refine.RepExt h z0 zv
[1615] open  hPins : Refine.RepExtListList h pins nv
[1616] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1617] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1618] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1619] open  hb : Refine.StarkVerifier.Bounded cs
[1620] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1621] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1622] open  {acc} : Aiur.SourceValue MultiStark.F
[1623] open  a : calls ⊆ cs
[1624] open  a : Refine.RepShardHeaderList h B.headers hv
[1625] open  a : Refine.RepProofList h B.proofs pv
[1626] open  a : Refine.RepOpenedRound h B.pinned nv
[1627] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1628] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1629] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1630] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1631] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1632] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1633] open  {active} : StarkWire.SysCircuitList
[1634] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1635] open  ha : Refine.RepNatList h ids idv
[1636] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1637] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1638] open  hp : Refine.RepExtListList h pins pv
[1639] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1640] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1641] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1642] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1643] open  {d} : ℕ
[1644] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1645] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1646] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1647] open (local)  a : cs ∈ traces
[1648] open (local)  ⦃a⦄ : StarkWire.ByteList
[1649] open (local)  a : a ∈ bytes
[1650] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1651] open (local)  a : rn ∈ recNodes
[1652] open (local)  a : rn.2.2.size < 2 ^ 40
[1653] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1654] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1655] open (local)  a : cs ∈ sum.traces
[1656] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1657] open (local)  a : lf ∈ sum.leaves
[1658] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1659] open (local)  a : rn ∈ sum.recNodes
[1660] open (local)  ex : StarkWire.Digest32Words
[1661] open (local)  a : ex ∈ sum.externals
[1662] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1663] open  hsome : read n = some step
[1664] open  hne : step.od ≠ od
[1665] open  hnone : read n = none
[1666] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1667] open  vkA : ByteArray
[1668] open  blob : List UInt8
[1669] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1670] open  od : StarkWire.Digest32Words
[1671] open  hread : read n = some step
[1672] open  had : step.ad = Refine.Aggr.keyDigest blob
[1673] open  hod : step.od = od
[1674] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Range.stmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Range.stmtDigest j.rightBytes))
[1675] open (local)  a : blob' = blob
[1676] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1677] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.leftBytes)
[1678] open (local)  a : nL.1 = vkA
[1679] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1680] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest j.rightBytes)
[1681] open (local)  a : nR.1 = vkA
[1682] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) od 12
[1683] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1684] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1685] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1686] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1687] open  hrecRange : ∀ {blob' : List UInt8} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.keyDigest blob) true (Refine.Range.stmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.keyDigest blob) (Refine.Range.stmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Range.stmtDigest bs)
[1688] open  hinv : Refine.Range.rangeHi (AggregatePure.aggrParseRange out) < Refine.Range.rangeLo (AggregatePure.aggrParseRange out)
[1689] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision (out :: hashed)
[1690] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1691] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Range.stmtDigest j.outBytes → Refine.Range.rangeHi (AggregatePure.aggrParseRange j.leftBytes) ≠ Refine.Range.rangeLo (AggregatePure.aggrParseRange j.rightBytes)
[1692] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1693] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1694] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1695] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1696] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 80 → Refine.Aggr.keyDigest blob = Refine.Aggr.keyDigest blob' → shape < 19 → calls ⊆ step.cs → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1697] open  {cd} : StarkWire.Digest32Words
[1698] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.keyDigest blob) cd → c.1 = vkA → read c = none
[1699] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1700] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1701] open  hdec : CertiFri.P3.Wire.decodeKey vkA = some kA
[1702] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true = true
[1703] open  hs : kA.toPinnedSystem = some sysA
[1704] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1705] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1706] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1707] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1708] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1709] open (local)  a : c ∈ cs
[1710] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1711] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1712] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1713] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1714] open  {P} : CertiFri.Stark.Profile
[1715] open  {balance} : Bool
[1716] open  {plain} : Bool
[1717] open  checked : P.keyChecksPinnedImported CertiFri.Stark.Preset.binary kb T balance plain = true
[1718] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1719] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1720] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1721] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1722] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1723] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1724] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1725] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1726] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1727] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1728] open  a : i < 65536
[1729] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1730] open  a : Refine.RepShardHeader h hd hv
[1731] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1732] open  a : Refine.RepProof h q pv
[1733] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1734] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1735] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1736] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1737] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1738] open  a : Refine.RepExtListList h pins nv
[1739] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1740] open  ok : Refine.Aggr.FixedWeights.check s = true
[1741] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1742] open  count : Refine.Canon tbl.circuits.size
[1743] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1744] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1745] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true = Except.ok l
[1746] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1747] open  {maxDepth} : ℕ
[1748] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1749] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1750] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1751] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1752] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1753] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1754] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1755] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1756] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1757] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1758] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1759] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1760] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1761] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1762] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1763] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1764] open (local)  a : rom.Valid
[1765] open (local)  a : rom.entries.length ≤ rowCap
[1766] open (local)  a : rows.length ≤ rowCap
[1767] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1768] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1769] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1770] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1771] open (local)  a : kv ∈ p.consts
[1772] open (local)  a : kv ∈ p.blobs
[1773] open (local)  a : kv ∈ p.roles
[1774] open (local)  a : kv ∈ p.trees
[1775] open (local)  a : kv ∈ p.advice
[1776] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1777] open  root : n.1 = CertiFri.P3.Wire.encodeKey kA
[1778] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1779] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1780] open  log : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1781] open (local)  {ap} : AggregatePure.AllowedParams
[1782] open (local)  {w} : AggregatePure.ChildProofWitness
[1783] open (local)  {dig} : StarkWire.Digest32Words
[1784] open (local)  a : AggregateSpec.TreeUsesChild t w
[1785] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1786] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1787] open  {blob} : ByteArray
[1788] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1789] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1790] open  {allow} : StarkWire.ByteList
[1791] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1792] open  canonical : CompressWrapSpec.ValidBytes allow
[1793] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1794] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1795] open  {pre} : ByteArray × ByteArray → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1796] open  {Valid} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1797] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1798] open  {ko} : CertiFri.P3.Digest
[1799] open  {cp} : ByteArray × ByteArray
[1800] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1801] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1802] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (CertiFri.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1803] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1804] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1805] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1806] open (local)  a : cb.size < 2 ^ 35
[1807] open (local)  a : n.2.1.size < 2 ^ 35
[1808] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1809] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1810] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1811] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1812] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1813] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1814] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1815] open (local)  a : evalLeaves = []
[1816] open (local)  a : pCtx.hasAxioms = true
[1817] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1818] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1819] open (local)  a : c₀ ∈ block
[1820] open (local)  addr : IxCCAiur.IxVM.Wire.DigestWords
[1821] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1822] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1823] open (local)  a : p.advice = []
[1824] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1825] open (local)  a : seeds = []
[1826] open (local)  a : IxCCAiur.IxVM.Wire.DigestWords
[1827] open (local)  a : a ∈ seeds
[1828] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1829] open (local)  refClaim : ByteArray
[1830] open (local)  refRoleBytes : ByteArray
[1831] open (local)  refConstBytes : ByteArray
[1832] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1833] open (local)  falseAddr : IxCCAiur.IxVM.Wire.DigestWords
[1834] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1835] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1836] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1837] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.DigestWords), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddrWords (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1838] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1839] open  {entryA} : String
[1840] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1841] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1842] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1843] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1844] open  {pkgBytesV} : ByteArray
[1845] open  {srcBytesV} : ByteArray
[1846] open  {pinnedPkgV} : ByteArray
[1847] open  {pinnedVkV} : ByteArray
[1848] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1849] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1850] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1851] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1852] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1853] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1854] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1855] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1856] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1857] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1858] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1859] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1860] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1861] open (local)  {tbl} : List ByteArray
[1862] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1863] open (local)  t : AggregatePure.AggrTreeWitness
[1864] open (local)  a : t.rootStep = w
[1865] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1866] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1867] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1868] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1869] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1870] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1871] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1872] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1873] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1874] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1875] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1876] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1877] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1878] open (local)  tbl : List ByteArray
[1879] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1880] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1881] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1882] open  view : IxVM.Refinement.View
[1883] open  hashedBlobs : List ByteArray
[1884] open  refs : List ByteArray
[1885] open  b₀ : Address
[1886] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1887] open  Dep : Address → Address → Prop
[1888] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1889] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1890] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1891] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1892] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1893] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1894] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1895] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1896] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1897] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1898] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1899] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1900] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1901] open  {root} : CertiFri.P3.Digest
[1902] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1903] open  hk : n.1 = CertiFri.P3.Wire.encodeKey k
[1904] open  hd : CertiFri.P3.Wire.decodeKey n.1 = some k
[1905] open  hr : k.preprocessedCommit = some #[root]
[1906] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1907] open (local)  a : kind = 1
[1908] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1909] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1910] open  {s} : AggregatePure.AggrStepWitness
[1911] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1912] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1913] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1914] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1915] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1916] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1917] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1918] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1919] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1920] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1921] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1922] open  hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1923] open  hvV : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1924] open  l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[1925] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1926] open (local)  s : AggregatePure.AggrStepWitness
[1927] open (local)  a : raw m = some s
[1928] open (local)  idxV : ℕ
[1929] open (local)  blob : ByteArray
[1930] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1931] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1932] open  {ch} : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[1933] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[1934] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[1935] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[1936] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[1937] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[1938] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1939] open  {entryV} : String
[1940] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[1941] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[1942] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1943] open  {ι} : Type
[1944] open  {setup} : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K
[1945] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1946] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1947] open  {wt} : ι → CertiFri.P3.DomainSep.KeyedInput → ℕ
[1948] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1949] open  {κ} : ℕ → ℕ → ℝ
[1950] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1951] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1952] open  {A} : Type
[1953] open  adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1954] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1955] open  {W} : ι → ℕ
[1956] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1957] open  hcl : Class A adv root
[1958] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1959] open  depth : ℕ
[1960] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1961] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1962] open  {pA} : CertiFri.Stark.Profile
[1963] open  {pV} : CertiFri.Stark.Profile
[1964] open  {sA} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1965] open  {sV} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1966] open  {tA} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1967] open  {tV} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1968] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1969] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[1970] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[1971] open (local)  i : Bool
[1972] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[1973] open  {pkgBytesF} : ByteArray
[1974] open  {srcBytesF} : ByteArray
[1975] open  {pinnedPkgF} : ByteArray
[1976] open  {pinnedVkF} : ByteArray
[1977] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[1978] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[1979] open  {keyO} : CertiFri.P3.Wire.Key
[1980] open  {sysO} : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[1981] open  {TO} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[1982] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1983] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[1984] open  hsysO : keyO.toSystem = some sysO
[1985] open  hckO : keyO.check = true
[1986] open  hwO : keyO.wireOk = true
[1987] open  hrootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[1988] open  hkcO : Pf.keyChecksOneShardImported pre (CertiFri.P3.Wire.encodeKey keyO) TO false true = true
[1989] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1990] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[1991] open (local)  WF : ℕ
[1992] open (local)  WO : ℕ
[1993] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[1994] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[1995] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[1996] open (local)  outF : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[1997] open (local)  outerOut : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[1998] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[1999] open (local)  a : Class (((CertiFri.P3.Digest × CertiFri.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[2000] open (local)  WI : Bool → ℕ
[2001] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2002] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2003] open  {vkBytesO} : ByteArray
[2004] open  {keyO} : CertiFri.P3.Wire.ZkKey
[2005] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2006] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2007] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2008] open  hsrcO : LO.base.source = prepO.environment.source
[2009] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2010] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2011] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2012] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2013] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2014] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2015] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some keyO
[2016] open  hTO : CertiFri.Exec.Stark.fixedTraceOkZk sysO TO = true
[2017] open  hRootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2018] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2019] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2020] open (local)  a : (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2021] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2022] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2023] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (CertiFri.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2024] open (local)  a : Class ((CertiFri.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2025] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2026] open  vkDigest : Address
[2027] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2028] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2029] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2030] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2031] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2032] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2033] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2034] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2035] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2036] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2037] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2038] open (local)  i : Fin 7
[2039] open (local)  i : Fin (7 + 1)
[2040] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2041] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2042] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2043] open (local)  hopOut : Fin (7 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2044] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2045] open (local)  a : Class (((Fin (7 + 1) → CertiFri.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2046] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2047] open  {Node} : Type
[2048] open  {NS} : ℕ
[2049] open  hS : setup.QueryBound NS
[2050] open  V : Ix.Cert.Aggr.Recursion.RomVerifier CertiFri.P3.ByteOracle.ByteAns Node
[2051] open  root : K × A → Node
[2052] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2053] open  hcol : Refine.Range.Collision xs
[2054] open (local)  a : e₁.fst = e₂.fst
[2055] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2056] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2057] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2058] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2059] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2060] open  hlen : cb.size < 2 ^ 35
[2061] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2062] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2063] open (local)  a : x = vkA
[2064] open (local)  a : x = cb
[2065] open  {leafOd} : StarkWire.Digest32Words
[2066] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2067] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2068] open  hfit : leafNode.2.2.size < 2 ^ 40
[2069] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2070] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2071] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2072] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2073] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2074] open (local)  a : (read m).isSome = true
[2075] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2076] open (local)  {d} : ℕ
[2077] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2078] open (local)  {od} : StarkWire.Digest32Words
[2079] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2080] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2081] open  {bytesV} : ByteArray
[2082] open  {equationsV} : Json
[2083] open  {rootsV} : List String
[2084] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2085] open  {limitsV} : Ix.Kernel.Admission.Limits
[2086] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2087] open  {frV} : IxCC.AiurBackend.Driver.Front
[2088] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2089] open  {envV?} : Option IxCC.Ixon.V3.Env
[2090] open  {rootIdxV} : ℕ
[2091] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2092] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2093] open  {fuelEraseV} : Bool
[2094] open  {fuelEraseMinV} : ℕ
[2095] open  {deadFieldEraseV} : Bool
[2096] open  {constFoldV} : Bool
[2097] open  {partialEvalTargetedV} : Bool
[2098] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2099] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true = Except.ok lV
[2100] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2101] open  {manifestRootV} : IxCC.Src.CId
[2102] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2103] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2104] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2105] open  {bindSlopeV} : ℕ
[2106] open  {bindSlackV} : ℕ
[2107] open  {maxDepthV} : ℕ
[2108] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2109] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2110] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2111] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2112] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2113] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2114] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2115] open  hsysA : kA.toPinnedSystem = some sysA
[2116] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2117] open  hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true
[2118] open  hTA : CertiFri.Exec.Stark.fixedTraceOk sysA TA = true
[2119] open  {BF} : CertiFri.Stark.BatchBounds
[2120] open  {BV} : CertiFri.Stark.BatchBounds
[2121] open  {BA} : CertiFri.Stark.BatchBounds
[2122] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2123] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2124] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2125] open  {BO} : CertiFri.Stark.BatchBounds
[2126] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2127] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2128] open  hplainCO : CertiFri.Stark.Admissible.constraintsPlainOk sysO = true
[2129] open  hTO : CertiFri.Exec.Stark.fixedTraceOk sysO TO = true
[2130] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2131] open (local)  s₀ : CertiFri.P3.Digest
[2132] open (local)  {fslots} : ℕ
[2133] open (local)  {slots} : ℕ
[2134] open (local)  {width} : ℕ
[2135] open (local)  _hfslots : 32 ≤ fslots
[2136] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2137] open (local)  _hwidth : 32 ≤ width
[2138] open (local)  {W_aux} : Type
[2139] open (local)  [inst] : Fintype W_aux
[2140] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2141] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2142] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2143] open (local)  _hψ0 : CertiFri.Qrom.IsUnitState ψ0
[2144] open (local)  {Q} : ℕ
[2145] open (local)  {NvF} : ℕ
[2146] open (local)  {NvV} : ℕ
[2147] open (local)  {NvA} : ℕ
[2148] open (local)  {NvO} : ℕ
[2149] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2150] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2151] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2152] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2153] open (local)  _hNvF : BF.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2154] open (local)  _hNvV : BV.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2155] open (local)  _hNvA : BA.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2156] open (local)  _hNvO : BO.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2157] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2158] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2159] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2160] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2161] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2162] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2163] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2164] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2165] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2166] open (local)  m : ℕ
[2167] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2168] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2169] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2170] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2171] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2172] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2173] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Stark.BatchBounds
[2174] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2175] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2176] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2177] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2178] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2179] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), CertiFri.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2180] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2181] open (local)  {advU} : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2182] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2183] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2184] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2185] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2186] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2187] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2188] open (local)  attemptV : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2189] open (local)  attemptO : CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2190] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2191] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2192] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2193] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2194] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2195] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2196] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2197] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2198] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2199] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2200] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2201] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2202] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2203] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2204] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2205] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2206] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2207] open (local)  _hQA : Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2208] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2209] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2210] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2211] open (local)  attemptBind : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2212] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2213] open (local)  attemptShard : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2214] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2215] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true = Except.ok lV
[2216] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2217] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2218] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2219] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2220] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2221] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2222] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2223] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2224] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2225] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2226] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2227] open  hTV : CertiFri.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2228] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2229] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2230] open (local)  _hAdvU : ∀ (d : CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU d k)
[2231] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2232] open (local)  _hQV : Q + (m + 1) * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2233] open (local)  attemptBind : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2234] open (local)  attemptShard : CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2235] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2236] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2237] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2238] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (k : ℕ), CertiFri.Qrom.IsUnitary (advU ds k)
[2239] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2240] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2241] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2242] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2243] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2244] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2245] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2246] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2247] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2248] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2249] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2250] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2251] open  {rA} : CertiFri.P3.Digest
[2252] open  hkey : kA.preprocessedCommit = some #[rA]
[2253] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (CertiFri.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb)))]
[2254] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2255] open (local)  a : x = CertiFri.P3.Wire.encodeKey kA
[2256] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2257] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2258] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2259] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2260] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2261] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2262] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2263] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2264] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2265] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2266] open (local)  a : ∀ (vk : ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv vk) WO
[2267] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2268] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2269] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2270] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2271] open  {pre} : CertiFri.Stark.HidingPreset
[2272] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2273] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2274] open  hwO : keyO.key.wireOk = true
[2275] open  hrwO : keyO.randomizerWidth < 65536
[2276] open  hmlO : keyO.minLogDegree < 65536
[2277] open  hrootO : keyO.key.preprocessedCommit = some #[CertiFri.P3.KeygenZk.fixedRootZk sysO TO]
[2278] open  hkcO : Pf.zkKeyChecksSingleImported pre (CertiFri.P3.Wire.encodeZkKey keyO) TO false true = true
[2279] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2280] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2281] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Single 2) (adv p) WO
[2282] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2283] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2284] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2285] open (local)  keyO : CertiFri.P3.Wire.Key
[2286] open (local)  sysO : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2287] open (local)  TO : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2288] open (local)  a : CertiFri.P3.Wire.decodeKey vkBytes = some keyO
[2289] open (local)  a : keyO.toSystem = some sysO
[2290] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2291] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2292] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2293] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2294] open  Vview : IxVM.Refinement.View
[2295] open  seeds : List Address
[2296] open  AxHolds : Address → Address → Prop
[2297] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2298] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2299] open  LiteralClassOf : Address → Address → Prop
[2300] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2301] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2302] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2303] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2304] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2305] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2306] open  shardCount : ℕ → ℕ
[2307] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2308] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2309] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2310] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2311] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some keyO
[2312] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2313] open  hTO : CertiFri.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2314] open  hRootO : keyO.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysO TO]
[2315] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2316] open  {rejectInactive} : Bool
[2317] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2318] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2319] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2320] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2321] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2322] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2323] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (CertiFri.P3.Wire.encodeKey kV) = Except.ok progA
[2324] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2325] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (CertiFri.P3.Wire.compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2326] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => CertiFri.Exec.Stark.SAttemptPrunedZk.preamble (CertiFri.P3.CompactZkTransfer.compactZkSingleOf (CertiFri.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2327] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2328] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2329] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2330] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2331] open (local)  i : Fin 0
[2332] open (local)  predKey : ByteArray
[2333] open (local)  hsz : predKey.size < 2 ^ 64
[2334] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2335] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2336] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2337] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2338] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2339] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2340] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2341] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2342] open (local)  cb : Fin (0 + 1) → ByteArray
[2343] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2344] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2345] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2346] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2347] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2348] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2349] open  {view} : IxVM.Refinement.View
[2350] open  {hashedBlobs} : List ByteArray
[2351] open  {refs} : List ByteArray
[2352] open  {b₀} : Address
[2353] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2354] open  {Dep} : Address → Address → Prop
[2355] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2356] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2357] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2358] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2359] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2360] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2361] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2362] open (local)  cb : Fin (7 + 1) → ByteArray
[2363] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2364] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2365] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2366] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2367] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2368] open  {m} : ℕ
[2369] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2370] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2371] open (local)  i : Fin m
[2372] open (local)  children : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2373] open (local)  calls : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns
[2374] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns CertiFri.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2375] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2376] open (local)  vkDig : Fin (m + 1) → ByteArray
[2377] open (local)  cb : Fin (m + 1) → ByteArray
[2378] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2379] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2380] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2381] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2382] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2383] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2384] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2385] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2386] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2387] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2388] open (local)  _hQA : (Q + NvA + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2389] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2390] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2391] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2392] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2393] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2394] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2395] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2396] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2397] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2398] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2399] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2400] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2401] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2402] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2403] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2404] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2405] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2406] open (local)  attemptO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2407] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2408] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2409] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysA TA + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2410] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2411] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2412] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2413] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2414] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2415] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2416] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2417] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ CertiFri.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2418] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2419] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2420] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2421] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2422] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2423] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2424] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2425] open (local)  _hQF : (Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2426] open (local)  _hQV : (Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2427] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2428] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2429] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2430] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2431] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2432] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2433] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2434] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2435] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2436] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2437] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2438] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2439] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2440] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2441] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2442] open (local)  {advU} : CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2443] open (local)  {ψ0} : CertiFri.Qrom.QState (CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2444] open (local)  {Nv} : ℕ
[2445] open (local)  _hQ : (Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2446] open (local)  _hNv : B.toBounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2447] open (local)  attempt : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2448] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2449] open  {B} : CertiFri.Stark.BatchBounds
[2450] open (local)  _hQ : Q + Nv + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2451] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2452] open (local)  attemptB : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2453] open (local)  attemptA : CertiFri.P3.Digest → CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2454] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2455] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2456] open (local)  [inst] : (H : CertiFri.Qrom.PinnedSpongeQuery sys B.toBounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := CertiFri.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2457] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2458] open  {q} : ℕ
[2459] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2460] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2461] open  {δ} : ℝ
[2462] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2463] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (CertiFri.Oracle.OracleComp.run H G.keygen) p
[2464] open  {q'} : ℕ
[2465] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2466] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2467] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2468] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2469] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2470] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2471] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2472] open  {budget} : ℕ
[2473] open  {κ} : ℝ
[2474] open  {ε} : ℝ
[2475] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2476] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2477] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2478] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2479] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2480] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2481] open  cost : c.total q ≤ n
[2482] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2483] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2484] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2485] open  loss : δ + ε ≤ κ
[2486] open  vk₀ : CertiFri.P3.Wire.Key
[2487] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2488] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2489] open (local)  q' : ℕ
[2490] open (local)  δ : ℝ
[2491] open (local)  a : δ < 1
[2492] open  m : ℕ
[2493] open  hm2 : 2 ≤ m
[2494] open  hdvd : m ∣ 2 ^ 32
[2495] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2496] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2497] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2498] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2499] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2500] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2501] open  queries : n ^ 2 ≤ 2 ^ 125
[2502] open  err : δ < 1 / 512
[2503] open (local)  q : ℕ
[2504] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2505] open  V : Type u_1
[2506] open  {keyL} : CertiFri.P3.Wire.Key
[2507] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2508] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2509] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2510] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2511] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2512] open  fixed : cL.sys.FixedOk
[2513] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk cL.sys = true
[2514] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2515] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2516] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2517] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2518] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2519] open  cap : n ≤ 2 ^ 64
[2520] open  costL : cL.total Q ≤ n
[2521] open  costO : cO.total Q ≤ n
[2522] open  d : Ix.Cert.IxVMBridge.Digest8
[2523] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2524] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2525] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2526] open  queries : n ^ 2 ≤ 2 ^ 127
[2527] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2528] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2529] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2530] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2531] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2532] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2533] open  cap : n ^ 2 ≤ 2 ^ 123
[2534] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2535] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2536] open  queries : n ≤ 2 ^ 61
[2537] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2538] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2539] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2540] open  fixed : c.sys.FixedOk
[2541] open  plain : CertiFri.Stark.Admissible.constraintsPlainOk c.sys = true
[2542] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2543] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2544] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2545] open  fit : c.Fits budget
[2546] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2547] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2548] open  cost : c.total budget ≤ n
[2549] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2550] open  err : κ < 1 / 512
[2551] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2552] open  cost : c.total Q ≤ n
[2553] open  {tot} : ℝ
[2554] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2555] open  hsys : key.toPinnedSystem = some c.sys
[2556] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2557] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2558] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2559] open  queries : n ≤ 2 ^ 60
[2560] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2561] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2562] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2563] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2564] open  PO : CertiFri.Stark.Profile
[2565] open  {kO} : CertiFri.P3.Wire.Key
[2566] open  {d₀O} : CertiFri.P3.Digest
[2567] open  hwO : kO.wireOk = true
[2568] open  hckO : kO.check = true
[2569] open  hksO : kO.toSystem = some sysO
[2570] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2571] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2572] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2573] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2574] open  hmO : outerProg.Matches prepO
[2575] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2576] open  hfindO : prepO.find? outerProg.entry = some selO
[2577] open  hresO : selO.resolved.name = outerProg.entry
[2578] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2579] open (local)  _hfslots : max 32 (CertiFri.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2580] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2581] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2582] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2583] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2584] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2585] open (local)  _hNvO : CertiFri.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2586] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2587] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2588] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2589] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2590] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2591] open  {kO} : CertiFri.P3.Wire.ZkKey
[2592] open  hwO : kO.key.wireOk = true
[2593] open  hrwO : kO.randomizerWidth < 65536
[2594] open  hmlO : kO.minLogDegree < 65536
[2595] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2596] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2597] open (local)  _hfslots : max 32 CertiFri.Stark.defaultTensorChallengeCap ≤ fslots
[2598] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2599] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2600] open (local)  _hQF : Q + NvF + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2601] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2602] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysF TF + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2603] open (local)  attemptF : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2604] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2605] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2606] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2607] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2608] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2609] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2610] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2611] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2612] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) (step : ℕ), CertiFri.Qrom.IsUnitary (advU ds step)
[2613] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2614] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2615] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2616] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2617] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2618] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2619] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2620] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2621] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2622] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2623] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2624] open (local)  {advU} : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2625] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2626] open (local)  _hQV : Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2627] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2628] open (local)  attemptV : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2629] open (local)  outputO : CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2630] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2631] open  {PO} : CertiFri.Stark.Profile
[2632] open  preO : CertiFri.Stark.Preset
[2633] open  hpreO : preO = CertiFri.Stark.Preset.balanced ∨ preO = CertiFri.Stark.Preset.fast ∨ preO = CertiFri.Stark.Preset.ultraZk
[2634] open  hdecO : CertiFri.P3.Wire.decodeKey vkBytesO = some kO
[2635] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2636] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2637] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2638] open (local)  _hAdvU : ∀ (ds : CertiFri.P3.Digest × CertiFri.P3.Digest) (j : ℕ), CertiFri.Qrom.IsUnitary (advU ds j)
[2639] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2640] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2641] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2642] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2643] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2644] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2645] open  preO : CertiFri.Stark.HidingPreset
[2646] open  hdecO : CertiFri.P3.Wire.decodeZkKey vkBytesO = some kO
[2647] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2648] open (local)  {advU} : CertiFri.P3.Digest × CertiFri.P3.Digest → ℕ → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux) → CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2649] open (local)  {ψ0} : CertiFri.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2650] open (local)  _hQV : (Q + NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2651] open (local)  _hQO : (Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2652] open (local)  attemptV : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2653] open (local)  outputO : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2654] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2655] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2656] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2657] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2658] open (local)  _hQV : Q + 2 * NvV + 2 * CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV + CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2659] open (local)  _hQO : Q + NvO + 2 * CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel sysO TO + CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2660] open (local)  attemptB : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2661] open (local)  attemptA : CertiFri.P3.Digest × CertiFri.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × CertiFri.Qrom.PinnedSpongeAns fslots slots width × W_aux → CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest
[2662] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → CertiFri.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ CertiFri.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2663] open  hTF : CertiFri.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2664] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2665] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2666] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2667] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2668] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2669] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2670] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (7 + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2671] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2672] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2673] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2674] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2675] open  {extNames} : Fin (m + 1) → String
[2676] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2677] open  {pres} : Fin (m + 1) → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2678] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2679] open  vkDig : Fin (m + 1) → ByteArray
[2680] open  cb : Fin (m + 1) → ByteArray
[2681] open  hvk0 : (vkDig 0).size = 32
[2682] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2683] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2684] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (CertiFri.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2685] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2686] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2687] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2688] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2689] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2690] open (local)  i : Fin (m + 1)
[2691] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (Address.blake3Pure (cb i)).hash
[2692] open (local)  a : cb = cb✝ i
[2693] open  {fuels} : Fin k → ℕ
[2694] open  {extNames} : Fin k → String
[2695] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2696] open  {pres} : Fin k → CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2697] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2698] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2699] open  vkDig : Fin k → ByteArray
[2700] open  cb : Fin k → ByteArray
[2701] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2702] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2703] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2704] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2705] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2706] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2707] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (Address.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, CertiFri.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = CertiFri.Stark.Preset.balanced ∨ pre = CertiFri.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ CertiFri.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ CertiFri.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ CertiFri.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (CertiFri.P3.Wire.encodeMessages #[]) pb = true
[2708] open (local)  i : Fin k
[2709] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2710] open (local)  i : Fin 3
[2711] open (local)  i : Fin (3 + 1)
[2712] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2713] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2714] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2715] open (local)  hopOut : Fin (3 + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2716] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2717] open (local)  a : Class (((Fin (3 + 1) → CertiFri.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2718] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (3 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2719] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2720] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2721] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2722] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2723] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2724] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2725] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2726] open (local)  adv : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2727] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2728] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2729] open (local)  hopOut : Fin (m + 1) → (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → ByteArray × ByteArray
[2730] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2731] open (local)  a : Class (((Fin (m + 1) → CertiFri.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2732] open (local)  a : ∀ (b : Bool) (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2733] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2734] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2735] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2736] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2737] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2738] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × ByteArray), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2739] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2740] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2741] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2742] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2743] open  {TF} : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks
[2744] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2745] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2746] open  {JointFails} : ByteArray → (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2747] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2748] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2749] open (local)  adv : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A
[2750] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2751] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2752] open (local)  a : ∀ (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2753] open (local)  rootI : (CertiFri.P3.Digest × CertiFri.P3.Digest) × ((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2754] open (local)  a : Class (((CertiFri.P3.Digest × (Fin (m + 1) → CertiFri.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2755] open (local)  a : ∀ (b : Bool) (p : ((CertiFri.P3.Digest × CertiFri.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2756] open (local)  pins : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2757] open (local)  vkDig : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2758] open (local)  cb : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Fin (m + 1) → ByteArray
[2759] open (local)  rootSpec : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2760] open  {InnerFails} : (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop
[2761] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2762] open (local)  a : ∀ (p : (CertiFri.P3.Digest × CertiFri.P3.Digest) × (Fin (m + 1) → ByteArray)), CertiFri.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2763] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2764] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2765] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2766] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2767] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2768] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2769] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2438
[2770] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[2771] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 47127817145548800
[2772] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2773] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2774] open (local)  a : rows.length ≤ 2 ^ 39
[2775] open  hsz : key.size < 2 ^ 64
[2776] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2777] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2778] open  key : ByteArray
[2779] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2780] open  hm : Refine.Outer.NarrowCW.Matches prep
[2781] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2782] open  hsrc : LO.base.source = prep.environment.source
[2783] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2784] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2785] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2786] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2787] open  {pre} : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2788] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2789] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2790] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2791] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2792] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2793] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2794] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2795] open (local)  i : Fin 8
[2796] open  {predKey} : ByteArray
[2797] open  hsz : predKey.size < 2 ^ 64
[2798] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2799] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2800] open  {T} : CertiFri.P3.FixedKeygen.FixedTrace CertiFri.P3.Goldilocks
[2801] open  hsrc : L.base.source = prep.environment.source
[2802] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2803] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2804] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2805] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2806] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2807] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2808] open  hname : R.name = sel.resolved.name
[2809] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2810] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2811] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2812] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2813] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2814] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2815] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2816] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2817] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2818] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2819] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2820] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2821] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2822] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2823] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2824] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2825] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2826] open  h64 : Refine.Lenient.SampleBound 64 calls
[2827] open  cb₀ : ByteArray
[2828] open  hcb₀ : cb₀.size < 2 ^ 35
[2829] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure cb₀) = b
[2830] open (local)  a : cb = cb₀
[2831] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2832] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2833] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2834] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2835] open  vkDig₀ : ByteArray
[2836] open  hvk32 : vkDig₀.size = 32
[2837] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8 (Address.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig
[2838] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
[2839] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2840] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2841] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2842] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2843] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2844] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2845] open  {x} : MultiStark.F
[2846] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2847] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2848] open (local)  a : ZMod.val x = 0
[2849] open  {ms} : StarkWire.BatchMessageList
[2850] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2851] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2852] open  {ws} : StarkWire.NatList
[2853] open  {wv} : Aiur.SourceValue MultiStark.F
[2854] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2855] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2856] open  weights : Refine.RepNatList h ws wv
[2857] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2858] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2859] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2860] open  {name} : String
[2861] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2862] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2863] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2864] open  hk : CertiFri.P3.Wire.decodeKey kb = some k
[2865] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2866] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2867] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2868] open  {kb'} : ByteArray
[2869] open  {cb'} : ByteArray
[2870] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2871] open  changed : CertiFri.P3.Wire.decodeClaims cb ≠ CertiFri.P3.Wire.decodeClaims cb'
[2872] open  {r0} : ℕ
[2873] open  {r1} : ℕ
[2874] open  {r2} : ℕ
[2875] open  {r3} : ℕ
[2876] open  {r4} : ℕ
[2877] open  {r5} : ℕ
[2878] open  {r6} : ℕ
[2879] open  {r7} : ℕ
[2880] open  {s0} : ℕ
[2881] open  {s1} : ℕ
[2882] open  {s2} : ℕ
[2883] open  {s3} : ℕ
[2884] open  {s4} : ℕ
[2885] open  {s5} : ℕ
[2886] open  {s6} : ℕ
[2887] open  {s7} : ℕ
[2888] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2889] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2890] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2891] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2892] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2893] open (local)  a : CertiFri.P3.Wire.PinnedBatch
[2894] open (local)  S : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest
[2895] open (local)  a : CertiFri.P3.Wire.decodeBatchPinned pb = some a
[2896] open (local)  a : k.toPinnedSystem = some S
[2897] open  {dV} : StarkWire.Digest32Words
[2898] open  {dA} : StarkWire.Digest32Words
[2899] open  {len} : ℕ
[2900] open  {rowsK} : ℕ
[2901] open  {rowsP} : ℕ
[2902] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2903] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2904] open  hkb : kb.size ≤ 8 * rowsK + 7
[2905] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2906] open  hpb : pb.size ≤ 8 * rowsP + 7
[2907] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2908] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2909] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2910] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2911] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
