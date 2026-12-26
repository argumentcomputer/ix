# Claim binder inventory

509 theorems, 44783 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 1–50, 47–48, 51–52, 50, 47–48, 53
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 1–27, 54, 30–50, 47–48, 51–52, 50, 47–48, 53
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 1–6, 8–14, 16–27, 54–55, 31–36, 56, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 3–6, 8–12, 19–24, 57, 25–29, 55, 31, 58, 33–36, 59, 38–43, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 60–72
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 60–64, 73–79
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 80–82, 60–61, 83–91
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 60–61, 92, 63, 93–94, 74–75, 95–96, 71–72
* `Ix.Cert.Aggr.aggregated_root_sound` — 97–131, 60–61, 132–137
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 138–142, 25, 143–163
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 138–142, 25, 164, 143–145, 165–167, 148–150, 153–162, 168
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 169–176, 173–174, 177–180, 177, 181
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 182–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 182–186, 203–204, 189–194, 47, 205–206, 197, 26, 198, 38, 192, 40, 200, 202
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 182–185, 207–209, 203, 210–214, 189–194, 47, 205–206, 197, 26, 198, 38, 192, 40, 200, 202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 215–218, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 215, 219, 217–218, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 215, 220, 217–218, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 215, 221, 217, 222, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 215, 223–231, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 217, 232, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 215, 233–234, 225–231, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 217, 235, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 215, 236, 217, 222, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 197, 26, 198, 38, 192, 40, 199–202
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 237, 208–209, 165, 238–241, 148, 242–244, 25, 245, 26–28, 246, 38, 192, 40, 199–200, 247–248
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 182, 249–252, 169, 237, 208–209, 253–258, 38, 192, 40, 199–202
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 182, 169, 184–186, 237, 208–209, 259–261, 254–255, 262, 38, 192, 40, 199–202
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 263–287, 281–282, 288–291, 278–279, 292–294
* `Ix.Cert.Security.guardedArity_soundness_133` — 295–296, 208–209, 297–302, 148, 25, 38, 192, 40, 200, 248
* `Ix.Cert.Security.guardedField_soundness_133` — 295–296, 208–209, 297–301, 148, 25, 38, 192, 40, 200, 248
* `Ix.Cert.Security.guardedMemo_soundness_133` — 295–296, 208–209, 1–2, 12, 303–306, 297–301, 148, 25, 38, 192, 40, 200, 248
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 295–296, 208–209, 297–302, 148, 25, 38, 192, 40, 200, 248
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 295–296, 208–209, 297–302, 148, 25, 38, 192, 40, 200, 248
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 138–142, 25, 164, 143, 165–166, 149–150, 153, 307–309, 157–159, 310–313
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 138–142, 25, 143–162, 314
* `Ix.HostAdmission.Checked.no_empty_type` — 315–322, 290–291, 323–325
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 315–320
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 326, 316, 327–329, 319, 330–334, 321, 335, 290–291, 323, 336, 325
* `Ix.Kernel.model_exists` — 337–338, 316, 339–342
* `Ix.Kernel.model_exists_cfg` — 337–338, 316, 339–340, 343, 341, 344
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 345–363, 319, 364–375
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 376, 362, 377–380, 319, 381–385, 355, 386–447, 446, 448, 446, 449, 446, 450–452, 446, 453, 451–452, 454–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 473–474, 476, 478–483
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 376, 362, 377–380, 319, 381–385, 355, 386–390, 484–485, 393–415, 486, 417–447, 446, 448, 446, 449, 446, 450–452, 446, 453, 451–452, 454–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 473–474, 476, 478–483
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 362, 487–502, 355–356, 503, 414, 504, 103, 505–508, 98–100, 104, 509–530, 385, 531–537, 420–429, 118, 538–551, 109, 552–568, 13, 569–584, 434–445, 585–590, 446–447, 446, 448, 446, 449, 446, 450–452, 446, 453, 451–452, 454–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 473–474, 476, 478–483
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 338, 316, 591, 94, 592–602
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 603–607, 502, 608–610, 356, 611–648
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 390, 649, 12, 620–622, 650–653, 630–632, 654–655, 522, 656–662, 660, 663–668, 662, 669–676
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 603–605, 607, 502, 608–610, 356, 611–622, 677, 624–632, 678–679, 635, 680–683, 640–644, 684–686
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 390, 687–699, 697–698, 700–701, 688–699, 697–698, 700–701
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 390, 649, 12, 620–622, 650–651, 687, 653, 630–632, 654–655, 522, 656–659, 678, 702, 635, 703–704, 682–683, 640, 705–711
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 603–605, 607, 502, 608, 712, 348, 517, 361, 620–621, 713–724
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 390, 725, 688–699, 697–698, 700–701, 688–699, 697–698, 700–701
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 726–732, 319, 733–743, 740, 744–747, 285–286, 736–741, 748–754, 285–286, 755, 290–291
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 756, 12, 757, 567–568, 758–759, 103, 760–762, 237, 208, 763, 169, 764–769, 166, 254, 165, 238–239, 770–775, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 13, 756, 12, 757, 567–568, 758–759, 103, 760–762, 237, 208, 763, 169, 764–769, 166, 254, 165, 238–239, 770–773, 780–781, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 362, 782–828, 11, 829–850, 25, 38, 851, 40, 199, 852–857
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 362, 858–859, 782–811, 860–861, 814–828, 11, 829–845, 862–863, 848–850, 25, 38, 851, 40, 199, 852–857
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–777
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 652, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–777
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–777
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 652, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–777
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–777
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 652, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–777
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 652, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 652, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 652, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 338, 316, 13, 886, 756, 12, 887–888, 567–568, 758–759, 761, 869, 103, 889, 762, 237, 208, 763, 169, 764–766, 890, 873, 166, 254, 165, 238–239, 770, 874–876, 891–892, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885
* `IxVM.Refinement.Endpoint.circuitComposed` — 103, 893–895, 100, 896–897, 104, 898–915, 135, 916, 137
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 103, 893–895, 100, 896–897, 104, 898–915, 135, 916, 137
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 103, 893–895, 100, 896–897, 104, 898–915, 135, 916, 137
* `Refine.Aggr.ChildObserved.single` — 917–919, 649, 920–927, 926, 928–932, 929–934, 931, 935, 931, 935–937, 926, 938–940, 926, 941–943, 931, 944–948, 929, 949, 931–932, 950–955, 939, 956, 950, 957, 939, 958–960, 954, 961, 939, 956, 959, 962, 954, 961, 939, 956, 959, 963, 954, 961, 939, 956, 959, 964, 954, 961, 939, 956
* `Refine.Aggr.FixedActive.result` — 965–972, 919, 973–977
* `Refine.Aggr.FixedAllowed.entry_blob` — 978–993, 919, 994–1018
* `Refine.Aggr.FixedBatch.body` — 965, 1019–1021, 919, 1022, 974, 1023–1031, 1030, 1032, 1030, 1033, 1030, 1034, 1030, 1035, 1030, 1036, 1030, 1037, 1030, 1038
* `Refine.Aggr.FixedBatch.calculations` — 965, 917, 1019, 919, 973–974, 1039–1040
* `Refine.Aggr.FixedBatch.canonical` — 917, 1041, 1019, 1042–1045
* `Refine.Aggr.FixedBatch.canonical_size` — 1046, 1019, 1047
* `Refine.Aggr.FixedBatch.entry` — 965, 1048, 918, 1041, 919, 1022, 974, 1023–1024, 1049, 924–927, 926, 928–932, 929–934, 931, 935, 931, 935–937, 926, 938–940, 926, 941–943, 931, 944–948, 929, 949, 931–932, 950–955, 939, 956, 950, 957, 939, 958–960, 954, 961, 939, 956, 959, 962, 954, 961, 939, 956, 959, 963, 954, 961, 939, 956, 959, 964, 954, 961, 939, 956, 1050–1052, 1030, 1053–1055, 1030, 1056
* `Refine.Aggr.FixedBatch.extract` — 965, 917, 1057, 12, 1058, 1048, 1059, 979, 1060–1061, 919, 1022, 974, 1062–1066, 1030–1031, 1030, 1032, 1030, 1033, 1030, 1034, 1030, 1035, 1030, 1036, 1030, 1037, 1030, 1038, 1030, 1053, 1050–1052, 1067–1069, 1030, 1056, 1070–1074
* `Refine.Aggr.FixedBatch.pinned` — 917, 1041, 1019, 966, 1042–1045, 1075–1078
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 917, 966, 1079
* `Refine.Aggr.FixedBinding.bridge` — 965, 1048, 1059, 978–979, 1060, 918–919, 973–974, 1080–1084, 1066, 1030, 1085
* `Refine.Aggr.FixedBinding.catalog` — 965, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1083, 1087, 1066, 1030, 1088, 1030, 1089
* `Refine.Aggr.FixedBinding.cross` — 965, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1083, 1090, 1066, 1030, 1088, 1030, 1089
* `Refine.Aggr.FixedBinding.discharge` — 965, 1091, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1083, 1092, 1066, 1030, 1088, 1030, 1089
* `Refine.Aggr.FixedBinding.dynamic` — 965, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1083, 1093, 1066, 1030, 1094, 1030, 1085, 1030, 1085
* `Refine.Aggr.FixedBinding.eval` — 965, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1083, 1095, 1066, 1030, 1088, 1030, 1089
* `Refine.Aggr.FixedBudget.extract` — 965, 917, 966, 1057, 12, 1058, 1048, 1059, 979, 1060–1061, 919, 1022, 974, 1096–1097, 1075, 1077, 1063–1066, 1030–1031, 1030, 1032, 1030, 1033, 1030, 1034, 1030, 1035, 1030, 1036, 1030, 1037, 1030, 1038, 1030, 1053, 1050–1052, 1098, 1074
* `Refine.Aggr.FixedBudget.result` — 965, 917, 966, 1019, 919, 973, 1099, 974, 1100–1101, 1097, 1075, 1102, 1027, 1103–1105
* `Refine.Aggr.FixedChallenge.transcript` — 917, 1041, 966, 1019, 965, 1106, 1097, 1075, 1043, 1107, 1044, 1103, 1108–1111, 919, 973, 1099, 1112–1120, 1104, 1121–1123
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 5–6, 10–11, 8–9, 1124–1129, 3, 1130–1133, 19, 1134–1140
* `Refine.Aggr.FixedChildBridge.of_leaf` — 917, 1141–1143, 5–6, 1144, 818, 1145–1149, 1074, 1150
* `Refine.Aggr.FixedChildBridge.of_recursive` — 917, 3, 1141–1143, 5–6, 1151–1152, 1145, 19, 1153–1161
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 5–6, 10–11, 8–9, 1124–1129, 1152, 3, 1142–1143, 1132–1133, 1162–1165
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 295, 1041, 1046, 1166–1169
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 295, 1041, 1046, 1166–1168, 1170
* `Refine.Aggr.FixedClaims.leaf` — 919, 1171–1172, 1022, 974, 1173, 918, 1174, 965, 12, 1041, 1061, 1175–1180, 1064, 1181–1189
* `Refine.Aggr.FixedClaims.recursive` — 919, 1171–1172, 1022, 974, 1173, 918, 1174, 965, 1141–1142, 1048, 1059, 1190, 1058, 1191–1192, 1061, 1193–1194, 1175–1176, 1195–1198, 1177–1178, 1199–1200, 1179, 1024, 1180, 1201–1206, 1186, 1207–1214, 1073, 1215–1216
* `Refine.Aggr.FixedComp.result` — 965, 1217–1218, 919, 1022, 974, 1219–1240, 918, 1241–1244
* `Refine.Aggr.FixedDispatch.leaf` — 965, 1048, 1058, 919, 1022, 974, 12, 1059, 979, 1060–1061, 1245–1246, 1180, 1064–1065, 1247, 1030, 1248, 1050–1052, 1030, 1056
* `Refine.Aggr.FixedDispatch.recursive` — 965, 1141–1142, 1048, 1059, 1058, 1061, 919, 1022, 974, 1245, 1024, 1180, 1201–1203, 1249–1251, 1073, 1215–1216
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252, 1143, 974, 1253–1254, 1030, 1094, 1030, 1085
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 965, 917, 3, 1141–1143, 974, 5–6, 1151, 1144, 1152, 818, 1145, 19, 1146, 1153, 1147, 1154–1155, 1148, 1156–1157, 1255–1256, 1159, 1074, 1150, 1160–1161
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 965, 1143, 974, 1257–1259, 1030, 1094, 1030, 1085, 1260–1261
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1262–1264
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252, 1143, 1265, 1253, 1266–1268
* `Refine.Aggr.FixedEntry.result` — 965, 1060, 1086, 918–919, 973–974, 1269–1270, 1030, 1085
* `Refine.Aggr.FixedEval.result` — 965, 1271–1272, 1224, 1273–1277, 918–919, 1022, 974, 1278–1281
* `Refine.Aggr.FixedExecution.calls` — 965, 917, 1041, 966, 1019, 974, 1282, 1097, 1075, 1283, 1103, 1066, 1284–1285
* `Refine.Aggr.FixedExecution.extract` — 965, 917, 966, 1057, 12, 1058, 1048, 1059, 979, 1060–1061, 919, 1022, 974, 1282, 1097, 1075, 1077, 1063–1066, 1030–1031, 1030, 1032, 1030, 1033, 1030, 1034, 1030, 1035, 1030, 1036, 1030, 1037, 1030, 1038, 1030, 1053, 1050–1052, 1286–1287, 1074
* `Refine.Aggr.FixedFingerprint.result` — 965, 1272, 1224, 1273, 1288, 1271, 649, 1289–1293, 918–919, 973–974, 1294–1297, 1280, 1298–1301
* `Refine.Aggr.FixedInputs.pull` — 965–966, 1271, 1302, 919, 973, 1061, 974, 1303–1307
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 965, 919, 1022, 1118, 1174, 918, 1308–1312
* `Refine.Aggr.FixedLimbs.result` — 965, 1313, 919, 973, 1061, 974, 1314–1315
* `Refine.Aggr.FixedLoader.load_sys_one` — 1048, 1059, 918–919, 1022, 974, 1316–1318, 1247
* `Refine.Aggr.FixedLogup.result` — 965, 1271, 1288, 649, 1319–1320, 1272, 1224, 1229, 1321–1322, 1290, 919, 1231–1240, 1323, 1275, 1324, 1241, 1325–1339, 918, 1022, 974, 1340–1347
* `Refine.Aggr.FixedLookup.lookup` — 965–966, 1271, 1302, 919, 973, 1061, 974, 1348, 1305–1306, 1349
* `Refine.Aggr.FixedMaps.circuit` — 965, 919, 973, 1061, 974, 1302, 966, 1350–1352
* `Refine.Aggr.FixedMeta.read` — 965–967, 1302, 1219, 919, 973–974, 1061, 1353–1365, 1352, 1366–1376
* `Refine.Aggr.FixedNode.circuit` — 965–967, 1302, 1219, 919, 973, 1061, 974, 1377, 1365, 1352
* `Refine.Aggr.FixedNode.reads` — 965–966, 1271–1272, 1378–1379, 1302, 919, 973, 1061, 974, 1380–1381
* `Refine.Aggr.FixedOodLoop.result` — 965–966, 1382–1394, 1227, 1225–1226, 1229, 1395–1396, 1233, 1239, 1397–1406, 918–919, 1022, 1118, 1407–1423
* `Refine.Aggr.FixedPair.pair` — 965, 1424–1425, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1426–1427, 1066, 1030, 1088, 1030, 1089
* `Refine.Aggr.FixedPair.structural` — 965, 1424–1425, 1048, 1059, 978–979, 1060, 1086, 918–919, 973–974, 1426, 1428, 1066, 1030, 1088, 1030, 1089
* `Refine.Aggr.FixedPair.wrap` — 965, 1091, 1048, 1059, 978–979, 1060, 918–919, 973–974, 1429, 1426, 1430, 1030, 1085, 1261, 1431–1433
* `Refine.Aggr.FixedParent.child` — 965, 917, 966, 1141–1142, 1048, 1059, 1058, 1061, 919, 973–974, 1434, 1097, 1075, 1077, 1435, 1201, 1436–1440, 1066, 1284
* `Refine.Aggr.FixedParent.covered_miss_le` — 80, 1441, 158, 1442
* `Refine.Aggr.FixedParent.extract` — 965, 917, 966, 1142–1143, 919, 973–974, 918, 1443, 1434, 1097, 1075, 1077, 1438, 1444–1445, 1066, 1284, 1030, 1085, 1446–1449
* `Refine.Aggr.FixedParent.of_replay` — 965, 917, 966, 1142–1143, 919, 973, 918, 974, 1450–1451, 1030, 1085, 1446–1449
* `Refine.Aggr.FixedPinLoop.result` — 965, 967–968, 1452–1453, 1099, 1454, 918–919, 973–974, 1455–1460
* `Refine.Aggr.FixedPinRows.result` — 965–968, 1461, 969, 1462, 970, 1113, 919, 973–974, 1463–1466
* `Refine.Aggr.FixedPolicy.extract` — 965, 917, 966, 1057, 12, 1058, 1048, 1059, 979, 1060–1061, 919, 1022, 974, 1467, 1097, 1075, 1077, 1063–1066, 1030–1031, 1030, 1032, 1030, 1033, 1030, 1034, 1030, 1035, 1030, 1036, 1030, 1037, 1030, 1038, 1030, 1053, 1050–1052, 1068, 1468, 1074
* `Refine.Aggr.FixedPolicy.tableFacts` — 965–966, 974, 1019, 919, 973, 917, 1469, 1024, 1042, 1075, 1470, 1039
* `Refine.Aggr.FixedPolicy.widths` — 965–966, 974, 1019, 919, 973, 1471, 1027, 1039, 1472
* `Refine.Aggr.FixedPrep.merkle` — 965, 919, 973, 1174, 974, 1473–1475
* `Refine.Aggr.FixedPrep.result` — 965, 919, 973, 1174, 974, 1473–1475
* `Refine.Aggr.FixedRangeEntry.child` — 965, 1141–1142, 919, 973, 918, 974, 1048, 1059, 1058, 1476, 1201–1203, 1477, 1250–1251, 1030, 1085, 1073, 1215–1216
* `Refine.Aggr.FixedRangeEntry.join` — 965, 1141–1142, 919, 973, 918, 1086, 974, 1048, 1059, 1476, 1201–1203, 1478, 1250–1251, 1030, 1479, 1030, 1480, 1030, 1085, 1073, 1215–1216, 1030, 1085, 1073, 1215–1216, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085
* `Refine.Aggr.FixedRangeEntry.leaf` — 965, 919, 973, 918, 1086, 974, 1481, 1309, 1048, 1059, 1476, 1482–1484, 1250, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085
* `Refine.Aggr.FixedRangeEntry.output` — 965, 919, 973, 918, 1086, 974, 1476, 1485, 1066
* `Refine.Aggr.FixedRangeEntry.root` — 965, 1141–1142, 919, 973, 918, 1086, 974, 1309, 1048, 1059, 1476, 1482, 1435, 1201–1203, 1486, 1250–1251, 1030, 1479, 1030, 1085, 1073, 1215–1216, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085, 1030, 1085
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 80, 1441, 158, 1442
* `Refine.Aggr.FixedRangeExecution.extract` — 965, 917, 966, 1142–1143, 919, 973, 918, 974, 1487, 1450, 1284, 1030, 1085, 1446–1449
* `Refine.Aggr.FixedRangeExecution.of_replay` — 965, 917, 966, 1142–1143, 919, 973, 918, 974, 1487, 1450–1451, 1030, 1085, 1446–1449
* `Refine.Aggr.FixedRangeLeaf.verify` — 965, 917, 966, 974, 973, 1488–1490, 1176, 1491, 1099, 1112, 1454, 1114–1117, 1492–1493, 1097, 1075, 1494–1501, 1066, 1284, 1502–1504, 1030, 1085, 1030, 1085
* `Refine.Aggr.FixedRangeTree.join` — 917, 966, 1141–1143, 1505–1508, 1506–1516
* `Refine.Aggr.FixedRangeTree.leaf` — 917, 966, 1141–1143, 1517
* `Refine.Aggr.FixedRangeTree.reconstruct` — 917, 966, 1141–1142, 1488, 1518–1527, 1502–1503
* `Refine.Aggr.FixedRangeTree.result` — 917, 966, 1141–1143, 1097, 1075, 1043, 1077, 1528, 1506–1508, 1529–1532, 1159, 1074
* `Refine.Aggr.FixedRecursive.extract_lenient` — 965, 1048, 1059, 1190, 1058, 918, 1316, 919, 1193, 1022, 1197–1198, 1533, 1024, 1317, 1204, 1534, 1212–1213, 1535–1536, 924–927, 926, 928–932, 929–934, 931, 935, 931, 935–937, 926, 938–940, 926, 941–943, 931, 944–948, 929, 949, 931–932, 950–955, 939, 956, 950, 957, 939, 958–960, 954, 961, 939, 956, 959, 962, 954, 961, 939, 956, 959, 963, 954, 961, 939, 956, 959, 964, 954, 961, 939, 956
* `Refine.Aggr.FixedRecursive.extract_pinned` — 965, 1048, 1059, 1190, 1058, 918, 1316, 919, 1193, 1022, 1197–1198, 1533, 1024, 1317, 1204, 1534, 1212–1214, 1535–1536, 1216, 1073, 1215
* `Refine.Aggr.FixedRecursive.result` — 965, 1048, 1059, 1190, 1058, 918–919, 1193, 1022, 1197–1198, 1533, 1141–1142, 1024, 1201, 1204, 1534, 1212–1214, 1535–1539, 1073, 1215–1216
* `Refine.Aggr.FixedRomPull.result` — 965–966, 1271, 1302, 919, 973, 1061, 974, 1540–1545
* `Refine.Aggr.FixedRoots.facts` — 965–966, 1302, 967, 1219–1220, 1546, 1365, 1547
* `Refine.Aggr.FixedRoots.result` — 965, 1271, 1288, 649, 1272, 1548, 1224, 1273, 1330, 1229, 1397, 1405, 918–919, 973–974, 1549–1550, 1324, 1551–1554, 1280, 1555
* `Refine.Aggr.FixedSamples.bound` — 974, 1556–1559, 918–919, 1022, 1560–1563
* `Refine.Aggr.FixedSamples.covered_failure_le` — 80, 1441, 158, 1442
* `Refine.Aggr.FixedSamples.failure` — 974, 1564, 1052, 1565–1566, 1052, 1567
* `Refine.Aggr.FixedSamples.twoRejected` — 1132, 974, 1568, 1564
* `Refine.Aggr.FixedShard.result` — 649, 965–966, 1382, 1569–1572, 1225–1226, 1573, 1462, 1099, 1574–1578, 1113, 918–919, 1022, 974, 1579–1599
* `Refine.Aggr.FixedShardLoop.shards` — 965, 917, 1041, 1019, 974, 1600, 1283, 1285, 919, 973, 1099, 1454, 1113, 1117, 1114–1116, 1601, 1061, 1118, 1602–1611
* `Refine.Aggr.FixedSplit.result` — 965–967, 1612, 1386, 968, 1462, 919, 973, 971–972, 1454, 1577, 1112, 974, 1613–1619
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 965, 917, 3, 966, 1152, 818, 1252, 1620
* `Refine.Aggr.FixedTraversal.extract_range` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252–1253, 1621–1623, 1143, 1624–1626, 1159, 1627–1632
* `Refine.Aggr.FixedTraversal.extract_tree` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252–1253, 1621–1623, 1143, 1633, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1641–1643
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1644
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 965, 917, 966, 1152, 1645–1649
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1641, 1650–1653, 1030, 1085, 1654, 1502–1503, 1506–1508, 1506–1508, 1655–1660
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252–1253, 1621–1622, 1143, 1661–1662, 1625–1626, 1159, 1074, 1663, 1629–1632
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1641, 1650–1652, 1664–1666, 1030, 1085, 1654
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 917, 5–6, 818, 1143, 1133, 1138
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252–1253, 1621–1623, 1488, 1667–1668
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1641, 1650, 1669–1670
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1641, 1650, 1671
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 3, 5–6, 1152, 1142–1143, 1133, 1672
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 3, 5–6, 1152, 818, 1673, 1142–1143, 1133, 1674
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 965, 917, 3, 966, 1152, 1252, 1621–1623, 1143, 1641, 1650, 1675
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 965, 917, 3, 966, 5–6, 1151, 1144, 1152, 818, 1252–1253, 1621–1622, 1676–1678, 1159
* `Refine.Aggr.FixedVerifiedNode.extract` — 1679, 917, 966, 12, 5–6, 10–11, 8–9, 1124–1129, 1132, 3, 1623, 1680–1683, 1487, 1434, 1097, 1075, 1077, 1684–1685, 586, 1686, 588–590, 1687–1689, 137, 1690–1691, 1030, 1085, 1446–1449
* `Refine.Aggr.FixedVerifier.acceptance` — 965, 917, 1041, 966, 1019, 974, 919, 973, 1282, 1097, 1075, 1077, 1283, 1103, 1066, 1039, 1692, 1284–1285, 1074
* `Refine.Aggr.FixedVerifier.extract` — 965, 917, 966, 1057, 12, 1058, 1048, 1059, 979, 1060–1061, 919, 1022, 974, 1434, 1097, 1075, 1077, 1063–1066, 1030–1031, 1030, 1032, 1030, 1033, 1030, 1034, 1030, 1035, 1030, 1036, 1030, 1037, 1030, 1038, 1030, 1053, 1050–1052, 1286, 1074
* `Refine.Aggr.FixedVerifier.gates` — 965, 917, 966, 1057, 12, 1058, 1048, 1059, 979, 1060–1061, 919, 1022, 974, 1434, 1097, 1075, 1077, 1063–1066, 1251, 1693, 209, 1694–1696, 1074, 1697
* `Refine.Aggr.FixedVerifier.ood` — 965–966, 1382, 1698, 1386–1394, 1227, 1225–1226, 1229, 1395–1396, 1233, 1239, 1397–1406, 918–919, 1022, 1118, 1407–1423
* `Refine.Aggr.FixedVerifier.output` — 917, 1041, 1019, 12, 1533, 1061, 1283, 1699–1702
* `Refine.Aggr.FixedVerifier.shards` — 965, 917, 1041, 966, 1019, 974, 919, 973, 1703–1704, 1097, 1075, 1283, 1103, 1066, 1284, 1039, 1705, 1569, 1302, 1571, 1462, 1099, 1454, 1575, 1578, 1576–1577, 1113, 918–919, 973, 1118, 1706, 1602, 1707–1717, 1465, 1718
* `Refine.Aggr.FixedWeights.weights` — 965–966, 974, 919, 1022, 1061, 1719–1723
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1731–1732, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1731–1732, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1731–1732, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 376, 338, 316, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1733–1734, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1731–1732, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885, 856–857
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1731–1732, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885, 856–857
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1731–1732, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885, 856–857
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 376, 338, 316, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 238–239, 770–773, 1733–1734, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885, 856–857
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 376, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 824, 1736–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 5–6, 1152, 818, 1623, 1142, 1755, 1622, 1–2, 1145, 1756–1764
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 5–6, 1152, 818, 1623, 1765, 1622, 1–2, 1766–1768, 1759–1764
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 5–6, 1152, 818, 1769, 1623, 1765, 1622, 1–2, 1770–1771, 1768, 1772
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 5–6, 1152, 818, 1623, 1132, 1622, 1773–1779, 1145, 1780, 1756, 1781–1785, 1782–1784, 1786, 1760–1764, 1760–1764, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834–1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834–1846, 33–36, 1847, 1854, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 376, 362, 60–61, 1855, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834–1838, 1841, 1856, 1842–1845, 1159, 1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1841, 1856, 1842–1845, 1159, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 376, 362, 60–61, 1855, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834–1838, 1841, 1856, 1842–1845, 1159, 1846, 33–36, 1847, 1854, 38–50, 47–49, 1849, 1841, 1856, 1842–1845, 1159, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 376, 362, 60–61, 1857, 63, 1858, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25, 1835–1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 376, 362, 1859–1865, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25, 1835–1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 376, 362, 1859–1865, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1835–1846, 33–36, 1847, 1854, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 376, 362, 1859–1865, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25, 1835–1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 376, 338, 316, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834–1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787, 1866, 456, 463–466, 290–291, 468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290–291, 468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290–291, 468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 376, 338, 316, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834–1846, 33–36, 1847, 1854, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787, 1866, 456, 463–466, 290–291, 468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290–291, 468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290–291, 468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834–1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834–1846, 33–36, 1847, 1854, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25, 1846, 33–36, 1847–1848, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 376, 362, 60–61, 1857, 63, 1858, 7, 3, 5, 8, 10, 19–21, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834, 30–36, 1867, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1857, 26–29, 26–28, 1834, 30–36, 1873, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 376, 362, 82, 60–61, 1874, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834, 30–36, 1873, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 82, 60–61, 26–29, 26–28, 1834, 30–36, 1873, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 376, 362, 60–61, 1875, 63, 1876, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834, 30–36, 1873, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1875, 26–29, 26–28, 1834, 30–36, 1873, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 376, 362, 1859–1865, 7, 3, 5, 8, 10, 19–21, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834, 30–36, 1867, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 1859–1865, 26–29, 26–28, 1834, 30–36, 1873, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 376, 362, 60–61, 1857, 63, 1858, 3, 5, 8, 10, 19–21, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834, 55, 31–36, 1877, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1857, 26–29, 26–28, 1834, 55, 31–36, 1878, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 376, 362, 82, 60–61, 1874, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834, 55, 31–36, 1878, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 82, 60–61, 26–29, 26–28, 1834, 55, 31–36, 1878, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 376, 362, 60–61, 1875, 63, 1876, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834, 55, 31–36, 1878, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1875, 26–29, 26–28, 1834, 55, 31–36, 1878, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 376, 362, 1859–1865, 3, 5, 8, 10, 19–21, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834, 55, 31–36, 1877, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 1859–1865, 26–29, 26–28, 1834, 55, 31–36, 1878, 38–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1623, 1879, 1142, 1166, 1880–1886
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 12, 1623, 1887
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 12, 1623, 5–6, 10–11, 8–9, 1124–1129, 1132, 3, 1680–1682, 1888
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 12, 1623, 1–2, 1142–1143, 1889–1894
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 12, 1623, 5–6, 10–11, 8–9, 1124–1129, 1132, 3, 1–2, 1680–1682, 1895–1897, 1888, 1898–1900, 1894
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 12, 5–6, 10–11, 8–9, 1124–1127, 3, 1–2, 1901–1902, 1680–1682, 1895–1897, 1903–1904, 1904–1906, 1898–1900, 1894, 1907–1908, 46, 1909–1910, 1760–1764
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1142–1143, 1889
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 5–6, 1152, 818, 1142–1143, 1–2, 1911, 1132, 1912, 1622, 1913–1916, 1760–1764
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 5, 1152, 1–2, 362, 13, 1917–1918, 823, 826, 869, 824, 1919–1920, 818, 4, 6, 11, 1822–1825, 1921, 1870, 24, 22, 1829, 1871–1872, 487, 1922–1932, 158, 1933–1938, 47–49, 1849, 47–48, 51–52
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 1–2, 12, 1623, 1142–1143, 1889
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 1–2, 12, 1623, 1939, 5–6, 1940–1946, 1132, 1947–1951
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 1–2, 12, 1623, 1939, 5–6, 1940, 1947–1948
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 376, 362, 60–61, 1875, 63, 1876, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 25, 30–36, 1968, 38, 1969, 40, 1970–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 376, 362, 82, 60–61, 1874, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 25, 55, 31–36, 1981, 38, 1969, 40, 1970–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1875, 63, 1876, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 25, 30–36, 1968, 38, 1969, 40, 1970, 1972–1973, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 376, 362, 82, 60–61, 1874, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 25, 55, 31–36, 1981, 38, 1969, 40, 1970, 1972–1973, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1875, 63, 1876, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 25, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–36, 1968, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 376, 362, 82, 60–61, 1874, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 25, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–36, 1981, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 376, 362, 2005, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 25, 2006–2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 30–36, 1968, 38, 1969, 40, 1970, 1972–1973, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 376, 362, 2005, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 25, 2006–2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 55, 31–36, 1981, 38, 1969, 40, 1970, 1972–1973, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 376, 362, 2005, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 2015–2016, 2006–2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2017–2018, 30–36, 1968, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 376, 362, 2005, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2015–2016, 2006–2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2011, 586, 2012, 588–590, 2013–2014, 2017–2018, 55, 31–36, 1981, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 487, 1931, 2026, 1923, 2027–2029, 1932, 158, 1933, 2030
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 80, 1441, 158, 1442
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 80, 1441, 158, 1442
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 80, 1441, 158, 1442
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1132, 1519, 2031–2033
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 965, 917, 3, 966, 5–6, 11, 1151, 1144, 1152, 818, 1252, 362, 1253, 13, 1917–1918, 823, 826, 869, 824, 1919–1920, 1822–1825, 1921, 1870, 24, 1829, 1871, 2034, 1621–1623, 1143, 1633, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035–2036, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 965, 917, 3, 966, 5–6, 11, 1151, 1144, 1152, 818, 1252, 362, 1253, 13, 1917–1918, 823, 826, 869, 824, 1919–1920, 1822–1825, 1921, 1870, 24, 1829, 1871, 2034, 1774, 1778, 2037, 1041, 2038–2040, 1621–1622, 1143, 2041, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035–2036, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 2042–2043
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 917, 5–6, 11, 818, 362, 13, 1917–1918, 823, 826, 869, 824, 1919–1920, 1822–1825, 1921, 1870, 24, 1146, 1829, 1871, 2034, 2044–2048, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787, 2049, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1811, 2050, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 2051, 1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 2051, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 965, 917, 3, 966, 5–6, 10–11, 8–9, 1124–1127, 1151, 1144, 1152, 818, 1252, 1901–1902, 1253, 20–21, 2052, 1903–1904, 2053, 1904, 2054–2058, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 917, 1041, 1046, 12, 1693, 209, 1694–1695, 1042, 2059, 1699, 1696–1697
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 858, 782–805, 807–810, 860–861, 811, 2098–2103, 1959–1960, 2104–2105, 1985–1991, 2106–2108, 60–61, 1857, 63, 2109–2140
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2098–2103, 2106, 60–61, 1857, 63, 2109–2139, 2141
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2098–2103, 2106, 82, 60–61, 1874, 2110–2139, 2142
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2098–2103, 2106, 60–61, 1875, 63, 2143, 2110–2139, 2144
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2098–2103, 2106, 2110–2127, 2145, 2128, 2146, 2130–2136, 2147, 2138–2139, 2148–2149
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2099, 2102, 2150–2153, 1985–1986, 2154, 1988–1990, 2155–2158, 2110–2114, 2159, 2116–2118, 2160–2162, 2122–2123, 2125, 2163–2165, 2133, 2166–2169
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 2100, 2099, 2103, 2102, 2150–2153, 1985–1986, 2154, 1988–1990, 2155–2158, 60–61, 1857, 63, 2109–2114, 2170, 2116–2118, 2171–2173, 2122–2123, 2126, 2125, 2163, 2174–2176, 2134, 2133, 2166, 2177–2180
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 2100, 2099, 2103, 2102, 2150–2153, 1985–1986, 2154, 1988–1990, 2155–2158, 82, 60–61, 1874, 2110–2114, 2170, 2116–2118, 2171–2173, 2122–2123, 2126, 2125, 2163, 2174–2176, 2134, 2133, 2166, 2177–2179, 2181
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 2100, 2099, 2103, 2102, 2150–2153, 1985–1986, 2154, 1988–1990, 2155–2158, 60–61, 1875, 63, 2143, 2110–2114, 2170, 2116–2118, 2171–2173, 2122–2123, 2126, 2125, 2163, 2174–2176, 2134, 2133, 2166, 2177–2179, 2182
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 2100, 2099, 2103, 2102, 1959–1960, 2104–2105, 1985–1991, 2106–2108, 2110–2114, 2170, 2116–2118, 2183–2185, 2122–2123, 2126, 2125, 2127, 2145, 2186–2188, 2134, 2133, 2135, 2189–2193
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 376, 362, 859, 2060–2077, 2194–2195, 2080–2086, 2196–2197, 823, 826, 2198, 824, 2199, 827–828, 11, 829–833, 2200–2201, 837–839, 841–842, 2202–2206, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 2100, 2099, 2103, 2102, 1959–1960, 2104–2105, 1985–1991, 2106–2108, 2110–2114, 2170, 2116–2118, 2183–2185, 2122–2123, 2126, 2125, 2127, 2145, 2186–2188, 2134, 2133, 2135, 2189–2193
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2099, 2102, 2110–2114, 2207, 2116–2118, 2208–2210, 2122–2123, 2125, 2145, 2211, 2133, 2212–2214
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2099, 2102, 1959–1960, 2104–2105, 1985–1991, 2106–2108, 2110–2114, 2215, 2116–2118, 2216–2218, 2122–2123, 2127, 2125, 2219–2220, 2135, 2133, 2221–2224
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 376, 338, 316, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 759, 761, 869, 103, 870, 762, 237, 208, 763, 169, 764–766, 2225, 873, 166, 254, 165, 2226, 770, 874–876, 2227–2228, 25, 38, 192, 40, 200, 777
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1773–1774, 5–6, 1152, 818, 1775–1778, 1622, 1132, 2229–2231, 1041, 2039, 2232–2233, 1760–1764, 1760–1764, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 2234, 2043
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 5–6, 1152, 818, 1142–1143, 1889, 2235–2236
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 1–2, 5, 10, 8, 1152, 2237, 1896–1897, 1623, 2238–2240
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 362, 182, 249–250, 1957, 252, 1958–1967, 1–2, 5, 1152, 13, 1917–1918, 823, 826, 869, 824, 1919–1920, 818, 4, 6, 11, 1822–1825, 1921, 1870, 24, 22, 1829, 1871–1872, 2241–2243, 36, 2244, 38, 192, 40, 1971, 200, 2245, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 362, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 1–2, 5, 1152, 13, 1917–1918, 823, 826, 869, 824, 1919–1920, 818, 4, 6, 11, 1822–1825, 1921, 1870, 24, 22, 1829, 1871–1872, 2241–2243, 36, 2244, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 215, 2258, 217–218, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 1846, 33–36, 2259, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53, 197, 26, 198, 38, 192, 40, 199–202, 1846, 33–36, 2259, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2261–2262, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 215, 2263, 217, 2264–2266, 218, 2267–2270, 1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 215, 2258, 217, 2264–2266, 218, 2267–2269, 2271, 1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 376, 362, 2272–2273, 1861–1863, 2274, 1865, 2275–2288, 61, 182, 249–250, 1957, 252, 1958–1967, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1835–1839, 2289, 1841–1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839, 2289, 1841–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 182, 249–250, 1957, 252, 1958–1967, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 249–250, 1957, 252, 1958–1967, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1857, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 249–250, 1957, 252, 1958–1967, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 249–250, 1957, 252, 1958–1967, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 1859–1865, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 182, 249–250, 1957, 252, 1958–1967, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 55, 31–36, 1878, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 249–250, 1957, 252, 1958–1967, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1857, 55, 31–36, 1878, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 249–250, 1957, 252, 1958–1967, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 55, 31–36, 1878, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 249–250, 1957, 252, 1958–1967, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 1859–1865, 55, 31–36, 1878, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 376, 362, 60–61, 182, 249–250, 1957, 252, 1958–1967, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834–1846, 33–36, 1847–1848, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 249–250, 1957, 252, 1958–1967, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834–1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1835–1846, 33–36, 1847, 1854, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 30–36, 1873, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 30–36, 1873, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 55, 31–36, 1878, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 55, 31–36, 1878, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–36, 1873, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1857, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–36, 1873, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 1852–1853, 25, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–36, 1873, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 1859–1865, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–36, 1873, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–36, 1878, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 60–61, 1857, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–36, 1878, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–36, 1878, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 376, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 1859–1865, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–36, 1878, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 376, 362, 60–61, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1833, 25–29, 26–28, 1834–1846, 33–36, 1847–1848, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25–29, 26–28, 1834–1846, 33–36, 1847, 1854, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 249–252, 1982, 1958–1960, 1984–1991, 2290, 1963, 2291–2293, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 249–252, 1982, 1958–1960, 1984, 2294, 2290, 1963, 2291–2293, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1694, 2295, 182, 249–250, 2296, 252, 1982, 1958–1960, 2105, 1985–1991, 2290, 1963, 2297, 2292–2293, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 1982, 184–186, 1958–1960, 2105, 2298–2300, 2290, 1963, 2301, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 1982, 184–185, 1983, 1959–1960, 1984, 2294, 1992–1994, 1963, 1995–1996, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 1982, 184–185, 1983, 1959–1960, 2105, 1985–1991, 1998, 1993–1994, 1963, 1995–1996, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 182, 1982, 184–185, 1983, 1959–1960, 2105, 2298, 1998, 1993–1994, 1963, 1995–1996, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1846, 33–36, 1847, 1854, 38, 2000, 40, 2001, 1976, 2002–2003, 1979, 2004, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 249–250, 1957, 252, 1958–1967, 60–61, 1857, 63, 1858, 7, 15, 2302, 30–32, 2241–2243, 36, 2303, 38, 192, 40, 1971, 200, 2245, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 249–250, 1957, 252, 1958–1967, 2304–2310, 7, 15, 2302, 30–32, 2241–2243, 36, 2303, 38, 192, 40, 1971, 200, 2245, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 376, 362, 182, 249–250, 1957, 252, 1958–1967, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 6, 11, 1826–1828, 24, 1830, 1852–1853, 7, 2311, 2302, 30–32, 2241–2243, 36, 2303, 38, 192, 40, 1971, 200, 2245, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 249–250, 1957, 252, 1958–1967, 60–61, 1857, 63, 1858, 2312, 55, 31–32, 2241–2243, 36, 2303, 38, 192, 40, 1971, 200, 2245, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 249–250, 1957, 252, 1958–1967, 2304–2310, 2312, 55, 31–32, 2241–2243, 36, 2303, 38, 192, 40, 1971, 200, 2245, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 376, 362, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 6, 11, 1826–1828, 24, 1830, 1852–1853, 7, 2311, 2302, 30–32, 2241–2243, 36, 2313, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 376, 362, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 5, 2312, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 6, 11, 1826–1828, 24, 1830, 1852–1853, 55, 31–32, 2241–2243, 36, 2313, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 60–61, 1857, 63, 1858, 7, 15, 2302, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–32, 2241–2243, 36, 2313, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 2304–2310, 7, 15, 2302, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 30–32, 2241–2243, 36, 2313, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 60–61, 1857, 63, 1858, 2312, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–32, 2241–2243, 36, 2313, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 182, 1982, 184–185, 1983, 1959–1960, 1997, 1962, 1998, 1993–1994, 1963, 1995–1996, 2304–2310, 2312, 189–194, 47, 1999, 206, 197, 26, 198, 38, 192, 40, 200, 202, 55, 31–32, 2241–2243, 36, 2313, 38, 192, 40, 200, 202, 2246, 46–47, 2247, 49, 2248, 47, 2247, 51–52, 2248, 47, 2247, 2249
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 60–61, 1857, 63, 1858, 7, 15, 2302, 2314–2317, 2317–2320, 2317–2319, 2321, 30–32, 2322–2324, 36, 2325, 38, 192, 40, 1971, 200, 2245, 202, 2326–2329, 46–47, 2330, 49, 2331, 47, 2330, 51–52, 2331, 47, 2330, 2332–2333
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 60–61, 1875, 63, 1876, 7, 15, 2302, 2314–2317, 2317–2320, 2317–2319, 2321, 30–32, 2322–2324, 36, 2325, 38, 192, 40, 1971, 200, 2245, 202, 2326–2329, 46–47, 2330, 49, 2331, 47, 2330, 51–52, 2331, 47, 2330, 2332–2333
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 2304–2310, 7, 15, 2302, 2314–2317, 2317–2320, 2317–2319, 2321, 30–32, 2322–2324, 36, 2325, 38, 192, 40, 1971, 200, 2245, 202, 2326–2329, 46–47, 2330, 49, 2331, 47, 2330, 51–52, 2331, 47, 2330, 2332–2333
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 60–61, 1857, 63, 1858, 2312, 2314–2317, 2317–2320, 2317–2319, 2321, 55, 31–32, 2322–2324, 36, 2325, 38, 192, 40, 1971, 200, 2245, 202, 2326–2329, 46–47, 2330, 49, 2331, 47, 2330, 51–52, 2331, 47, 2330, 2332–2333
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 2304–2310, 2312, 2314–2317, 2317–2320, 2317–2319, 2321, 55, 31–32, 2322–2324, 36, 2325, 38, 192, 40, 1971, 200, 2245, 202, 2326–2329, 46–47, 2330, 49, 2331, 47, 2330, 51–52, 2331, 47, 2330, 2332–2333
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 6, 11, 1826–1828, 24, 1830, 1852–1853, 7, 2311, 2302, 2334–2335, 2316, 2017, 2017, 2318–2320, 2017, 2318–2319, 2321, 30–32, 2336–2338, 36, 2339, 38, 192, 40, 1971, 200, 2245, 202, 2326, 2340–2342, 46–47, 2343, 49, 2344, 47, 2343, 51–52, 2344, 47, 2343, 2345–2346
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 6, 11, 1826–1828, 24, 1830, 1852–1853, 60–61, 1875, 63, 1876, 7, 2311, 2302, 2347–2349, 2316, 2350, 2350, 2318–2320, 2350, 2318–2319, 2321, 30–32, 2351–2353, 36, 2354, 38, 192, 40, 1971, 200, 2245, 202, 2326, 2355–2357, 46–47, 2358, 49, 2359, 47, 2358, 51–52, 2359, 47, 2358, 2360–2361
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 376, 362, 5, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 6, 11, 1826–1828, 24, 1830, 1852–1853, 2304–2310, 7, 2311, 2302, 2347–2349, 2316, 2350, 2350, 2318–2320, 2350, 2318–2319, 2321, 30–32, 2351–2353, 36, 2354, 38, 192, 40, 1971, 200, 2245, 202, 2326, 2355–2357, 46–47, 2358, 49, 2359, 47, 2358, 51–52, 2359, 47, 2358, 2360–2361
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 858, 782–805, 807–810, 860–861, 811, 60–61, 1857, 63, 2109–2114, 2362, 2116–2118, 2363, 2184, 2364, 2122–2126, 2365–2367, 2132–2134, 2368–2371
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 858, 782–805, 807–810, 860–861, 811, 82, 60–61, 1874, 2110–2114, 2362, 2116–2118, 2363, 2184, 2364, 2122–2126, 2365–2367, 2132–2134, 2368–2370, 2372
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 858, 782–805, 807–810, 860–861, 811, 60–61, 1875, 63, 2373, 2110–2114, 2362, 2116–2118, 2363, 2184, 2364, 2122–2126, 2365–2367, 2132–2134, 2368–2370, 2374
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 2098–2099, 2104, 2101–2102, 1958–1961, 2375–2376, 2107–2108, 2110–2114, 2377, 2116–2118, 2378, 2184, 2379, 2122–2125, 2127, 2380–2382, 2132–2133, 2135, 2383–2386
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 2098–2099, 2104, 2101–2102, 1959–1960, 2105, 1985–1991, 2106–2108, 2110–2114, 2377, 2116–2118, 2378, 2184, 2379, 2122–2125, 2127, 2380–2382, 2132–2133, 2135, 2383–2385, 2387
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2100, 2099, 2103, 2102, 2106, 60–61, 1857, 63, 2109–2114, 2170, 2116–2118, 2183–2185, 2122–2123, 2126, 2125, 2127, 2186, 2388, 2188, 2134, 2133, 2135, 2189, 2389, 2191, 2390
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 376, 362, 859, 2060–2077, 2194–2195, 2080–2086, 2196–2197, 823, 826, 2198, 824, 2199, 827–828, 11, 829–833, 2200–2201, 837–839, 841–842, 2202–2206, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2100, 2099, 2103, 2102, 2106, 60–61, 1857, 63, 2109–2114, 2170, 2116–2118, 2183–2185, 2122–2123, 2126, 2125, 2127, 2186, 2388, 2188, 2134, 2133, 2135, 2189, 2389, 2191, 2390
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2100, 2099, 2103, 2102, 2106, 82, 60–61, 1874, 2110–2114, 2170, 2116–2118, 2183–2185, 2122–2123, 2126, 2125, 2127, 2186, 2388, 2188, 2134, 2133, 2135, 2189, 2389, 2191, 2391
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1816–1817, 5, 10, 8, 1152, 1818–1820, 2094–2097, 1959–1960, 2104–2105, 1985–1991, 2107–2108, 2100, 2099, 2103, 2102, 2106, 60–61, 1875, 63, 2373, 2110–2114, 2170, 2116–2118, 2183–2185, 2122–2123, 2126, 2125, 2127, 2186, 2388, 2188, 2134, 2133, 2135, 2189, 2389, 2191, 2392
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1959–1960, 2104, 1984–1991, 2393, 2107–2108, 2099, 2102, 2110–2114, 2215, 2116–2118, 2216–2218, 2122–2123, 2127, 2125, 2219, 2394, 2135, 2133, 2221, 2395–2396
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1959–1960, 2104–2105, 1985–1991, 2106–2108, 2099, 2102, 2110–2114, 2215, 2116–2118, 2216–2218, 2122–2123, 2127, 2125, 2219, 2394, 2135, 2133, 2221, 2395, 2397
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 1959–1960, 2104–2105, 1985–1991, 2106–2108, 2099, 2102, 2110–2114, 2215, 2116–2118, 2216–2218, 2122–2123, 2127, 2125, 2219–2220, 2135, 2133, 2221–2223, 2398
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 376, 362, 782–805, 807–813, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–845, 2399–2400, 2110–2114, 2401, 2116–2118, 2402, 2217, 2403, 2122–2125, 2404–2405, 2132–2133, 2406–2409
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 376, 362, 782–794, 2098, 795–805, 807–811, 2101, 812–813, 2060–2088, 823–824, 2089, 826–828, 11, 2099, 829–833, 2090–2091, 836–839, 841–845, 2102, 2399–2400, 2110–2114, 2401, 2116–2118, 2402, 2217, 2403, 2122–2125, 2410–2411, 2132–2133, 2406–2408, 2412
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 376, 362, 782–805, 807–813, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–845, 2399–2400, 2110–2114, 2401, 2116–2118, 2402, 2217, 2403, 2122–2125, 2404–2405, 2132–2133, 2406–2408, 2413
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 376, 362, 782–794, 2098, 795–805, 807–811, 2101, 812–813, 2060–2088, 823–824, 2089, 826–828, 11, 2099, 829–833, 2090–2091, 836–839, 841–845, 2102, 2399–2400, 2110–2114, 2401, 2116–2118, 2402, 2217, 2403, 2122–2125, 2410–2411, 2132–2133, 2406–2408, 2414
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 376, 362, 782–805, 807–813, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–845, 2399–2400, 2110–2114, 2401, 2116–2118, 2402, 2217, 2403, 2122–2125, 2404, 2415, 2132–2133, 2406, 2416–2417
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 376, 362, 782–794, 2098, 795–805, 807–811, 2101, 812–813, 2060–2088, 823–824, 2089, 826–828, 11, 2099, 829–833, 2090–2091, 836–839, 841–845, 2102, 2399–2400, 2110–2114, 2401, 2116–2118, 2402, 2217, 2403, 2122–2125, 2410, 2418, 2132–2133, 2406, 2416, 2419
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 239, 770–773, 1731–1732, 2110–2114, 2420, 2116–2118, 2421, 2209, 2422, 2122–2123, 2423–2427
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 376, 338, 316, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 2428, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 239, 770–773, 146, 1731–1732, 2110–2114, 2420, 2116–2118, 2421, 2209, 2422, 2122–2123, 2423, 2429, 2425–2426, 2430
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 2428, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 239, 770–773, 146, 1731–1732, 2110–2114, 2420, 2116–2118, 2421, 2209, 2422, 2122–2123, 2423, 2429, 2425, 2431–2433
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 376, 362, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 759, 761, 869, 103, 870, 762, 237, 208, 2428, 763, 169, 764–766, 2225, 873, 166, 254, 165, 239, 770, 874–876, 146, 2227–2228, 2110–2114, 2420, 2116–2118, 2421, 2209, 2422, 2122–2123, 2423, 2429, 2425, 2431–2432, 2434
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 759, 103, 1729, 761–762, 237, 208, 763, 169, 764–766, 1730, 872, 769, 166, 254, 165, 239, 770–773, 1731–1732, 2110–2114, 2420, 2116–2118, 2421, 2209, 2422, 2122–2123, 2423–2425, 2431–2432, 2435
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2436–2441
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2436–2437, 2440, 2438–2439, 2442
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2436–2437, 2443, 2440, 2438–2439, 2444–2445
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2436–2440, 2446, 2445, 2447
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2436–2437, 2445, 2448–2450
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2436–2437, 2445, 2448–2449
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2436–2437, 2439, 361, 2451, 1320, 2452, 2440, 2453–2463
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2436–2437, 2440, 2439, 361, 2451, 1320, 2452–2462, 2464
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2436, 2448–2449, 1052, 2465, 1052, 2465, 1052, 2465
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2466–2471
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2472–2474, 2466–2468, 2475–2477
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2466–2468, 2475–2477
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2436–2439, 2445, 2478
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2436–2437, 2347, 2445, 2448–2449, 2479–2480
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 361, 2440, 2481–2482
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2436, 2448–2449
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2436, 2448–2449, 2483–2484
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2436, 158, 361, 2440, 2453, 2485, 316, 1–2, 2486, 12–13, 2487–2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2436, 158, 361, 2440, 2453, 2485, 316, 1–2, 2486, 12–13, 2487–2498, 2506, 2500–2504, 2507, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2436, 158, 361, 2440, 2453, 2485, 316, 1–2, 2486, 12–13, 2487–2493, 2508–2511, 2495, 2497, 2512–2513, 2500–2502, 2514–2515, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2436, 158, 361, 2440, 2453, 2485, 316, 1–2, 2486, 12–13, 2487–2493, 2508–2511, 2495, 2497, 2512, 2516, 2500–2502, 2514–2515, 2517, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2436, 158, 2485, 316, 1–2, 237, 12–13, 2451, 1320, 2453, 2487, 2518–2519, 2490–2491, 2520–2525, 2502, 2526–2527, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2436, 158, 361, 2440, 2485, 316, 1–2, 237, 12–13, 2451, 2487, 2518–2519, 2490–2491, 2520–2524, 2499, 2528, 2502, 2526, 2529, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2436, 158, 361, 2452, 2485, 316, 1–2, 237, 12–13, 2451, 2487, 2518–2519, 2490–2491, 2520–2524, 2481, 2528, 2530, 2502, 2526, 2531, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2436, 158, 361, 2485, 316, 1–2, 237, 12–13, 2487, 2518–2519, 2490–2491, 2520–2524, 2499, 2532, 2502, 2526, 2533–2534, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2436, 158, 361, 2452, 2485, 316, 1–2, 237, 12–13, 2451, 2487, 2518–2519, 2490–2491, 2520–2521, 165, 2535–2537, 2523, 2513, 2528, 2502, 2526, 2538, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2436, 158, 361, 2452, 2485, 316, 1–2, 237, 12–13, 2451, 2487, 2518–2519, 2490–2491, 2520–2521, 165, 2535–2537, 2523, 2539, 2528, 2530, 2502, 2526, 2538, 2505
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2436, 158, 361, 2440, 2453, 2485, 316, 1–2, 2486, 12–13, 2487–2497, 2540, 2458, 2502, 2541, 2499–2501, 2542–2543, 2505
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 2098, 2101, 2099, 2102, 2544–2545, 1959–1960, 2546–2550, 2108, 2551–2554, 2105, 1987, 2555–2558, 2110–2113, 2559–2560, 2116–2118, 2561–2563, 2122–2125, 2127, 2380, 2564, 2382, 2132–2133, 2565–2570
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 858, 782–805, 807–810, 860–861, 811, 2098, 2101, 2099, 2102, 2544, 2571, 1959–1960, 2546, 2572–2574, 2548–2549, 2575, 1995, 2576, 2552–2554, 2105, 1987, 2555–2558, 2110–2113, 2577, 2560, 2116–2118, 2578, 2562, 2579, 2122–2125, 2127, 2580–2582, 2132–2133, 2565, 2583–2587
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2588, 2110–2113, 2589–2590, 2116–2118, 2591–2593, 2122–2123, 2125, 2594–2596, 2133, 2597–2600
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2099, 2102, 2601, 2110–2113, 2602–2603, 2116–2118, 2604, 2592, 2605, 2122–2123, 2125, 2594, 2606–2607, 2133, 2597, 2608–2610
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 376, 362, 859, 2060–2077, 2194–2195, 2080–2086, 2196–2197, 823, 826, 2198, 824, 2199, 827–828, 11, 829–833, 2200–2201, 837–839, 841–842, 2202–2206, 2099, 2102, 2601, 2110–2113, 2602–2603, 2116–2118, 2604, 2592, 2605, 2122–2123, 2125, 2594, 2606–2607, 2133, 2597, 2608–2610
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2611–2613, 1982, 2545, 1959–1960, 2614, 2549, 2615, 2552–2554, 2105, 1987, 2555–2558, 2110–2113, 2559, 2616, 2116–2118, 2617–2619, 2122–2123, 2125, 2127, 2620–2621, 2133, 2565, 2622–2624
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2611, 2625, 1982, 2571, 1959–1960, 2626, 2549, 2627, 2552–2554, 2105, 1987, 2555–2558, 2110–2113, 2577, 2616, 2116–2118, 2628, 2618, 2629, 2122–2123, 2125, 2127, 2630–2631, 2133, 2565, 2632–2634
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2099, 2102, 2544–2545, 1959–1960, 2546–2550, 2108, 2551–2554, 2105, 1987, 2555–2558, 2110–2113, 2559, 2616, 2116–2118, 2617–2619, 2122–2123, 2125, 2127, 2220, 2219, 2133, 2565, 2635–2636, 2623, 2637
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 376, 362, 859, 2060–2088, 823–824, 2089, 826–828, 11, 829–833, 2090–2091, 836–839, 841–844, 2092–2093, 845, 2099, 2102, 2544, 2571, 1959–1960, 2546, 2572–2574, 2548–2549, 2575, 1995, 2576, 2552–2554, 2105, 1987, 2555–2558, 2110–2113, 2577, 2616, 2116–2118, 2628, 2618, 2629, 2122–2123, 2125, 2127, 2638–2639, 2133, 2565, 2640–2641, 2633, 2642
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 60–61, 1875, 63, 1876, 7, 15, 2644, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 1859–1865, 7, 15, 2644, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 60–61, 1875, 63, 1876, 2644, 2018, 55, 31–36, 1981, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 1859–1865, 2644, 2018, 55, 31–36, 1981, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 1859–1865, 7, 15, 2644, 2652, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 60–61, 1875, 63, 1876, 7, 15, 2653, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 1859–1865, 7, 15, 2653, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 60–61, 1875, 63, 1876, 2653, 2018, 55, 31–36, 1981, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 1859–1865, 2653, 2018, 55, 31–36, 1981, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 1859–1865, 7, 15, 2653, 2652, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1859–1865, 7, 15, 2653, 2018, 30–36, 1968, 38, 2019, 40, 1971, 2020, 2654, 2022–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2347, 2655–2658, 2349, 2659–2672
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1320, 2673–2688, 2671–2672
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 60–61, 1857, 63, 1858, 7, 15, 2015–2018, 30–36, 1968, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 60–61, 1875, 63, 1876, 7, 15, 2015–2018, 30–36, 1968, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 82, 60–61, 1874, 2015–2018, 55, 31–36, 1981, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 1859–1865, 2015–2018, 55, 31–36, 1981, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2689, 2016, 2690–2691, 1846, 33–36, 1847, 1854, 38, 2692, 40, 1971, 2693–2697, 1979, 2698, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2015–2018, 1846, 33–36, 1847, 1854, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2699–2700, 2017–2018, 1846, 33–36, 1847, 1854, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2701–2702, 2017–2018, 1846, 33–36, 1847, 1854, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2699, 2703, 2017–2018, 1846, 33–36, 1847, 1854, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2701, 2704, 2017–2018, 1846, 33–36, 1847, 1854, 38, 2019, 40, 1971, 2020–2024, 1979, 2025, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 2347, 2705, 2016, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 2350, 2670, 1846, 33–36, 1847, 1854, 38, 2706, 40, 1971, 2707–2711, 1979, 2712, 46–50, 47–49, 1849, 1839–1845, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 7, 15, 60–61, 1857, 63, 1858, 2015–2016, 25, 2017–2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646, 2713–2714, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 7, 15, 60–61, 1875, 63, 1876, 2015–2016, 25, 2017–2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646, 2713–2714, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 82, 60–61, 1874, 2015–2016, 25, 2017–2018, 55, 31–36, 1981, 38, 2645, 40, 1970–1971, 2646, 2713–2714, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 1859–1865, 2015–2016, 25, 2017–2018, 55, 31–36, 1981, 38, 2645, 40, 1970–1971, 2646, 2713–2714, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 7, 15, 1859–1865, 2015–2016, 2652, 25, 2017–2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646, 2713–2714, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 1846, 33–36, 1847, 2717, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–250, 1957, 252, 1958–1967, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 1816–1817, 1152, 3, 5, 8, 10, 19–21, 1818–1820, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 1846, 33–36, 1847, 2717, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–49, 53, 53, 1850–1851, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249, 2250–2252, 1983, 1959–1960, 1997, 1962–1964, 2253–2257, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–252, 1982, 1958–1960, 1984–1991, 2290, 1963, 2291–2293, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 249–252, 1982, 1958–1960, 1984–1991, 2290, 1963, 2291–2293, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 1694, 2295, 182, 249–250, 2296, 252, 1982, 1958–1960, 2105, 1985–1991, 2290, 1963, 2297, 2292–2293, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970–1972, 2718, 1974–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 376, 362, 60–61, 1857, 63, 1858, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 1984–1994, 1963, 1995–1996, 7, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1825, 15, 1826–1828, 24, 22, 1829–1831, 2715–2716, 25, 30–36, 2719, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 376, 362, 1859–1865, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 811, 860–861, 814–816, 182, 1982, 184–185, 1983, 1959–1960, 2105, 1985–1991, 1998, 1993–1994, 1963, 1995–1996, 3, 5, 8, 10, 19–21, 859, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 2715–2716, 25, 55, 31–36, 2720, 38, 1969, 40, 1970, 1972, 2718, 1975–1980, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2721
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 7, 15, 60–61, 1857, 63, 1858, 2722, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 7, 15, 82, 60–61, 1874, 2722, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 7, 15, 60–61, 1875, 63, 1876, 2722, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 858, 782–794, 1952, 796, 1953–1955, 800–809, 1956, 2643, 860–861, 814–816, 25, 7, 15, 1859–1865, 2722, 2018, 30–36, 1968, 38, 2645, 40, 1970–1971, 2646–2648, 1975, 2022, 2649–2650, 1979, 2651, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 7, 15, 60–61, 1857, 63, 1858, 2722, 2018, 30–36, 1968, 38, 2019, 40, 1971, 2020, 2654, 2022–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 7, 15, 82, 60–61, 1874, 2722, 2018, 30–36, 1968, 38, 2019, 40, 1971, 2020, 2654, 2022–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 7, 15, 60–61, 1875, 63, 1876, 2722, 2018, 30–36, 1968, 38, 2019, 40, 1971, 2020, 2654, 2022–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 376, 362, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 1724–1725, 396–399, 565–566, 1726–1728, 823–824, 1821, 826, 818, 4, 6, 11, 1822–1828, 24, 22, 1829–1831, 1852–1853, 25, 7, 15, 1859–1865, 2722, 2018, 30–36, 1968, 38, 2019, 40, 1971, 2020, 2654, 2022–2024, 1979, 2025, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 858, 792–794, 2723, 2347, 2724, 7, 5, 8, 10, 6, 9, 11, 818, 13, 2725–2727, 2670, 30–36, 2728, 38, 2729, 40, 1970–1971, 2730–2732, 1975, 2709, 2733–2734, 1979, 2735–2739, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2347, 2724, 7, 5, 8, 10, 6, 9, 11, 818, 13, 2725, 2740–2741, 2670, 30–36, 2728, 38, 2706, 40, 1971, 2707, 2742, 2709–2711, 1979, 2712, 2736–2739, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2347, 2724, 2743–2744, 2349, 2659–2660, 2745–2746, 2350, 2350, 2670–2672
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 2226, 770, 874–883, 25, 38, 192, 40, 200, 777
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 376, 362, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 759, 761, 869, 103, 870, 762, 237, 208, 763, 169, 764–766, 2225, 873, 166, 254, 165, 2226, 770, 874–876, 2227–2228, 25, 38, 192, 40, 200, 777
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 376, 362, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 759, 761, 869, 103, 870, 762, 237, 208, 763, 169, 764–766, 2225, 873, 166, 254, 165, 238–239, 770, 874–876, 2227–2228, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776–779
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 376, 362, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 759, 761, 869, 103, 870, 762, 237, 208, 763, 169, 764–766, 2225, 873, 166, 254, 165, 238–239, 770, 874–876, 2227–2228, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885, 856–857
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 376, 362, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 759, 869, 103, 870, 761–762, 237, 208, 763, 169, 764–766, 871–873, 166, 254, 165, 238–239, 770, 874–883, 242–244, 25, 38, 192, 40, 199–200, 776, 884–885, 856–857
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 376, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 215, 2258, 217–218, 189–194, 47, 195–197, 26, 198, 38, 192, 40, 199–202, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53, 197, 26, 198, 38, 192, 40, 199–202, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2261–2262, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 376, 182, 249–252, 1982, 1958–1960, 1984–1991, 2290, 1963, 2291–2293, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 376, 1694, 2295, 182, 249–250, 2296, 252, 1982, 1958–1960, 2105, 1985–1991, 2290, 1963, 2297, 2292–2293, 362, 7, 3, 5, 8, 10, 19–21, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 818, 4, 6, 11, 1822–1825, 15, 1869–1870, 24, 22, 1829, 1871–1872, 1737–1738, 25, 30–36, 1873, 38, 2000, 40, 1971, 2001, 2260, 1976, 2002–2003, 1979, 2004, 46–50, 47–48, 51–52, 50, 47–48, 53
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 376, 362, 965, 917, 3, 966, 5–6, 10–11, 8–9, 1124–1127, 1901–1902, 1151, 1144, 1152, 818, 1252–1253, 20–21, 2052, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 1822–1825, 1869–1870, 24, 1829, 1871, 2034, 1737–1738, 1759, 1904, 2053, 1904, 2747, 2055–2058, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035–2036, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 376, 362, 965, 917, 3, 966, 5–6, 11, 1151, 1144, 1152, 818, 1252–1253, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 1822–1825, 1869–1870, 24, 1829, 1871, 2034, 1737–1738, 1621–1623, 1143, 1633, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035–2036, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 376, 362, 965, 917, 3, 966, 5–6, 11, 1151, 1144, 1152, 818, 1252–1253, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 823, 869, 824, 1868, 826, 1822–1825, 2748, 1827, 1870, 24, 1829, 1871, 2034, 2749–2750, 879–882, 2751, 1621–1623, 1143, 1633, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035, 2752, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 376, 362, 917, 5–6, 11, 818, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 1822–1825, 1869–1870, 24, 1146, 1829, 1871, 2034, 1737–1738, 2044–2048, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787, 2049, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1811, 2050, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 2051, 1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 2051, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 376, 362, 965, 917, 3, 966, 5–6, 11, 1151, 1144, 1152, 818, 1252–1253, 13, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 565–566, 1726, 868, 1735, 823, 826, 869, 824, 1868, 1822–1825, 1869–1870, 24, 1829, 1871, 2034, 1737–1738, 1774, 1778, 2037, 1041, 2038–2040, 1621–1622, 1143, 2041, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035–2036, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 2042–2043
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 376, 362, 965, 917, 3, 966, 5–6, 11, 1151, 1144, 1152, 818, 1252–1253, 377–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 823, 869, 824, 1868, 826, 1822–1825, 2748, 1827, 1870, 24, 1829, 1871, 2034, 2749–2750, 879–882, 2751, 1774, 1778, 2037, 1041, 2038–2040, 1621–1622, 1143, 2041, 1625, 1634, 1159, 1635–1636, 1074, 1637, 1629, 1638, 1631–1632, 1639–1640, 1635–1636, 2035, 2752, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1787–1788, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1789–1794, 1790, 1795, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1801, 321, 335, 1797–1798, 1802, 1792–1794, 1790, 1795, 1803, 457–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 463, 1796–1798, 1804–1805, 1799–1801, 321, 335, 1797–1798, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1806, 456, 463–466, 290, 467–468, 321, 469–475, 473–474, 476, 321, 335, 477, 1807–1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814–1815, 1813, 481–483, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1813, 481–483, 1807–1811, 1814, 1749–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754, 1815, 1813, 481–483, 2042–2043
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 376–380, 319, 381–385, 355, 386–387, 864, 388, 865, 389–390, 866–867, 396–399, 868, 824, 1736, 2749–2750, 879–882, 2751, 1739–1743, 2753–2754, 1746–1750, 1749, 1751, 1749, 1752, 1749, 1753, 1749, 1754
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 183, 2755–2757
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2758, 2755
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2759–2760, 208–209, 2761–2775, 1785
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2776–2779, 208, 2780, 253, 2781–2782, 2767, 2783–2792, 1785
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2793–2795, 2238–2239, 2796–2800, 1785
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2776–2777, 2801–2803, 2238–2239, 2796–2798, 2804–2805, 1785
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2776–2777, 2801–2803, 2238–2239, 2796–2798, 2804–2810
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2811–2813, 2789–2790, 2796–2798, 2814, 2800, 2775, 1785
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2811–2813, 2789–2790, 2796–2798, 2814, 2800, 2806, 2815–2816, 2807–2808, 2817, 2775, 2818, 2810
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2776–2777, 2801–2802, 2819, 2789–2790, 2796–2798, 2820, 2805, 1785
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2776–2777, 2801–2802, 2819, 2789–2790, 2796–2798, 2820, 2805–2808, 2821, 2810, 2822–2824
* `Refine.StarkVerifier.FixedSource.count` — 965, 918–919, 1022, 974, 2825–2828
* `Refine.StarkVerifier.FixedSource.pairs` — 965, 918–919, 1022, 974, 2829, 1112, 2826, 2830–2831
* `Refine.StarkVerifier.FixedSource.rows` — 965, 918–919, 1022, 974, 917, 966, 1166, 2832, 1452, 2833, 1099, 2767, 2826, 2834–2839
* `Refine.StarkVerifier.FixedSource.transfer` — 965, 918–919, 1022, 974, 2840–2841, 2826, 2842–2843
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 917, 1041, 1046, 1042, 2059
* `WireBridge.FixedChild.pinned_of_domain` — 917, 1041, 1046, 1166, 1042, 2059, 2844–2845
* `WireBridge.FixedChild.pinned_of_log23` — 917, 1041, 1046, 1042, 2059, 2846
* `WireBridge.FixedChild.reject_claim_change` — 966, 917, 1041, 1046, 2847–2851
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2852–2867, 917, 1041, 1046, 1166, 2868–2870, 2844, 2871–2876
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2877–2878, 917, 1041, 1046, 1166, 2879–2888, 2844, 2871, 2889–2890, 2872, 2891

## Binder key

```text
[1] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[2] open  {entry} : String
[3] open  {vkA} : ByteArray
[4] open  {vkV} : ByteArray
[5] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[6] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[7] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[8] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[9] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[10] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[11] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[12] open  {idx} : ℕ
[13] open  {rowCap} : ℕ
[14] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[15] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[16] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[17] open  {Qsem} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → Prop
[18] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest8), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[19] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[20] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[21] open  hsA : kA.toPinnedSystem = some sysA
[22] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[23] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[24] open  hsV : kV.toPinnedSystem = some sysV
[25] open  s₀ : Cryptix.CertiFRI.P3.Digest
[26] open (local)  claimsBytes : ByteArray
[27] open (local)  proofBytes : ByteArray
[28] open (local)  maxLogDeg? : Option ℕ
[29] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[30] open (local)  preparedA : Aiur.Modules.Prepared progA
[31] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[32] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[33] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[34] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[35] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[36] open (local)  κ : ℕ → ℕ → ℝ
[37] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[38] open (local)  A : Type
[39] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[40] open (local)  Q : ℕ
[41] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[42] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[43] open (local)  a : Class A adv root
[44] open (local)  W : Bool → ℕ
[45] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[46] open (local)  d : ℕ
[47] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[48] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[49] open (local)  a : Valid l n
[50] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[51] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[52] open (local)  a : R.Good l n
[53] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[54] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[55] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[56] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[57] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[58] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[59] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[60] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[61] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[62] open  {Valid} : Address → (Address → Prop) → Address → Prop
[63] open  hWf : WellFounded fun y x => sem.Dep x y
[64] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[65] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[66] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[67] open  b : Address
[68] open  S : Address → Prop
[69] open  Ax : Address → Prop
[70] open  a : members (b, S, Ax)
[71] open  x : Address
[72] open  a : S x
[73] open  {mode} : Aggr.ValidatorMode Address
[74] open  {S} : Address → Prop
[75] open  {Ax} : Address → Prop
[76] open  hDis : mode.isBindingDischarged = true
[77] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[78] open (local)  x : Address
[79] open (local)  a : S x
[80] open  {α} : Type
[81] open  {β} : Type
[82] open  {accepts} : Ix.DynamicLink.TraceRelation
[83] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[84] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[85] open  {encode} : α → β → Array UInt64
[86] open  {R} : α → β → Prop
[87] open  {x} : α
[88] open  {y} : β
[89] open  hEnc : encode x y = s.expectedMultiStarkClaim
[90] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[91] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[92] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[93] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[94] open  {b} : Address
[95] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[96] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[97] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[98] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[99] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[100] open  {cfg} : Aiur.Optimized.Depth.Config
[101] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[102] open  bits : cfg.bits ≤ 24
[103] open  {id} : String → Except String ℕ
[104] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[105] open  activated : plan.WellFormedActivation
[106] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[107] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[108] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[109] open  ivlsOf : ℕ → List (ℕ × ℕ)
[110] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[111] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[112] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[113] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[114] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[115] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[116] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[117] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[118] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[119] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[120] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[121] open  outside : root.channel ∉ cfg.names
[122] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[123] open  hrows_len : rows.length ≤ 2 ^ 39
[124] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[125] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[126] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[127] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[128] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[129] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[130] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[131] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[132] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[133] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[134] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[135] open (local)  a : c ∈ calls
[136] open (local)  v : Aiur.SourceValue MultiStark.F
[137] open (local)  a : v ∈ c.args
[138] open  {fslots} : ℕ
[139] open  {slots} : ℕ
[140] open  {width} : ℕ
[141] open  {W_aux} : Type
[142] open  [inst] : Fintype W_aux
[143] open  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[144] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[145] open  B : Cryptix.CertiFRI.Stark.BatchBounds
[146] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[147] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[148] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[149] open  hfslots : 32 ≤ fslots
[150] open  hslots : sys.fri.numQueries + 1 ≤ slots
[151] open  hcommit : sys.fri.commitPowBits ≤ width
[152] open  hquery : sys.fri.queryPowBits ≤ width
[153] open  hwidth : 32 ≤ width
[154] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[155] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[156] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[157] open  hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[158] open  {Q} : ℕ
[159] open  {Nv} : ℕ
[160] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[161] open  hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[162] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[163] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[164] open  key : Cryptix.CertiFRI.P3.Wire.Key
[165] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[166] open  hsys : key.toPinnedSystem = some sys
[167] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[168] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[169] open  {vkBytes} : ByteArray
[170] open  {claimsBytes} : ByteArray
[171] open  {proofBytes} : ByteArray
[172] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[173] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[174] open (local)  a : hdr ∈ pb.batch.preamble.headers
[175] open (local)  pos : ℕ
[176] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[177] open (local)  k : ℕ
[178] open (local)  a : k ∈ hdr.logDegrees
[179] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[180] open (local)  a : p ∈ pb.batch.proofs
[181] open (local)  a : k ∈ p.logDegrees
[182] open  {profile} : String
[183] open  {key} : ByteArray
[184] open  {claims} : ByteArray
[185] open  {proof} : ByteArray
[186] open  {fixed} : ByteArray
[187] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[188] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[189] open (local)  {A} : Type
[190] open (local)  {Att} : Type
[191] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[192] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[193] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[194] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[195] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[196] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[197] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[198] open (local)  compactBytes : ByteArray
[199] open (local)  W : ℕ
[200] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[201] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[202] open (local)  output : A → ByteArray × ByteArray
[203] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[204] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[205] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[206] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[207] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[208] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[209] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[210] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[211] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[212] open  hsys : k.toSystem = some sys
[213] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[214] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[215] open  bs : ByteArray
[216] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[217] open (local)  fixed : ByteArray
[218] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[219] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[220] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[221] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[222] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[223] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[224] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[225] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[226] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[227] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[228] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[229] open (local)  a : k.toSystem = some sys
[230] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[231] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[232] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[233] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[234] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[235] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[236] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[237] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[238] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[239] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[240] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[241] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[242] open  hbl : key.params.logBlowup = 2
[243] open  hqn : 128 ≤ key.params.numQueries
[244] open  hqpow : key.params.queryPowBits = 20
[245] open (local)  d : Cryptix.CertiFRI.P3.Digest
[246] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[247] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[248] open (local)  output : A → ByteArray × ByteArray × ByteArray
[249] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[250] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[251] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[252] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[253] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[254] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[255] open  hsys : key.toSystem = some sys
[256] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[257] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[258] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[259] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[260] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[261] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[262] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[263] open  env : Ix.Environment
[264] open  roots : List Ix.Name
[265] open  sub : Ix.Environment
[266] open  ixe : Ixon.Env
[267] open  failures : Ix.Cert.Failures
[268] open  t : Ix.Kernel.RoleTable
[269] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[270] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[271] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[272] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[273] open  a : Ix.Cert.NoFailure failures sub
[274] open  a : Ix.Cert.PublishedRolesBound t ixe
[275] open  a : Ix.Cert.PublishedAgree ixe
[276] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[277] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[278] open (local)  n : Ix.Name
[279] open (local)  ci : Ix.ConstantInfo
[280] open (local)  a : sub.consts.get? n = some ci
[281] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[282] open (local)  a : c ∈ envQ.consts
[283] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[284] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[285] open (local)  V : Type w
[286] open (local)  [inst] : Ix.Kernel.SetTheory V
[287] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[288] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[289] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[290] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[291] open (local)  ρ : Ix.Kernel.BVarIdx → V
[292] open (local)  a : (n, ci) ∈ sub.consts.toList
[293] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[294] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[295] open  {vk} : ByteArray
[296] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[297] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[298] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[299] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[300] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[301] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[302] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[303] open  {Pub} : Type
[304] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[305] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[306] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[307] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[308] open  hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)
[309] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[310] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[311] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[312] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[313] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[314] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[315] open  V : Type u
[316] open  [inst] : Ix.Kernel.SetTheory V
[317] open  {statement} : Ix.HostAdmission.Statement
[318] open  {artifact} : Ixon.Env
[319] open  {limits} : Ix.Kernel.Admission.Limits
[320] open  checked : Ix.HostAdmission.Checked statement artifact limits
[321] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[322] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[323] open (local)  T : V
[324] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[325] open (local)  a : T = Ix.Kernel.SetTheory.empty
[326] open  V : Type v
[327] open  {hash} : ByteArray → Address
[328] open  {binding} : Ix.Kernel.Admission.Binding
[329] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[330] open  {records} : Ix.Kernel.Admission.Records
[331] open  {blobs} : Ix.Kernel.Ingress.Blobs
[332] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[333] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[334] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[335] open (local)  a : ci ∈ env.consts
[336] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[337] open  {md} : Ix.Kernel.Mode
[338] open  V : Type w
[339] open  ev : Ix.Kernel.Evidences md
[340] open  ds : Array (Ix.Kernel.Declaration md)
[341] open  env : Ix.Kernel.Env md
[342] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[343] open  cfg : Ix.Kernel.Cached.FoldConfig
[344] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[345] open  {cfg} : IxCC.Recheck.Config
[346] open  {c} : IxCC.Recheck.Cert
[347] open  {f} : IxCC.Recheck.FrontFir
[348] open  {g} : IxCC.Fir.FunId
[349] open  {view} : IxCC.Correct.View
[350] open  {target} : IxCC.Ixon.Address
[351] open  {rootC} : IxCC.Src.CId
[352] open  {abi} : IxCC.Correct.Abi
[353] open  {shapes} : IxCC.SrcShape.Cert
[354] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[355] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[356] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[357] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[358] open  {prepared} : Aiur.Modules.Prepared modProg
[359] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[360] open  {ns} : List ℕ
[361] open  {n} : ℕ
[362] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[363] open  {env} : IxCC.Ixon.V3.Env
[364] open  {inp} : IxCC.Recheck.Input
[365] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[366] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[367] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[368] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[369] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[370] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[371] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[372] open  hlen : ns.length = abi.arity
[373] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[374] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[375] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[376] open  {profileRows} : Std.HashMap String ℕ
[377] open  {bytes} : ByteArray
[378] open  {equations} : Json
[379] open  {roots} : List String
[380] open  {noInlineAddrs} : List IxCC.Ixon.Address
[381] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[382] open  {fr} : IxCC.AiurBackend.Driver.Front
[383] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[384] open  {env?} : Option IxCC.Ixon.V3.Env
[385] open  {rootIdx} : ℕ
[386] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[387] open  {fuelErase} : Bool
[388] open  {deadFieldErase} : Bool
[389] open  {partialEvalTargeted} : Bool
[390] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[391] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[392] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[393] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[394] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[395] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[396] open  {manifestRoot} : IxCC.Src.CId
[397] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[398] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[399] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[400] open  {compCfg} : Aiur.Optimized.Config
[401] open  {perChipDegreeBudget} : Bool
[402] open  {logBlowup} : ℕ
[403] open  {extDegree} : ℕ
[404] open  {isZk} : Bool
[405] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[406] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 2335
[407] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 3
[408] open  {finalGroups} : List (String × List String)
[409] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[410] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[411] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[412] open  {trace} : ByteArray
[413] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[414] open  {bindings} : List (IxCC.Fir.FunId × String)
[415] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[416] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[417] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[418] open  valid : rom.Valid
[419] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 36338859297996800
[420] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[421] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[422] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[423] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[424] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[425] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[426] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[427] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[428] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[429] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[430] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[431] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[432] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[433] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[434] open  {refClaim} : ByteArray
[435] open  {refRoleBytes} : ByteArray
[436] open  {refConstBytes} : ByteArray
[437] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[438] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[439] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[440] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[441] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[442] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[443] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[444] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[445] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[446] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × List UInt8
[447] open (local)  a : x ∈ p.consts
[448] open (local)  a : x ∈ p.blobs
[449] open (local)  a : x ∈ p.roles
[450] open (local)  a : x ∈ p.trees
[451] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × ℕ
[452] open (local)  a : x ∈ p.hints
[453] open (local)  a : x ∈ p.advice
[454] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[455] open (local)  a : IxCCAiur.IxVM.claimStoreFrontier (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).index (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w0 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w1 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w2 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w3 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w4 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w5 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w6 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w7 = none
[456] open (local)  a : env.consts = []
[457] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[458] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[459] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[460] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[461] open (local)  a : caps.eta = true
[462] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[463] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[464] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[465] open (local)  hint : Ix.Kernel.ReducibilityHint
[466] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[467] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[468] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[469] open (local)  a : env.find? n = some ci
[470] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[471] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[472] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[473] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[474] open (local)  a : c ∈ env.consts
[475] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[476] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[477] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[478] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[479] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim
[480] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim = refClaim
[481] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw = refRoleBytes
[482] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw' = refConstBytes
[483] open (local)  a : image = refConstBytes
[484] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[485] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[486] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[487] open  {K} : Type
[488] open  [inst] : Field K
[489] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[490] open  β : K
[491] open  γ : K
[492] open  {P0} : IxCC.Fir.Program
[493] open  {P1} : IxCC.Fir.Program
[494] open  {P2} : IxCC.Fir.Program
[495] open  {P3} : IxCC.Fir.Program
[496] open  {P4} : IxCC.Fir.Program
[497] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[498] open  {minFuel} : ℕ
[499] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[500] open  {origOf} : Array IxCC.Fir.FunId
[501] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[502] open  {cert} : IxCC.Fir.Shape.ShapeCert
[503] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[504] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[505] open  prepared : Aiur.Modules.Prepared moduleProg
[506] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[507] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[508] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[509] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[510] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[511] open  {external} : String
[512] open  {entryNm} : String
[513] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[514] open  selected : prepared.find? external = some entry
[515] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[516] open  {root} : IxCC.Fir.FunId
[517] open  {fd} : IxCC.Fir.Fun
[518] open  hfun : P4.fun? root = some fd
[519] open  hsz : root < P4.size
[520] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[521] open  hexp0 : root ∈ P0.exports
[522] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[523] open  hdesc : desc.matches P4 cert root = true
[524] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[525] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[526] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[527] open  {recheckCfg} : IxCC.Recheck.Config
[528] open  {Psrc} : IxCC.Src.Program
[529] open  {recheckCert} : IxCC.Recheck.Cert
[530] open  {front} : IxCC.Recheck.FrontFir
[531] open  {rootAddr} : IxCC.Ixon.Address
[532] open  {srcRoot} : IxCC.Src.CId
[533] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[534] open  hP0 : front.fir = P0
[535] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[536] open  hexpFront : front.fir.exports[rootIdx]? = some root
[537] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[538] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[539] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[540] open  outside : rootMsg.channel ∉ cfg.names
[541] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[542] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[543] open  callableId : String → ℕ
[544] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[545] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[546] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[547] open  romWidths : List ℕ
[548] open  hndRom : romWidths.Nodup
[549] open  logBlowup : ℕ
[550] open  extDegree : ℕ
[551] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[552] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[553] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[554] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[555] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[556] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[557] open  acc : ℕ → ℕ → ℕ → K
[558] open  accInitial : ℕ → K
[559] open  accFinal : ℕ → K
[560] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[561] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[562] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[563] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[564] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[565] open  {bindSlope} : ℕ
[566] open  {bindSlack} : ℕ
[567] open  {ptrSlope} : ℕ
[568] open  {ptrSlack} : ℕ
[569] open  {romDepth} : ℕ
[570] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[571] open  hRowCap : rowCap ≤ 2 ^ 39
[572] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[573] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[574] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[575] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[576] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[577] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[578] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[579] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[580] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[581] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[582] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[583] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[584] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[585] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[586] open (local)  a : a ∈ rom.entries
[587] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[588] open (local)  a : b ∈ rom.entries
[589] open (local)  a : a.1 = b.1
[590] open (local)  a : a.2.length = b.2.length
[591] open  {pB} : IxCCAiur.IxVM.VerifyParams
[592] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[593] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[594] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[595] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[596] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[597] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[598] open  preB : Bool
[599] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[600] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[601] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[602] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[603] open  {F} : Type
[604] open  [inst] : Field F
[605] open  [inst] : DecidableEq F
[606] open  {encoder} : IxCC.Fir.FunId
[607] open  {P} : IxCC.Fir.Program
[608] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[609] open  {s} : Aiur.Generic.Source F
[610] open  {skip} : List String
[611] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[612] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[613] open  {ids} : List IxCC.Fir.FunId
[614] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[615] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[616] open  {closed} : List String
[617] open  {extSet} : List String
[618] open  {sub} : List String
[619] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[620] open  {slope} : ℕ
[621] open  {slack} : ℕ
[622] open  {cap} : ℕ
[623] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[624] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[625] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[626] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[627] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[628] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[629] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[630] open  hs : 63 ≤ slope
[631] open  ht : 139 ≤ slack
[632] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[633] open  g : IxCC.Fir.FunId
[634] open  a : g ∈ ids
[635] open  fd : IxCC.Fir.Fun
[636] open  a : P.fun? g = some fd
[637] open  a : g < P.size
[638] open  n : ℕ
[639] open  a : n < cap
[640] open  vs : List IxCC.Fir.Val
[641] open  ws : List (Aiur.SourceValue F)
[642] open  h : Aiur.Heap F
[643] open  r : Aiur.SourceValue F
[644] open  h' : Aiur.Heap F
[645] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[646] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[647] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[648] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[649] open  {fuel} : ℕ
[650] open  {front} : Option IxCC.AiurBackend.Driver.Front
[651] open  {fold} : Bool
[652] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[653] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[654] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[655] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[656] open  a : l.loweredRaw? = some lp
[657] open  a : l.loweredPreFuse? = some run
[658] open  a : l.paramsDesc? = some desc
[659] open  a : l.bigNatPlan.isEmpty = false
[660] open (local)  f : IxCC.Fir.FunId
[661] open (local)  a : f ∉ l.boundFunIds
[662] open (local)  vs : List IxCC.Fir.Val
[663] open (local)  a : f ∈ l.boundFunIds
[664] open (local)  fd : IxCC.Fir.Fun
[665] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[666] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[667] open (local)  d' : ℕ
[668] open (local)  a : d' < cap
[669] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[670] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[671] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[672] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[673] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[674] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[675] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[676] open (local)  a : guard.allowed f vs
[677] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[678] open  f : IxCC.Fir.FunId
[679] open  a : f ∈ ids
[680] open  a : P.fun? f = some fd
[681] open  a : f < P.size
[682] open  d' : ℕ
[683] open  a : d' < cap
[684] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[685] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[686] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[687] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[688] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[689] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[690] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[691] open (local)  a : l.loweredRaw? = some lp
[692] open (local)  a : l.loweredPreFuse? = some run
[693] open (local)  a : l.paramsDesc? = some desc
[694] open (local)  a : l.bigNatPlan.isEmpty = false
[695] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[696] open (local)  a : sp ∈ w.2.2.2.2.2
[697] open (local)  g : IxCC.Fir.FunId
[698] open (local)  a : g ∈ l.boundFunIds
[699] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[700] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[701] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[702] open  a : f ∈ l.boundFunIds
[703] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[704] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[705] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[706] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[707] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[708] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[709] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[710] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[711] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[712] open  {w} : Aiur.Generic.SourceSemantics.World F
[713] open  {vs} : List IxCC.Fir.Val
[714] open  {ws} : List (Aiur.SourceValue F)
[715] open  {h} : Aiur.Heap F
[716] open  {h'} : Aiur.Heap F
[717] open  {r} : Aiur.SourceValue F
[718] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[719] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[720] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[721] open  hf : P.fun? g = some fd
[722] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[723] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[724] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[725] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[726] open  V₀ : Type w
[727] open  [inst] : Ix.Kernel.SetTheory V₀
[728] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[729] open  {exe} : ByteArray
[730] open  {bin} : ByteArray
[731] open  {thm} : ByteArray
[732] open  {eqs} : Option ByteArray
[733] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[734] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[735] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[736] open (local)  args : List (List ℕ)
[737] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[738] open (local)  s₀ : IxCC.X86.ByteEval.State
[739] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[740] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[741] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[742] open (local)  e : IxCC.X86.Exe.Process.Sys
[743] open (local)  a : e ∈ σ
[744] open (local)  s : IxCC.X86.ByteEval.State
[745] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[746] open (local)  a : IxCC.X86.Word
[747] open (local)  a : ¬IxCC.Correct.Writable exe a
[748] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[749] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[750] open (local)  fd : IxCC.X86.Word
[751] open (local)  b : List UInt8
[752] open (local)  r : IxCC.X86.Word
[753] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[754] open (local)  a : fd = 0
[755] open (local)  N : Ix.Kernel.Model V out.t.kenv
[756] open  {front} : IxCC.AiurBackend.Driver.Front
[757] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[758] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[759] open  {groups} : List (String × List String)
[760] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[761] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[762] open  {entryIdx} : ℕ
[763] open  {packageBytes} : ByteArray
[764] open  {sourceBytes} : ByteArray
[765] open  {pinnedPkgDigest} : ByteArray
[766] open  {pinnedVkDigest} : ByteArray
[767] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[768] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[769] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[770] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[771] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[772] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[773] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[774] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[775] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[776] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[777] open (local)  out : A → ByteArray × ByteArray × ByteArray
[778] open (local)  a : work ≤ 2 ^ 60
[779] open (local)  a : work ≤ 2 ^ 80
[780] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[781] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[782] open  {frontF} : IxCC.AiurBackend.Driver.Front
[783] open  {idxF} : ℕ
[784] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[785] open  {ptrSlopeF} : ℕ
[786] open  {ptrSlackF} : ℕ
[787] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[788] open  {groupsF} : List (String × List String)
[789] open  {idF} : String → Except String ℕ
[790] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[791] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[792] open  {entryIdxF} : ℕ
[793] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[794] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[795] open  {packageBytesF} : ByteArray
[796] open  {vkBytesF} : ByteArray
[797] open  {sourceBytesF} : ByteArray
[798] open  {pinnedPkgDigestF} : ByteArray
[799] open  {pinnedVkDigestF} : ByteArray
[800] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[801] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[802] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[803] open  hsysF : keyF.toPinnedSystem = some sysF
[804] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[805] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[806] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[807] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[808] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[809] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[810] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[811] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[812] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[813] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[814] open  hblF : keyF.params.logBlowup = 2
[815] open  hqnF : 128 ≤ keyF.params.numQueries
[816] open  hqpowF : keyF.params.queryPowBits = 20
[817] open  {frontV} : IxCC.AiurBackend.Driver.Front
[818] open  {idxV} : ℕ
[819] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[820] open  {ptrSlopeV} : ℕ
[821] open  {ptrSlackV} : ℕ
[822] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[823] open  {groupsV} : List (String × List String)
[824] open  {idV} : String → Except String ℕ
[825] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[826] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[827] open  {entryIdxV} : ℕ
[828] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[829] open  {packageBytesV} : ByteArray
[830] open  {vkBytesV} : ByteArray
[831] open  {sourceBytesV} : ByteArray
[832] open  {pinnedPkgDigestV} : ByteArray
[833] open  {pinnedVkDigestV} : ByteArray
[834] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[835] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[836] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[837] open  hsysV : keyV.toPinnedSystem = some sysV
[838] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[839] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[840] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[841] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[842] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[843] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[844] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[845] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[846] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[847] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[848] open  hblV : keyV.params.logBlowup = 2
[849] open  hqnV : 128 ≤ keyV.params.numQueries
[850] open  hqpowV : keyV.params.queryPowBits = 20
[851] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[852] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[853] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[854] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[855] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[856] open (local)  a : work2 ≤ 2 ^ 60
[857] open (local)  a : work2 ≤ 2 ^ 80
[858] open  {rowCapF} : ℕ
[859] open  {rowCapV} : ℕ
[860] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[861] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[862] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[863] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[864] open  {fuelEraseMin} : ℕ
[865] open  {constFold} : Bool
[866] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[867] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[868] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[869] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[870] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[871] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[872] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[873] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[874] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[875] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[876] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[877] open  hCount : pc.cert.compiled.inlined.program.functions.length = 2335
[878] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 3
[879] open  hFuel : fuelEraseMin = 4611686018427387903
[880] open  hFold : constFold = true
[881] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[882] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[883] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 36338859297996800
[884] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[885] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[886] open  {u32D} : ℕ
[887] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[888] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[889] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[890] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[891] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[892] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[893] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[894] open  compiled : Aiur.Optimized.GenericArtifact specialized
[895] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[896] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[897] open  a : cfg.bits ≤ 24
[898] open  a : plan.WellFormedActivation
[899] open  {rom} : Aiur.WidthROM IxVM_A.F
[900] open  a : rom.Valid
[901] open  a : rom.entries.length ≤ 2 ^ 39
[902] open  d : IxVM.Refinement.Digest
[903] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[904] open  {output} : Aiur.WireValue IxVM_A.F
[905] open  {result} : Aiur.Value IxVM_A.F
[906] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[907] open  {root} : Aiur.Circuit.Message IxVM_A.F
[908] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[909] open  a : root.channel ∉ cfg.names
[910] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[911] open  a : rows.length ≤ 2 ^ 39
[912] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[913] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[914] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[915] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[916] open (local)  v : Aiur.SourceValue IxVM_A.F
[917] open  {kb} : ByteArray
[918] open  {r} : Aiur.SourceValue MultiStark.F
[919] open  {h} : Aiur.Heap MultiStark.F
[920] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[921] open (local)  c : StarkWire.U64List
[922] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[923] open (local)  a : StarkWire.u64ListLen c ≤ 18
[924] open (local)  hd : StarkWire.ShardHeader
[925] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[926] open (local)  b : ℕ
[927] open (local)  a : b ∈ hd.active.toL
[928] open (local)  a : b ∈ hd.logDegrees.toL
[929] open (local)  xs : StarkWire.U64List
[930] open (local)  a : xs ∈ hd.claims.toL
[931] open (local)  x : StarkWire.U64Bytes
[932] open (local)  a : x ∈ xs.toL
[933] open (local)  m : StarkWire.BatchMessage
[934] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[935] open (local)  a : x ∈ m.args.toL
[936] open (local)  p : StarkWire.ShardProof
[937] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[938] open (local)  a : b ∈ p.active.toL
[939] open (local)  e : StarkWire.ExtGl
[940] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[941] open (local)  a : b ∈ p.logDegrees.toL
[942] open (local)  c : StarkWire.DigestBytesList
[943] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[944] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[945] open (local)  bo : StarkWire.BatchMultiOpening
[946] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[947] open (local)  xss : StarkWire.U64ListList
[948] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[949] open (local)  a : xs ∈ xss.toL
[950] open (local)  d : StarkWire.DigestBytes
[951] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[952] open (local)  st : StarkWire.CommitPhaseMultiStep
[953] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[954] open (local)  es : StarkWire.ExtGlList
[955] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[956] open (local)  a : e ∈ Refine.ProofDes.extsL es
[957] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[958] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[959] open (local)  ess : StarkWire.ExtGlListList
[960] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[961] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[962] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[963] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[964] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[965] open  {s} : Aiur.Generic.Source MultiStark.F
[966] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[967] open  {C} : StarkWire.SysCircuitList
[968] open  {I} : StarkWire.OptIdxList
[969] open  {A} : StarkWire.NatList
[970] open  {av} : Aiur.SourceValue MultiStark.F
[971] open  {idv} : Aiur.SourceValue MultiStark.F
[972] open  {prv} : Aiur.SourceValue MultiStark.F
[973] open  {t} : Aiur.Heap MultiStark.F
[974] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[975] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[976] open  ha : Refine.RepNatList h A av
[977] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[978] open  {vi} : Aiur.SourceValue MultiStark.F
[979] open  {ai} : Aiur.SourceValue MultiStark.F
[980] open  {aidx} : Aiur.SourceValue MultiStark.F
[981] open  {vb} : Aiur.SourceValue MultiStark.F
[982] open  {dh} : Aiur.SourceValue MultiStark.F
[983] open  {vpd} : Aiur.SourceValue MultiStark.F
[984] open  {addr1} : Aiur.SourceValue MultiStark.F
[985] open  {as1} : Aiur.SourceValue MultiStark.F
[986] open  {w1} : Aiur.SourceValue MultiStark.F
[987] open  {as2} : Aiur.SourceValue MultiStark.F
[988] open  {addr2} : Aiur.SourceValue MultiStark.F
[989] open  {as3} : Aiur.SourceValue MultiStark.F
[990] open  {w2} : Aiur.SourceValue MultiStark.F
[991] open  {astop} : Aiur.SourceValue MultiStark.F
[992] open  {mV} : Aiur.Heap MultiStark.F
[993] open  {mA} : Aiur.Heap MultiStark.F
[994] open  {m1} : Aiur.Heap MultiStark.F
[995] open  {mh} : Aiur.Heap MultiStark.F
[996] open  {mpd} : Aiur.Heap MultiStark.F
[997] open  {m2} : Aiur.Heap MultiStark.F
[998] open  {m3} : Aiur.Heap MultiStark.F
[999] open  {m4} : Aiur.Heap MultiStark.F
[1000] open  {m5} : Aiur.Heap MultiStark.F
[1001] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1002] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1003] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1004] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1005] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1006] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1007] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1008] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1009] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1010] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[1011] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[1012] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[1013] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1014] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1015] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1016] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1017] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[1018] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1019] open  {B} : StarkWire.BatchProof
[1020] open  {bv} : Aiur.SourceValue MultiStark.F
[1021] open  {found} : Aiur.SourceValue MultiStark.F
[1022] open  {h'} : Aiur.Heap MultiStark.F
[1023] open  checked : Refine.Aggr.FixedBatch.check s = true
[1024] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1025] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1026] open  rep : Refine.RepBatch h B bv
[1027] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1028] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1029] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1030] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1031] open (local)  a : a ∈ bounds
[1032] open (local)  a : a ∈ budget
[1033] open (local)  a : a ∈ widths
[1034] open (local)  a : a ∈ unseg
[1035] open (local)  a : a ∈ challenges
[1036] open (local)  a : a ∈ messages
[1037] open (local)  a : a ∈ shards
[1038] open (local)  a : a ∈ zero
[1039] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1040] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1041] open  {cb} : ByteArray
[1042] open  key : WireBridge.FixedChild.checkKey kb = true
[1043] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1044] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1045] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1046] open  {pb} : ByteArray
[1047] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1048] open  {dv} : Aiur.SourceValue MultiStark.F
[1049] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1050] open (local)  name : String
[1051] open (local)  a : name ∈ Refine.retainedNames
[1052] open (local)  j : ℕ
[1053] open (local)  a : a ∈ vc
[1054] open (local)  X : StarkWire.U64ListList
[1055] open (local)  a : Refine.RepU64ListList t X found
[1056] open (local)  a : a ∈ bs
[1057] open  {d} : Refine.Aggr.B2M16.Addr64
[1058] open  {key} : Aiur.SourceValue MultiStark.F
[1059] open  {da} : Aiur.SourceValue MultiStark.F
[1060] open  {ad} : Aiur.SourceValue MultiStark.F
[1061] open  {out} : Aiur.SourceValue MultiStark.F
[1062] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[1063] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[1064] open  index : Refine.Canon idx
[1065] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1066] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1067] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1068] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1069] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1070] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1071] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1072] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1073] open (local)  a : kb.size < 2 ^ 40
[1074] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1075] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1076] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1077] open  klen : kb.size < 2 ^ 40
[1078] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1079] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1080] open  {spec} : Aiur.SourceValue MultiStark.F
[1081] open  {binding} : Aiur.SourceValue MultiStark.F
[1082] open  {cert} : Aiur.SourceValue MultiStark.F
[1083] open  ok : Refine.Aggr.FixedBinding.check s = true
[1084] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1085] open (local)  a : a ∈ calls
[1086] open  {od} : Aiur.SourceValue MultiStark.F
[1087] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1088] open (local)  a : a ∈ cl
[1089] open (local)  a : a ∈ cr
[1090] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1091] open  {kind} : Aiur.SourceValue MultiStark.F
[1092] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1093] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1094] open (local)  a : a ∈ external
[1095] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1096] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1097] open  valid : WireBridge.FixedChild.checkKey kb = true
[1098] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1099] open  {hv} : Aiur.SourceValue MultiStark.F
[1100] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1101] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1102] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1103] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1104] open  hh : Refine.RepShardHeaderList h B.headers hv
[1105] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1106] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1107] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1108] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1109] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1110] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1111] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1112] open  {mv} : Aiur.SourceValue MultiStark.F
[1113] open  {nv} : Aiur.SourceValue MultiStark.F
[1114] open  {z} : Aiur.SourceValue MultiStark.F
[1115] open  {l} : Aiur.SourceValue MultiStark.F
[1116] open  {f} : Aiur.SourceValue MultiStark.F
[1117] open  {input} : Aiur.SourceValue MultiStark.F
[1118] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1119] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1120] open  sample : Refine.Lenient.SampleBound 64 calls
[1121] open  hm : Refine.RepBatchMessageList h B.messages mv
[1122] open  hn : Refine.RepOpenedRound h B.pinned nv
[1123] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1124] open  {NA} : ℕ
[1125] open  {NV} : ℕ
[1126] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1127] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1128] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1129] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1130] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[1131] open  {dA} : Cryptix.CertiFRI.P3.Digest
[1132] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1133] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1134] open  hrA : kA.preprocessedCommit = some #[d₀]
[1135] open  hwA : kA.wireOk = true
[1136] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1137] open  hkey : node.1 = vkA
[1138] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1139] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1140] open  hne : dA ≠ d₀
[1141] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[1142] open  {ad} : StarkWire.Digest32Words
[1143] open  {od} : StarkWire.Digest32Words
[1144] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[1145] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1146] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[1147] open  hrV : kV.preprocessedCommit = some #[rootV]
[1148] open  hidxV : ap.verifyIdx = idxV
[1149] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1150] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1151] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[1152] open  {idxA} : ℕ
[1153] open  hrA : kA.preprocessedCommit = some #[rootA]
[1154] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[1155] open  hidxA : ap.aggrIdx = idxA
[1156] open  hkSize : vkA.size < 2 ^ 40
[1157] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1158] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1159] open (local)  a : a = b
[1160] open (local)  a : node.2.2.size < 2 ^ 40
[1161] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1162] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1163] open  hsize : node.2.2.size < 2 ^ 40
[1164] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1165] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1166] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[1167] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[1168] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1169] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1170] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1171] open  {m} : Aiur.Heap MultiStark.F
[1172] open  {n} : Aiur.Heap MultiStark.F
[1173] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1174] open  {v} : Aiur.SourceValue MultiStark.F
[1175] open  {a} : Aiur.Heap MultiStark.F
[1176] open  {b} : Aiur.Heap MultiStark.F
[1177] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1178] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1179] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1180] open  claims : Refine.Aggr.FixedClaims.check s = true
[1181] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1182] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1183] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1184] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1185] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1186] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1187] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1188] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1189] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1190] open  {sys} : Aiur.SourceValue MultiStark.F
[1191] open  {allowed} : Aiur.SourceValue MultiStark.F
[1192] open  {unit} : Aiur.SourceValue MultiStark.F
[1193] open  {mid} : Aiur.Heap MultiStark.F
[1194] open  {child} : Aiur.Heap MultiStark.F
[1195] open  {d} : Aiur.Heap MultiStark.F
[1196] open  {e} : Aiur.Heap MultiStark.F
[1197] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1198] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1199] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1200] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1201] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[1202] open  idx : Refine.Canon ap.aggrIdx
[1203] open  adOk : Refine.Aggr.WordsCanon ad
[1204] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[1205] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1206] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1207] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1208] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1209] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1210] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1211] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1212] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1213] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1214] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1215] open (local)  a : pb.size < 2 ^ 40
[1216] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1217] open  ok : Refine.Aggr.FixedComp.check s = true
[1218] open  steps : Refine.Aggr.FixedComp.Steps s
[1219] open  {c} : StarkWire.SysCircuit
[1220] open  {row} : Array ℕ
[1221] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1222] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1223] open  hw : Refine.StarkVerifier.CircuitWf c
[1224] open  {ctx} : CompressWrapPure.EvalCtx
[1225] open  {lch} : StarkWire.ExtGl
[1226] open  {fch} : StarkWire.ExtGl
[1227] open  {accp} : StarkWire.ExtGl
[1228] open  {naccp} : StarkWire.ExtGl
[1229] open  {alpha} : StarkWire.ExtGl
[1230] open  {inorm} : ℕ
[1231] open  {vm} : Aiur.SourceValue MultiStark.F
[1232] open  {vmn} : Aiur.SourceValue MultiStark.F
[1233] open  {vp} : Aiur.SourceValue MultiStark.F
[1234] open  {vpn} : Aiur.SourceValue MultiStark.F
[1235] open  {vs2} : Aiur.SourceValue MultiStark.F
[1236] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1237] open  {vpub} : Aiur.SourceValue MultiStark.F
[1238] open  {vf} : Aiur.SourceValue MultiStark.F
[1239] open  {vl} : Aiur.SourceValue MultiStark.F
[1240] open  {vt} : Aiur.SourceValue MultiStark.F
[1241] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1242] open  hfch : Refine.ExtOk fch
[1243] open  halpha : Refine.ExtOk alpha
[1244] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1245] open  code : Refine.Aggr.FixedDispatch.check s = true
[1246] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1247] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1248] open (local)  a : a ∈ child
[1249] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1250] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1251] open  sample : Refine.Lenient.SampleBound 64 cs
[1252] open  {blob} : List UInt8
[1253] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1254] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[1255] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1256] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1257] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1258] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1259] open  hfalse : ¬ExtStmt od
[1260] open (local)  kind : Bool
[1261] open (local)  d : StarkWire.Digest32Words
[1262] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1263] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1264] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1265] open  {shape} : ℕ
[1266] open  hlo : 2 ≤ shape
[1267] open  hhi : shape ≤ 9
[1268] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[1269] open  ok : Refine.Aggr.FixedEntry.check s = true
[1270] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1271] open  {base} : ℕ
[1272] open  {ns} : StarkWire.SysNodeList
[1273] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1274] open  ok : Refine.Aggr.FixedEval.check s = true
[1275] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1276] open  i : ℕ
[1277] open  {f} : ℕ
[1278] open  hi : i < StarkWire.sysNodeListLen ns
[1279] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1280] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1281] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1282] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1283] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1284] open  samples : Refine.Lenient.SampleBound 64 cs
[1285] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1286] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1287] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1288] open  {start} : ℕ
[1289] open  {args} : StarkWire.NatList
[1290] open  {gv} : CompressWrapPure.ExtTriple
[1291] open  {vg0} : Aiur.SourceValue MultiStark.F
[1292] open  {vg1} : Aiur.SourceValue MultiStark.F
[1293] open  {vg2} : Aiur.SourceValue MultiStark.F
[1294] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1295] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1296] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1297] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1298] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1299] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1300] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1301] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1302] open  {i} : ℕ
[1303] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1304] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1305] open  hb : base < 2 ^ 32
[1306] open  hi : Refine.Canon i
[1307] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1308] open  {a} : Refine.Aggr.B2M16.Addr64
[1309] open  {expected} : Refine.Aggr.B2M16.Addr64
[1310] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1311] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[1312] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[1313] open  {tl} : StarkWire.U64List
[1314] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1315] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1316] open  {aA} : Refine.Aggr.B2M16.Addr64
[1317] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[1318] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1319] open  {lcount} : ℕ
[1320] open  {k} : ℕ
[1321] open  {inj} : CompressWrapPure.ExtTriple
[1322] open  {bv} : CompressWrapPure.ExtTriple
[1323] open  ok : Refine.Aggr.FixedLogup.check s = true
[1324] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1325] open  hlc : lcount < 2 ^ 16
[1326] open  hk1 : 1 ≤ k
[1327] open  hk : k ≤ 8
[1328] open  hgv : Refine.StarkVerifier.TripOk gv
[1329] open  lks : StarkWire.SysLookupList
[1330] open  {acc} : StarkWire.ExtGl
[1331] open  {j} : ℕ
[1332] open  {g} : ℕ
[1333] open  {rem} : ℕ
[1334] open  {p0} : StarkWire.ExtGl
[1335] open  {p1} : StarkWire.ExtGl
[1336] open  {p2} : StarkWire.ExtGl
[1337] open  {r0} : StarkWire.ExtGl
[1338] open  {r1} : StarkWire.ExtGl
[1339] open  {r2} : StarkWire.ExtGl
[1340] open  hacc : Refine.ExtOk acc
[1341] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1342] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1343] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1344] open  hg : g ≤ j
[1345] open  hr1 : 1 ≤ rem
[1346] open  hrk : rem ≤ k
[1347] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1348] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1349] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1350] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1351] open  hi : i < tbl.circuits.size
[1352] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1353] open  {base} : Aiur.SourceValue MultiStark.F
[1354] open  {zeros} : Aiur.SourceValue MultiStark.F
[1355] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1356] open  {md} : Aiur.SourceValue MultiStark.F
[1357] open  {lookup} : Aiur.SourceValue MultiStark.F
[1358] open  {nlk} : Aiur.SourceValue MultiStark.F
[1359] open  {k} : Aiur.SourceValue MultiStark.F
[1360] open  {mw} : Aiur.SourceValue MultiStark.F
[1361] open  {pw} : Aiur.SourceValue MultiStark.F
[1362] open  {ph} : Aiur.SourceValue MultiStark.F
[1363] open  {s2w} : Aiur.SourceValue MultiStark.F
[1364] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1365] open  atCircuit : C.toL[i]? = some c
[1366] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1367] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1368] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1369] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1370] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1371] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1372] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1373] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1374] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1375] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1376] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1377] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1378] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1379] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1380] open  a : i < StarkWire.sysNodeListLen ns
[1381] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1382] open  {S} : StarkWire.SysKey
[1383] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1384] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1385] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1386] open  {ids} : StarkWire.NatList
[1387] open  {circs} : StarkWire.SysCircuitList
[1388] open  {pis} : StarkWire.OptIdxList
[1389] open  {lds} : StarkWire.NatList
[1390] open  {accs} : StarkWire.ExtGlList
[1391] open  {s1} : StarkWire.OpenedRound
[1392] open  {s2} : StarkWire.OpenedRound
[1393] open  {q} : StarkWire.OpenedRound
[1394] open  {po} : StarkWire.PreprocessedOpt
[1395] open  {zeta} : StarkWire.ExtGl
[1396] open  {vc} : Aiur.SourceValue MultiStark.F
[1397] open  {va} : Aiur.SourceValue MultiStark.F
[1398] open  {v1} : Aiur.SourceValue MultiStark.F
[1399] open  {v2} : Aiur.SourceValue MultiStark.F
[1400] open  {vpo} : Aiur.SourceValue MultiStark.F
[1401] open  {vq} : Aiur.SourceValue MultiStark.F
[1402] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1403] open  {vlch} : Aiur.SourceValue MultiStark.F
[1404] open  {vfch} : Aiur.SourceValue MultiStark.F
[1405] open  {valpha} : Aiur.SourceValue MultiStark.F
[1406] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1407] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1408] open  _hc : Refine.RepNatList h ids vc
[1409] open  _hp : Refine.RepOptIdxList h pis vp
[1410] open  _hl : Refine.RepNatList h lds vl
[1411] open  _ha : Refine.RepExtList h accs va
[1412] open  _h1 : Refine.RepOpenedRound h s1 v1
[1413] open  _h2 : Refine.RepOpenedRound h s2 v2
[1414] open  _hpo : Refine.RepPrepOpt h po vpo
[1415] open  _hq : Refine.RepOpenedRound h q vq
[1416] open  _haccp : Refine.RepExt h accp vaccp
[1417] open  _hlch : Refine.RepExt h lch vlch
[1418] open  _hfch : Refine.RepExt h fch vfch
[1419] open  _halpha : Refine.RepExt h alpha valpha
[1420] open  _hzeta : Refine.RepExt h zeta vzeta
[1421] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1422] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1423] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1424] open  {lk} : Aiur.SourceValue MultiStark.F
[1425] open  {rk} : Aiur.SourceValue MultiStark.F
[1426] open  ok : Refine.Aggr.FixedPair.check s = true
[1427] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1428] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1429] open  {out} : StarkWire.Digest32Words
[1430] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1431] open (local)  a : child = Refine.Aggr.wordsV d
[1432] open (local)  a : Refine.Aggr.WordsCanon d
[1433] open (local)  a : Refine.Aggr.WordsCanon out
[1434] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1435] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[1436] open  vi : Refine.Canon ap.verifyIdx
[1437] open  ai : Refine.Canon ap.aggrIdx
[1438] open  auth : Refine.Aggr.WordsCanon ad
[1439] open  recursive : Bool
[1440] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1441] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[1442] open  hc : c.QueryBound Q
[1443] open  code : Refine.Aggr.FixedParent.check s = true
[1444] open  output : Refine.Aggr.WordsCanon od
[1445] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1446] open (local)  a : shape < 10
[1447] open (local)  a : 10 ≤ shape
[1448] open (local)  a : shape ≤ 12
[1449] open (local)  a : 13 ≤ shape
[1450] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1451] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1452] open  {H} : StarkWire.ShardHeaderList
[1453] open  {P} : StarkWire.OpenedRound
[1454] open  {pv} : Aiur.SourceValue MultiStark.F
[1455] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1456] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1457] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1458] open  hP : Refine.StarkVerifier.RepRound h P pv
[1459] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1460] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1461] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1462] open  {pins} : StarkWire.ExtGlListList
[1463] open  a : Refine.RepNatList h A av
[1464] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1465] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1466] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1467] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1468] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1469] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1470] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1471] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1472] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1473] open  {c} : StarkWire.DigestBytesList
[1474] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1475] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1476] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1477] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1478] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1479] open (local)  a : a ∈ lc
[1480] open (local)  a : a ∈ rc
[1481] open  {vk} : Refine.Aggr.B2M16.Addr64
[1482] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1483] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[1484] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[1485] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1486] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1487] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1488] open  {out} : StarkWire.ByteList
[1489] open  {pb} : StarkWire.ByteList
[1490] open  {pre} : Refine.Range.Preamble
[1491] open  {c} : Aiur.Heap MultiStark.F
[1492] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1493] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1494] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[1495] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1496] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1497] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1498] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1499] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1500] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1501] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[1502] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1503] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[1504] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1505] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1506] open (local)  a : k.size < 2 ^ 40
[1507] open (local)  a : p.size < 2 ^ 40
[1508] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1509] open (local)  {l} : StarkWire.ByteList
[1510] open (local)  {r} : StarkWire.ByteList
[1511] open (local)  {ls} : List StarkWire.ByteList
[1512] open (local)  {rs} : List StarkWire.ByteList
[1513] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[1514] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[1515] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1516] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1517] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1518] open  {bytes} : List StarkWire.ByteList
[1519] open  {xs} : List StarkWire.ByteList
[1520] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1521] open  nc : ¬Refine.Range.Collision64 xs
[1522] open  sub : bytes ⊆ xs
[1523] open (local)  {pb} : StarkWire.ByteList
[1524] open (local)  {pre} : Refine.Range.Preamble
[1525] open (local)  a : pb ∈ xs
[1526] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1527] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1528] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1529] open (local)  {out} : StarkWire.ByteList
[1530] open (local)  {bytes} : List StarkWire.ByteList
[1531] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[1532] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1533] open  {c} : StarkWire.U64List
[1534] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1535] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1536] open  width : StarkWire.u64ListLen c = 18
[1537] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1538] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1539] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1540] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1541] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1542] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1543] open  baseOk : base < 2 ^ 32
[1544] open  canon : Refine.Canon i
[1545] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1546] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1547] open  hit : tbl.circuits[i]? = some row
[1548] open  {zs} : StarkWire.NatList
[1549] open  ok : Refine.Aggr.FixedRoots.check s = true
[1550] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1551] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1552] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1553] open  hacc : Refine.RepExt h acc va
[1554] open  halpha : Refine.RepExt h alpha valpha
[1555] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1556] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1557] open  {st} : CompressWrapPure.ChallengerState
[1558] open  {ip} : Aiur.SourceValue MultiStark.F
[1559] open  {op} : Aiur.SourceValue MultiStark.F
[1560] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1561] open  a : ∀ c ∈ cs', c ∈ cs
[1562] open  a : Refine.Transcript.ChRep h st ip op
[1563] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1564] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1565] open (local)  a : j < k
[1566] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1567] open (local)  a : j ≤ k
[1568] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1569] open  {hd} : StarkWire.ShardHeader
[1570] open  {shard} : ℕ
[1571] open  {q} : StarkWire.ShardProof
[1572] open  {inp} : StarkWire.ByteList
[1573] open  {z0} : StarkWire.ExtGl
[1574] open  {qv} : Aiur.SourceValue MultiStark.F
[1575] open  {iv} : Aiur.SourceValue MultiStark.F
[1576] open  {lv} : Aiur.SourceValue MultiStark.F
[1577] open  {fv} : Aiur.SourceValue MultiStark.F
[1578] open  {zv} : Aiur.SourceValue MultiStark.F
[1579] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1580] open  ood : Refine.Aggr.FixedShard.Ood s S
[1581] open  hSok : Refine.StarkVerifier.SysOk S
[1582] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1583] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1584] open  hHd : Refine.RepShardHeader h hd hv
[1585] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1586] open  hShard : shard < 2 ^ 32
[1587] open  hQ : Refine.RepProof h q qv
[1588] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1589] open  hInp : Refine.RepBytes h inp iv
[1590] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1591] open  hLch : Refine.RepExt h lch lv
[1592] open  hFch : Refine.RepExt h fch fv
[1593] open  hZ0 : Refine.RepExt h z0 zv
[1594] open  hPins : Refine.RepExtListList h pins nv
[1595] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1596] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1597] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1598] open  hb : Refine.StarkVerifier.Bounded cs
[1599] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1600] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1601] open  {acc} : Aiur.SourceValue MultiStark.F
[1602] open  a : calls ⊆ cs
[1603] open  a : Refine.RepShardHeaderList h B.headers hv
[1604] open  a : Refine.RepProofList h B.proofs pv
[1605] open  a : Refine.RepOpenedRound h B.pinned nv
[1606] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1607] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1608] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1609] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1610] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1611] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1612] open  {active} : StarkWire.SysCircuitList
[1613] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1614] open  ha : Refine.RepNatList h ids idv
[1615] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1616] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1617] open  hp : Refine.RepExtListList h pins pv
[1618] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1619] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1620] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1621] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1622] open  {d} : ℕ
[1623] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1624] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1625] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1626] open (local)  a : cs ∈ traces
[1627] open (local)  ⦃a⦄ : StarkWire.ByteList
[1628] open (local)  a : a ∈ bytes
[1629] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1630] open (local)  a : rn ∈ recNodes
[1631] open (local)  a : rn.2.2.size < 2 ^ 40
[1632] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1633] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1634] open (local)  a : cs ∈ sum.traces
[1635] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1636] open (local)  a : lf ∈ sum.leaves
[1637] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1638] open (local)  a : rn ∈ sum.recNodes
[1639] open (local)  ex : StarkWire.Digest32Words
[1640] open (local)  a : ex ∈ sum.externals
[1641] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1642] open  hsome : read n = some step
[1643] open  hne : step.od ≠ od
[1644] open  hnone : read n = none
[1645] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1646] open  vkA : ByteArray
[1647] open  blob : List UInt8
[1648] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1649] open  od : StarkWire.Digest32Words
[1650] open  hread : read n = some step
[1651] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[1652] open  hod : step.od = od
[1653] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[1654] open (local)  a : blob' = blob
[1655] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1656] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[1657] open (local)  a : nL.1 = vkA
[1658] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1659] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[1660] open (local)  a : nR.1 = vkA
[1661] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[1662] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[1663] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1664] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1665] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1666] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[1667] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[1668] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[1669] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1670] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[1671] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1672] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1673] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1674] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1675] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1676] open  {cd} : StarkWire.Digest32Words
[1677] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[1678] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1679] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1680] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[1681] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[1682] open  hs : kA.toPinnedSystem = some sysA
[1683] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1684] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1685] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1686] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1687] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1688] open (local)  a : c ∈ cs
[1689] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1690] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1691] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1692] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1693] open  {P} : Cryptix.CertiFRI.Stark.Profile
[1694] open  {balance} : Bool
[1695] open  {plain} : Bool
[1696] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[1697] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1698] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1699] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1700] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1701] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1702] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1703] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1704] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1705] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1706] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1707] open  a : i < 65536
[1708] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1709] open  a : Refine.RepShardHeader h hd hv
[1710] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1711] open  a : Refine.RepProof h q pv
[1712] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1713] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1714] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1715] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1716] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1717] open  a : Refine.RepExtListList h pins nv
[1718] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1719] open  ok : Refine.Aggr.FixedWeights.check s = true
[1720] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1721] open  count : Refine.Canon tbl.circuits.size
[1722] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1723] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1724] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[1725] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1726] open  {maxDepth} : ℕ
[1727] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1728] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1729] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1730] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1731] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1732] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1733] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1734] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1735] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1736] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1737] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1738] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1739] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1740] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1741] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1742] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1743] open (local)  a : rom.Valid
[1744] open (local)  a : rom.entries.length ≤ rowCap
[1745] open (local)  a : rows.length ≤ rowCap
[1746] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1747] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1748] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1749] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1750] open (local)  a : kv ∈ p.consts
[1751] open (local)  a : kv ∈ p.blobs
[1752] open (local)  a : kv ∈ p.roles
[1753] open (local)  a : kv ∈ p.trees
[1754] open (local)  a : kv ∈ p.advice
[1755] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1756] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[1757] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1758] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1759] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1760] open (local)  {ap} : AggregatePure.AllowedParams
[1761] open (local)  {w} : AggregatePure.ChildProofWitness
[1762] open (local)  {dig} : StarkWire.Digest32Words
[1763] open (local)  a : AggregateSpec.TreeUsesChild t w
[1764] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1765] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1766] open  {blob} : ByteArray
[1767] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1768] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1769] open  {allow} : StarkWire.ByteList
[1770] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1771] open  canonical : CompressWrapSpec.ValidBytes allow
[1772] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1773] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1774] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1775] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1776] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1777] open  {ko} : Cryptix.CertiFRI.P3.Digest
[1778] open  {cp} : ByteArray × ByteArray
[1779] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1780] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1781] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1782] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1783] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1784] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1785] open (local)  a : cb.size < 2 ^ 35
[1786] open (local)  a : n.2.1.size < 2 ^ 35
[1787] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1788] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1789] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1790] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1791] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1792] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1793] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1794] open (local)  a : evalLeaves = []
[1795] open (local)  a : pCtx.hasAxioms = true
[1796] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1797] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1798] open (local)  a : c₀ ∈ block
[1799] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[1800] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1801] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1802] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1803] open (local)  a : seeds = []
[1804] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[1805] open (local)  a : a ∈ seeds
[1806] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1807] open (local)  refClaim : ByteArray
[1808] open (local)  refRoleBytes : ByteArray
[1809] open (local)  refConstBytes : ByteArray
[1810] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1811] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[1812] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1813] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1814] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1815] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.Addr64), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1816] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1817] open  {entryA} : String
[1818] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1819] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1820] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1821] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1822] open  {pkgBytesV} : ByteArray
[1823] open  {srcBytesV} : ByteArray
[1824] open  {pinnedPkgV} : ByteArray
[1825] open  {pinnedVkV} : ByteArray
[1826] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1827] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1828] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1829] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1830] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1831] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1832] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1833] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1834] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1835] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1836] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1837] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1838] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1839] open (local)  {tbl} : List ByteArray
[1840] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1841] open (local)  t : AggregatePure.AggrTreeWitness
[1842] open (local)  a : t.rootStep = w
[1843] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1844] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1845] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1846] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1847] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1848] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1849] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1850] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1851] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1852] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1853] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1854] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1855] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1856] open (local)  tbl : List ByteArray
[1857] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1858] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1859] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1860] open  view : IxVM.Refinement.View
[1861] open  hashedBlobs : List ByteArray
[1862] open  refs : List ByteArray
[1863] open  b₀ : Address
[1864] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1865] open  Dep : Address → Address → Prop
[1866] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1867] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1868] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1869] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1870] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1871] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1872] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1873] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1874] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1875] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1876] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1877] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1878] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1879] open  {ap} : AggregatePure.AllowedParams
[1880] open  {root} : Cryptix.CertiFRI.P3.Digest
[1881] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1882] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[1883] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[1884] open  hr : k.preprocessedCommit = some #[root]
[1885] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1886] open (local)  a : kind = 1
[1887] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1888] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1889] open  {s} : AggregatePure.AggrStepWitness
[1890] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1891] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1892] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1893] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1894] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1895] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1896] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1897] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1898] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1899] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1900] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1901] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1902] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1903] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1904] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1905] open (local)  s : AggregatePure.AggrStepWitness
[1906] open (local)  a : raw m = some s
[1907] open (local)  idxV : ℕ
[1908] open (local)  blob : ByteArray
[1909] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1910] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1911] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[1912] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[1913] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[1914] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[1915] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[1916] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[1917] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1918] open  {entryV} : String
[1919] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[1920] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[1921] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1922] open  {ι} : Type
[1923] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[1924] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[1925] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[1926] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[1927] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[1928] open  {κ} : ℕ → ℕ → ℝ
[1929] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[1930] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[1931] open  {A} : Type
[1932] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1933] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[1934] open  {W} : ι → ℕ
[1935] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[1936] open  hcl : Class A adv root
[1937] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[1938] open  depth : ℕ
[1939] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1940] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[1941] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[1942] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[1943] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1944] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1945] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1946] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1947] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1948] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[1949] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[1950] open (local)  i : Bool
[1951] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[1952] open  {pkgBytesF} : ByteArray
[1953] open  {srcBytesF} : ByteArray
[1954] open  {pinnedPkgF} : ByteArray
[1955] open  {pinnedVkF} : ByteArray
[1956] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[1957] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[1958] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[1959] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1960] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1961] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1962] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[1963] open  hsysO : keyO.toSystem = some sysO
[1964] open  hckO : keyO.check = true
[1965] open  hwO : keyO.wireOk = true
[1966] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[1967] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[1968] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1969] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1970] open (local)  WF : ℕ
[1971] open (local)  WO : ℕ
[1972] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[1973] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[1974] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[1975] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[1976] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[1977] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[1978] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[1979] open (local)  WI : Bool → ℕ
[1980] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[1981] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[1982] open  {vkBytesO} : ByteArray
[1983] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[1984] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[1985] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[1986] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[1987] open  hsrcO : LO.base.source = prepO.environment.source
[1988] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[1989] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[1990] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[1991] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[1992] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[1993] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[1994] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[1995] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[1996] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[1997] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[1998] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[1999] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2000] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2001] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2002] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2003] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2004] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2005] open  vkDigest : Address
[2006] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2007] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2008] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2009] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2010] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2011] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2012] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2013] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2014] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2015] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2016] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2017] open (local)  i : Fin 7
[2018] open (local)  i : Fin (7 + 1)
[2019] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2020] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2021] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2022] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2023] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2024] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2025] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2026] open  {Node} : Type
[2027] open  {NS} : ℕ
[2028] open  hS : setup.QueryBound NS
[2029] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[2030] open  root : K × A → Node
[2031] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2032] open  hcol : Refine.Range.Collision64 xs
[2033] open (local)  a : e₁.fst = e₂.fst
[2034] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2035] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2036] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2037] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2038] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2039] open  hlen : cb.size < 2 ^ 35
[2040] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2041] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2042] open (local)  a : x = vkA
[2043] open (local)  a : x = cb
[2044] open  {leafOd} : StarkWire.Digest32Words
[2045] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2046] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2047] open  hfit : leafNode.2.2.size < 2 ^ 40
[2048] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2049] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2050] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2051] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2052] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2053] open (local)  a : (read m).isSome = true
[2054] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2055] open (local)  {d} : ℕ
[2056] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2057] open (local)  {od} : StarkWire.Digest32Words
[2058] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2059] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2060] open  {bytesV} : ByteArray
[2061] open  {equationsV} : Json
[2062] open  {rootsV} : List String
[2063] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2064] open  {limitsV} : Ix.Kernel.Admission.Limits
[2065] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2066] open  {frV} : IxCC.AiurBackend.Driver.Front
[2067] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2068] open  {envV?} : Option IxCC.Ixon.V3.Env
[2069] open  {rootIdxV} : ℕ
[2070] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2071] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2072] open  {fuelEraseV} : Bool
[2073] open  {fuelEraseMinV} : ℕ
[2074] open  {deadFieldEraseV} : Bool
[2075] open  {constFoldV} : Bool
[2076] open  {partialEvalTargetedV} : Bool
[2077] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2078] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[2079] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2080] open  {manifestRootV} : IxCC.Src.CId
[2081] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2082] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2083] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2084] open  {bindSlopeV} : ℕ
[2085] open  {bindSlackV} : ℕ
[2086] open  {maxDepthV} : ℕ
[2087] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2088] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2089] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2090] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2091] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2092] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2093] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2094] open  hsysA : kA.toPinnedSystem = some sysA
[2095] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2096] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[2097] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[2098] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[2099] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[2100] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[2101] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2102] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2103] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2104] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[2105] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2106] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2107] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[2108] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[2109] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2110] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[2111] open (local)  {fslots} : ℕ
[2112] open (local)  {slots} : ℕ
[2113] open (local)  {width} : ℕ
[2114] open (local)  _hfslots : 32 ≤ fslots
[2115] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2116] open (local)  _hwidth : 32 ≤ width
[2117] open (local)  {W_aux} : Type
[2118] open (local)  [inst] : Fintype W_aux
[2119] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2120] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2121] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2122] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[2123] open (local)  {Q} : ℕ
[2124] open (local)  {NvF} : ℕ
[2125] open (local)  {NvV} : ℕ
[2126] open (local)  {NvA} : ℕ
[2127] open (local)  {NvO} : ℕ
[2128] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2129] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2130] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2131] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2132] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2133] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2134] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2135] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2136] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2137] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2138] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2139] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2140] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2141] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2142] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2143] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2144] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2145] open (local)  m : ℕ
[2146] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2147] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2148] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2149] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2150] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2151] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2152] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[2153] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2154] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2155] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2156] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2157] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2158] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2159] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2160] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2161] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2162] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2163] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2164] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2165] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2166] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2167] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2168] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2169] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2170] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2171] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2172] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2173] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2174] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2175] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2176] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2177] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2178] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2179] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2180] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2181] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2182] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2183] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2184] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2185] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2186] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2187] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2188] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2189] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2190] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2191] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2192] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2193] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2194] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[2195] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2196] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2197] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2198] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2199] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2200] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2201] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2202] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2203] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2204] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2205] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2206] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2207] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2208] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2209] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[2210] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2211] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2212] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2213] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2214] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2215] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2216] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2217] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2218] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2219] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2220] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2221] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2222] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2223] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2224] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2225] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2226] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2227] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2228] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2229] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2230] open  {rA} : Cryptix.CertiFRI.P3.Digest
[2231] open  hkey : kA.preprocessedCommit = some #[rA]
[2232] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2233] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2234] open (local)  a : x = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[2235] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2236] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2237] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2238] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2239] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2240] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2241] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2242] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2243] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2244] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2245] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[2246] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2247] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2248] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2249] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2250] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[2251] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2252] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2253] open  hwO : keyO.key.wireOk = true
[2254] open  hrwO : keyO.randomizerWidth < 65536
[2255] open  hmlO : keyO.minLogDegree < 65536
[2256] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2257] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[2258] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2259] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2260] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[2261] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2262] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2263] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2264] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[2265] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2266] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2267] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[2268] open (local)  a : keyO.toSystem = some sysO
[2269] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2270] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2271] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2272] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2273] open  Vview : IxVM.Refinement.View
[2274] open  seeds : List Address
[2275] open  AxHolds : Address → Address → Prop
[2276] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2277] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2278] open  LiteralClassOf : Address → Address → Prop
[2279] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2280] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2281] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2282] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2283] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2284] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2285] open  shardCount : ℕ → ℕ
[2286] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2287] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2288] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2289] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2290] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[2291] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2292] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2293] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[2294] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2295] open  {rejectInactive} : Bool
[2296] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2297] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2298] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2299] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2300] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2301] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2302] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2303] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2304] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2305] open  {view} : IxVM.Refinement.View
[2306] open  {hashedBlobs} : List ByteArray
[2307] open  {refs} : List ByteArray
[2308] open  {b₀} : Address
[2309] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2310] open  {Dep} : Address → Address → Prop
[2311] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[2312] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2313] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2314] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2315] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2316] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2317] open (local)  i : Fin 0
[2318] open (local)  predKey : ByteArray
[2319] open (local)  hsz : predKey.size < 2 ^ 64
[2320] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2321] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2322] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2323] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2324] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2325] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2326] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2327] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2328] open (local)  cb : Fin (0 + 1) → ByteArray
[2329] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2330] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2331] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2332] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2333] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2334] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2335] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2336] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2337] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2338] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2339] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2340] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2341] open (local)  cb : Fin (7 + 1) → ByteArray
[2342] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2343] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2344] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2345] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2346] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2347] open  {m} : ℕ
[2348] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2349] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2350] open (local)  i : Fin m
[2351] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2352] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2353] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2354] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2355] open (local)  vkDig : Fin (m + 1) → ByteArray
[2356] open (local)  cb : Fin (m + 1) → ByteArray
[2357] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2358] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2359] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2360] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2361] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2362] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2363] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2364] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2365] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2366] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2367] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2368] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2369] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2370] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2371] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2372] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2373] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2374] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2375] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2376] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2377] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2378] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2379] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2380] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2381] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2382] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2383] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2384] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2385] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2386] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2387] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2388] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2389] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2390] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2391] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2392] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2393] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2394] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2395] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2396] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2397] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2398] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2399] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2400] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2401] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2402] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2403] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2404] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2405] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2406] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2407] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2408] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2409] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2410] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2411] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2412] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2413] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2414] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2415] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2416] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2417] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2418] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2419] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2420] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2421] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2422] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2423] open (local)  {Nv} : ℕ
[2424] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2425] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2426] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2427] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2428] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[2429] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2430] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2431] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2432] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2433] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2434] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2435] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2436] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2437] open  {q} : ℕ
[2438] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2439] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2440] open  {δ} : ℝ
[2441] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2442] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[2443] open  {q'} : ℕ
[2444] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2445] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2446] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2447] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2448] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2449] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2450] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2451] open  {budget} : ℕ
[2452] open  {κ} : ℝ
[2453] open  {ε} : ℝ
[2454] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2455] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2456] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2457] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2458] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2459] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2460] open  cost : c.total q ≤ n
[2461] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2462] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2463] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2464] open  loss : δ + ε ≤ κ
[2465] open (local)  a : j ≥ i
[2466] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[2467] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2468] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2469] open (local)  q' : ℕ
[2470] open (local)  δ : ℝ
[2471] open (local)  a : δ < 1
[2472] open  m : ℕ
[2473] open  hm2 : 2 ≤ m
[2474] open  hdvd : m ∣ 2 ^ 32
[2475] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2476] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2477] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2478] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2479] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2480] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2481] open  queries : n ^ 2 ≤ 2 ^ 125
[2482] open  err : δ < 1 / 512
[2483] open (local)  q : ℕ
[2484] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2485] open  V : Type u_1
[2486] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[2487] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2488] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2489] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2490] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2491] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2492] open  fixed : cL.sys.FixedOk
[2493] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[2494] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2495] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2496] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2497] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2498] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2499] open  cap : n ≤ 2 ^ 64
[2500] open  costL : cL.total Q ≤ n
[2501] open  costO : cO.total Q ≤ n
[2502] open  d : Ix.Cert.IxVMBridge.Digest8
[2503] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2504] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2505] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2506] open  queries : n ^ 2 ≤ 2 ^ 127
[2507] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2508] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2509] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2510] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2511] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2512] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2513] open  cap : n ^ 2 ≤ 2 ^ 123
[2514] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2515] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2516] open  queries : n ≤ 2 ^ 61
[2517] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2518] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2519] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2520] open  fixed : c.sys.FixedOk
[2521] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[2522] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2523] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2524] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2525] open  fit : c.Fits budget
[2526] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2527] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2528] open  cost : c.total budget ≤ n
[2529] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2530] open  err : κ < 1 / 512
[2531] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2532] open  cost : c.total Q ≤ n
[2533] open  {tot} : ℝ
[2534] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2535] open  hsys : key.toPinnedSystem = some c.sys
[2536] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2537] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2538] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2539] open  queries : n ≤ 2 ^ 60
[2540] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2541] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2542] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2543] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2544] open  PO : Cryptix.CertiFRI.Stark.Profile
[2545] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[2546] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[2547] open  hwO : kO.wireOk = true
[2548] open  hckO : kO.check = true
[2549] open  hksO : kO.toSystem = some sysO
[2550] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2551] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2552] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2553] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2554] open  hmO : outerProg.Matches prepO
[2555] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2556] open  hfindO : prepO.find? outerProg.entry = some selO
[2557] open  hresO : selO.resolved.name = outerProg.entry
[2558] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2559] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2560] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2561] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2562] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2563] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2564] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2565] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2566] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2567] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2568] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2569] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2570] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2571] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2572] open  hwO : kO.key.wireOk = true
[2573] open  hrwO : kO.randomizerWidth < 65536
[2574] open  hmlO : kO.minLogDegree < 65536
[2575] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2576] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2577] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[2578] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2579] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2580] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2581] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2582] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2583] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2584] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2585] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2586] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2587] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2588] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2589] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2590] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2591] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2592] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2593] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2594] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2595] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2596] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2597] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2598] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2599] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2600] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2601] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2602] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2603] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2604] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2605] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2606] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2607] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2608] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2609] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2610] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2611] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[2612] open  preO : Cryptix.CertiFRI.Stark.Preset
[2613] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[2614] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[2615] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2616] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2617] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2618] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2619] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2620] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2621] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2622] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2623] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2624] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2625] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[2626] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[2627] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2628] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2629] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2630] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2631] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2632] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2633] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2634] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2635] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2636] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2637] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2638] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2639] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2640] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2641] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2642] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2643] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2644] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2645] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2646] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2647] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2648] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2649] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2650] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2651] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2652] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2653] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2654] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2655] open  {extNames} : Fin (m + 1) → String
[2656] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2657] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2658] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2659] open  vkDig : Fin (m + 1) → ByteArray
[2660] open  cb : Fin (m + 1) → ByteArray
[2661] open  hvk0 : (vkDig 0).size = 32
[2662] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2663] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2664] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2665] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2666] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2667] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2668] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2669] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2670] open (local)  i : Fin (m + 1)
[2671] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (AddressV05.blake3Pure (cb i)).hash
[2672] open (local)  a : cb = cb✝ i
[2673] open  {fuels} : Fin k → ℕ
[2674] open  {extNames} : Fin k → String
[2675] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2676] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2677] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2678] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2679] open  vkDig : Fin k → ByteArray
[2680] open  cb : Fin k → ByteArray
[2681] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2682] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2683] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2684] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2685] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2686] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2687] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[2688] open (local)  i : Fin k
[2689] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2690] open (local)  i : Fin 3
[2691] open (local)  i : Fin (3 + 1)
[2692] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2693] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2694] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2695] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2696] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2697] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2698] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2699] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2700] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2701] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2702] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2703] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2704] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2705] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2706] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2707] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2708] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2709] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2710] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2711] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2712] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2713] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2714] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2715] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2716] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2717] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2718] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2719] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2720] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2721] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2722] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2723] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2724] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2725] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2726] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[2727] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2728] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2729] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2730] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2731] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2732] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2733] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2734] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2735] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2736] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2737] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[2738] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[2739] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2740] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[2741] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2742] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2743] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2744] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2745] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2746] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2747] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2748] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2749] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 2335
[2750] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 3
[2751] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 36338859297996800
[2752] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2753] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2754] open (local)  a : rows.length ≤ 2 ^ 39
[2755] open  hsz : key.size < 2 ^ 64
[2756] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2757] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2758] open  key : ByteArray
[2759] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2760] open  hm : Refine.Outer.NarrowCW.Matches prep
[2761] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2762] open  hsrc : LO.base.source = prep.environment.source
[2763] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2764] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2765] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2766] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2767] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2768] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2769] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2770] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2771] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2772] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2773] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2774] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2775] open (local)  i : Fin 8
[2776] open  {predKey} : ByteArray
[2777] open  hsz : predKey.size < 2 ^ 64
[2778] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2779] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2780] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2781] open  hsrc : L.base.source = prep.environment.source
[2782] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2783] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2784] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2785] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2786] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2787] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2788] open  hname : R.name = sel.resolved.name
[2789] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2790] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2791] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2792] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2793] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2794] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2795] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2796] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2797] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2798] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2799] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2800] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2801] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2802] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2803] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2804] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2805] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2806] open  h64 : Refine.Lenient.SampleBound 64 calls
[2807] open  cb₀ : ByteArray
[2808] open  hcb₀ : cb₀.size < 2 ^ 35
[2809] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[2810] open (local)  a : cb = cb₀
[2811] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2812] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2813] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2814] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2815] open  vkDig₀ : ByteArray
[2816] open  hvk32 : vkDig₀.size = 32
[2817] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[2818] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash
[2819] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2820] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2821] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2822] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2823] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2824] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2825] open  {x} : MultiStark.F
[2826] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2827] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2828] open (local)  a : ZMod.val x = 0
[2829] open  {ms} : StarkWire.BatchMessageList
[2830] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2831] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2832] open  {ws} : StarkWire.NatList
[2833] open  {wv} : Aiur.SourceValue MultiStark.F
[2834] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2835] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2836] open  weights : Refine.RepNatList h ws wv
[2837] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2838] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2839] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2840] open  {name} : String
[2841] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2842] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2843] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2844] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[2845] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2846] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2847] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2848] open  {kb'} : ByteArray
[2849] open  {cb'} : ByteArray
[2850] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2851] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[2852] open  {r0} : ℕ
[2853] open  {r1} : ℕ
[2854] open  {r2} : ℕ
[2855] open  {r3} : ℕ
[2856] open  {r4} : ℕ
[2857] open  {r5} : ℕ
[2858] open  {r6} : ℕ
[2859] open  {r7} : ℕ
[2860] open  {s0} : ℕ
[2861] open  {s1} : ℕ
[2862] open  {s2} : ℕ
[2863] open  {s3} : ℕ
[2864] open  {s4} : ℕ
[2865] open  {s5} : ℕ
[2866] open  {s6} : ℕ
[2867] open  {s7} : ℕ
[2868] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2869] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2870] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2871] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2872] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2873] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[2874] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2875] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[2876] open (local)  a : k.toPinnedSystem = some S
[2877] open  {dV} : StarkWire.Digest32Words
[2878] open  {dA} : StarkWire.Digest32Words
[2879] open  {len} : ℕ
[2880] open  {rowsK} : ℕ
[2881] open  {rowsP} : ℕ
[2882] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2883] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2884] open  hkb : kb.size ≤ 8 * rowsK + 7
[2885] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2886] open  hpb : pb.size ≤ 8 * rowsP + 7
[2887] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2888] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2889] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2890] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2891] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
