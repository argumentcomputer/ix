# Claim binder inventory

521 theorems, 44926 binder occurrences.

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
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true` — none
* `Ix.Cert.Aggr.RelativizedQrom.hRoot_of_fixedRootProof` — 101–110
* `Ix.Cert.Aggr.RelativizedQrom.hRoot_zk_of_fixedRootProof` — 101–102, 111, 103–109, 112–113
* `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` — 114–148, 26, 149–161
* `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_sound` — 162–166
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 167–179
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 167–171, 180–186
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 187–189, 167–168, 190–198
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 167–168, 199, 170, 200–201, 181–182, 202–203, 178–179
* `Ix.Cert.Aggr.aggregated_root_sound` — 204–238, 167–168, 239–244
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 245, 8, 246–248, 19, 39–41, 21, 249–250, 24–27, 251, 29, 252–253
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 254, 7, 245, 8, 255–257, 248, 19, 39, 21, 249–250, 24–27, 251, 29, 252, 258
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 259–266, 263–264, 267–270, 267, 271
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 272–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 272–276, 293–294, 279–284, 88, 295–296, 287, 67, 288, 79, 282, 81, 290, 292
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 272–275, 297–299, 293, 300–304, 279–284, 88, 295–296, 287, 67, 288, 79, 282, 81, 290, 292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 163, 305–307, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 163, 308, 306–307, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 163, 309, 306–307, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 163, 310, 306, 311, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 163, 312–320, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 306, 321, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 163, 322–323, 314–320, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 306, 324, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 163, 325, 306, 311, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 287, 67, 288, 79, 282, 81, 289–292
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 326, 298–299, 255, 327–330, 248, 331–333, 6, 334, 67–69, 335, 79, 282, 81, 289–290, 336–337
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 272, 338–341, 259, 326, 298–299, 342–347, 79, 282, 81, 289–292
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 272, 259, 274–276, 326, 298–299, 348–350, 343–344, 351, 79, 282, 81, 289–292
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 352–376, 370–371, 377–380, 367–368, 381–383
* `Ix.Cert.Security.guardedArity_soundness_133` — 384–385, 298–299, 386–391, 248, 6, 79, 282, 81, 290, 337
* `Ix.Cert.Security.guardedField_soundness_133` — 384–385, 298–299, 386–390, 248, 6, 79, 282, 81, 290, 337
* `Ix.Cert.Security.guardedMemo_soundness_133` — 384–385, 298–299, 43–44, 54, 392–395, 386–390, 248, 6, 79, 282, 81, 290, 337
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 384–385, 298–299, 386–391, 248, 6, 79, 282, 81, 290, 337
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 384–385, 298–299, 386–391, 248, 6, 79, 282, 81, 290, 337
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 254, 7, 255–256, 19, 39, 21, 396, 23, 397, 25–27, 398–401
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 245, 8, 246–248, 19, 39–41, 21, 249–250, 24–27, 251, 29, 252, 402
* `Ix.Cert.V7.batch_shard_bounds` — none
* `Ix.Cert.V7.cdhz25_strict_policy_controls` — none
* `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls` — none
* `Ix.Cert.V7.legacy_v7_queries_rejected` — none
* `Ix.Cert.V7.locked_presets_meet_cdhz25_floor` — none
* `Ix.HostAdmission.Checked.no_empty_type` — 403–410, 379–380, 411–413
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 403–408
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 414, 404, 415–417, 407, 418–422, 409, 423, 379–380, 411, 424, 413
* `Ix.Kernel.model_exists` — 425–426, 404, 427–430
* `Ix.Kernel.model_exists_cfg` — 425–426, 404, 427–428, 431, 429, 432
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 433–451, 407, 452–463
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 464, 450, 465–468, 407, 469–473, 443, 474–535, 534, 536, 534, 537, 534, 538–540, 534, 541, 539–540, 542–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 561–562, 564, 566–571
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 464, 450, 465–468, 407, 469–473, 443, 474–478, 572–573, 481–503, 574, 505–535, 534, 536, 534, 537, 534, 538–540, 534, 541, 539–540, 542–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 561–562, 564, 566–571
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 450, 575–590, 443–444, 591, 502, 592, 210, 593–596, 205–207, 211, 597–618, 473, 619–625, 508–517, 225, 626–639, 216, 640–656, 55, 657–672, 522–533, 673–678, 534–535, 534, 536, 534, 537, 534, 538–540, 534, 541, 539–540, 542–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 561–562, 564, 566–571
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 426, 404, 679, 201, 680–690
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 691–695, 590, 696–698, 444, 699–736
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 478, 737, 54, 708–710, 738–741, 718–720, 742–743, 610, 744–750, 748, 751–756, 750, 757–764
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 691–693, 695, 590, 696–698, 444, 699–710, 765, 712–720, 766–767, 723, 768–771, 728–732, 772–774
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 478, 775–787, 785–786, 788–789, 776–787, 785–786, 788–789
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 478, 737, 54, 708–710, 738–739, 775, 741, 718–720, 742–743, 610, 744–747, 766, 790, 723, 791–792, 770–771, 728, 793–799
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 691–693, 695, 590, 696, 800, 436, 605, 449, 708–709, 801–812
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 478, 813, 776–787, 785–786, 788–789, 776–787, 785–786, 788–789
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 814–820, 407, 821–831, 828, 832–835, 374–375, 824–829, 836–842, 374–375, 843, 379–380
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 844, 54, 845, 655–656, 846–847, 210, 848–850, 326, 298, 851, 259, 852–857, 256, 343, 255, 327–328, 858–863, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 55, 844, 54, 845, 655–656, 846–847, 210, 848–850, 326, 298, 851, 259, 852–857, 256, 343, 255, 327–328, 858–861, 868–869, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 450, 870–916, 53, 917–938, 6, 79, 939, 81, 289, 940–945
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 450, 946–947, 870–899, 948–949, 902–916, 53, 917–933, 950–951, 936–938, 6, 79, 939, 81, 289, 940–945
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 740, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 740, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 740, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–865
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 740, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 740, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 740, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 426, 404, 55, 974, 844, 54, 975–976, 655–656, 846–847, 849, 957, 210, 977, 850, 326, 298, 851, 259, 852–854, 978, 961, 256, 343, 255, 327–328, 858, 962–964, 979–980, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973
* `IxVM.Refinement.Endpoint.circuitComposed` — 210, 981–983, 207, 984–985, 211, 986–1003, 242, 1004, 244
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 210, 981–983, 207, 984–985, 211, 986–1003, 242, 1004, 244
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — 210, 981–983, 207, 984–985, 211, 986–1003, 242, 1004, 244
* `Refine.Aggr.ChildObserved.single` — 1005–1007, 737, 1008–1015, 1014, 1016–1020, 1017–1022, 1019, 1023, 1019, 1023–1025, 1014, 1026–1028, 1014, 1029–1031, 1019, 1032–1036, 1017, 1037, 1019–1020, 1038–1043, 1027, 1044, 1038, 1045, 1027, 1046–1048, 1042, 1049, 1027, 1044, 1047, 1050, 1042, 1049, 1027, 1044, 1047, 1051, 1042, 1049, 1027, 1044, 1047, 1052, 1042, 1049, 1027, 1044
* `Refine.Aggr.FixedActive.result` — 1053–1060, 1007, 1061–1065
* `Refine.Aggr.FixedAllowed.entry_blob` — 1066–1081, 1007, 1082–1106
* `Refine.Aggr.FixedBatch.body` — 1053, 1107–1109, 1007, 1110, 1062, 1111–1119, 1118, 1120, 1118, 1121, 1118, 1122, 1118, 1123, 1118, 1124, 1118, 1125, 1118, 1126
* `Refine.Aggr.FixedBatch.calculations` — 1053, 1005, 1107, 1007, 1061–1062, 1127–1128
* `Refine.Aggr.FixedBatch.canonical` — 1005, 1129, 1107, 1130–1133
* `Refine.Aggr.FixedBatch.canonical_size` — 1134, 1107, 1135
* `Refine.Aggr.FixedBatch.entry` — 1053, 1136, 1006, 1129, 1007, 1110, 1062, 1111–1112, 1137, 1012–1015, 1014, 1016–1020, 1017–1022, 1019, 1023, 1019, 1023–1025, 1014, 1026–1028, 1014, 1029–1031, 1019, 1032–1036, 1017, 1037, 1019–1020, 1038–1043, 1027, 1044, 1038, 1045, 1027, 1046–1048, 1042, 1049, 1027, 1044, 1047, 1050, 1042, 1049, 1027, 1044, 1047, 1051, 1042, 1049, 1027, 1044, 1047, 1052, 1042, 1049, 1027, 1044, 1138–1140, 1118, 1141–1143, 1118, 1144
* `Refine.Aggr.FixedBatch.extract` — 1053, 1005, 1145, 54, 1146, 1136, 1147, 1067, 1148–1149, 1007, 1110, 1062, 1150–1154, 1118–1119, 1118, 1120, 1118, 1121, 1118, 1122, 1118, 1123, 1118, 1124, 1118, 1125, 1118, 1126, 1118, 1141, 1138–1140, 1155–1157, 1118, 1144, 1158–1162
* `Refine.Aggr.FixedBatch.pinned` — 1005, 1129, 1107, 1054, 1130–1133, 1163–1166
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 1005, 1054, 1167
* `Refine.Aggr.FixedBinding.bridge` — 1053, 1136, 1147, 1066–1067, 1148, 1006–1007, 1061–1062, 1168–1172, 1154, 1118, 1173
* `Refine.Aggr.FixedBinding.catalog` — 1053, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1171, 1175, 1154, 1118, 1176, 1118, 1177
* `Refine.Aggr.FixedBinding.cross` — 1053, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1171, 1178, 1154, 1118, 1176, 1118, 1177
* `Refine.Aggr.FixedBinding.discharge` — 1053, 1179, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1171, 1180, 1154, 1118, 1176, 1118, 1177
* `Refine.Aggr.FixedBinding.dynamic` — 1053, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1171, 1181, 1154, 1118, 1182, 1118, 1173, 1118, 1173
* `Refine.Aggr.FixedBinding.eval` — 1053, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1171, 1183, 1154, 1118, 1176, 1118, 1177
* `Refine.Aggr.FixedBudget.extract` — 1053, 1005, 1054, 1145, 54, 1146, 1136, 1147, 1067, 1148–1149, 1007, 1110, 1062, 1184–1185, 1163, 1165, 1151–1154, 1118–1119, 1118, 1120, 1118, 1121, 1118, 1122, 1118, 1123, 1118, 1124, 1118, 1125, 1118, 1126, 1118, 1141, 1138–1140, 1186, 1162
* `Refine.Aggr.FixedBudget.result` — 1053, 1005, 1054, 1107, 1007, 1061, 1187, 1062, 1188–1189, 1185, 1163, 1190, 1115, 1191–1193
* `Refine.Aggr.FixedChallenge.transcript` — 1005, 1129, 1054, 1107, 1053, 1194, 1185, 1163, 1131, 1195, 1132, 1191, 1196–1199, 1007, 1061, 1187, 1200–1208, 1192, 1209–1211
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 47–48, 52–53, 50–51, 1212–1217, 45, 1218–1221, 61, 1222–1228
* `Refine.Aggr.FixedChildBridge.of_leaf` — 1005, 1229–1231, 47–48, 1232, 906, 1233–1237, 1162, 1238
* `Refine.Aggr.FixedChildBridge.of_recursive` — 1005, 45, 1229–1231, 47–48, 1239–1240, 1233, 61, 1241–1249
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 47–48, 52–53, 50–51, 1212–1217, 1240, 45, 1230–1231, 1220–1221, 1250–1253
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 384, 1129, 1134, 1254–1257
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 384, 1129, 1134, 1254–1256, 1258
* `Refine.Aggr.FixedClaims.leaf` — 1007, 1259–1260, 1110, 1062, 1261, 1006, 1262, 1053, 54, 1129, 1149, 1263–1268, 1152, 1269–1277
* `Refine.Aggr.FixedClaims.recursive` — 1007, 1259–1260, 1110, 1062, 1261, 1006, 1262, 1053, 1229–1230, 1136, 1147, 1278, 1146, 1279–1280, 1149, 1281–1282, 1263–1264, 1283–1286, 1265–1266, 1287–1288, 1267, 1112, 1268, 1289–1294, 1274, 1295–1302, 1161, 1303–1304
* `Refine.Aggr.FixedComp.result` — 1053, 1305–1306, 1007, 1110, 1062, 1307–1328, 1006, 1329–1332
* `Refine.Aggr.FixedDispatch.leaf` — 1053, 1136, 1146, 1007, 1110, 1062, 54, 1147, 1067, 1148–1149, 1333–1334, 1268, 1152–1153, 1335, 1118, 1336, 1138–1140, 1118, 1144
* `Refine.Aggr.FixedDispatch.recursive` — 1053, 1229–1230, 1136, 1147, 1146, 1149, 1007, 1110, 1062, 1333, 1112, 1268, 1289–1291, 1337–1339, 1161, 1303–1304
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340, 1231, 1062, 1341–1342, 1118, 1182, 1118, 1173
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 1053, 1005, 45, 1229–1231, 1062, 47–48, 1239, 1232, 1240, 906, 1233, 61, 1234, 1241, 1235, 1242–1243, 1236, 1244–1245, 1343–1344, 1247, 1162, 1238, 1248–1249
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 1053, 1231, 1062, 1345–1347, 1118, 1182, 1118, 1173, 1348–1349
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — 1350–1352
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340, 1231, 1353, 1341, 1354–1356
* `Refine.Aggr.FixedEntry.result` — 1053, 1148, 1174, 1006–1007, 1061–1062, 1357–1358, 1118, 1173
* `Refine.Aggr.FixedEval.result` — 1053, 1359–1360, 1312, 1361–1365, 1006–1007, 1110, 1062, 1366–1369
* `Refine.Aggr.FixedExecution.calls` — 1053, 1005, 1129, 1054, 1107, 1062, 1370, 1185, 1163, 1371, 1191, 1154, 1372–1373
* `Refine.Aggr.FixedExecution.extract` — 1053, 1005, 1054, 1145, 54, 1146, 1136, 1147, 1067, 1148–1149, 1007, 1110, 1062, 1370, 1185, 1163, 1165, 1151–1154, 1118–1119, 1118, 1120, 1118, 1121, 1118, 1122, 1118, 1123, 1118, 1124, 1118, 1125, 1118, 1126, 1118, 1141, 1138–1140, 1374–1375, 1162
* `Refine.Aggr.FixedFingerprint.result` — 1053, 1360, 1312, 1361, 1376, 1359, 737, 1377–1381, 1006–1007, 1061–1062, 1382–1385, 1368, 1386–1389
* `Refine.Aggr.FixedInputs.pull` — 1053–1054, 1359, 1390, 1007, 1061, 1149, 1062, 1391–1395
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 1053, 1007, 1110, 1206, 1262, 1006, 1396–1400
* `Refine.Aggr.FixedLimbs.result` — 1053, 1401, 1007, 1061, 1149, 1062, 1402–1403
* `Refine.Aggr.FixedLoader.load_sys_one` — 1136, 1147, 1006–1007, 1110, 1062, 1404–1406, 1335
* `Refine.Aggr.FixedLogup.result` — 1053, 1359, 1376, 737, 1407–1408, 1360, 1312, 1317, 1409–1410, 1378, 1007, 1319–1328, 1411, 1363, 1412, 1329, 1413–1427, 1006, 1110, 1062, 1428–1435
* `Refine.Aggr.FixedLookup.lookup` — 1053–1054, 1359, 1390, 1007, 1061, 1149, 1062, 1436, 1393–1394, 1437
* `Refine.Aggr.FixedMaps.circuit` — 1053, 1007, 1061, 1149, 1062, 1390, 1054, 1438–1440
* `Refine.Aggr.FixedMeta.read` — 1053–1055, 1390, 1307, 1007, 1061–1062, 1149, 1441–1453, 1440, 1454–1464
* `Refine.Aggr.FixedNode.circuit` — 1053–1055, 1390, 1307, 1007, 1061, 1149, 1062, 1465, 1453, 1440
* `Refine.Aggr.FixedNode.reads` — 1053–1054, 1359–1360, 1466–1467, 1390, 1007, 1061, 1149, 1062, 1468–1469
* `Refine.Aggr.FixedOodLoop.result` — 1053–1054, 1470–1482, 1315, 1313–1314, 1317, 1483–1484, 1321, 1327, 1485–1494, 1006–1007, 1110, 1206, 1495–1511
* `Refine.Aggr.FixedPair.pair` — 1053, 1512–1513, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1514–1515, 1154, 1118, 1176, 1118, 1177
* `Refine.Aggr.FixedPair.structural` — 1053, 1512–1513, 1136, 1147, 1066–1067, 1148, 1174, 1006–1007, 1061–1062, 1514, 1516, 1154, 1118, 1176, 1118, 1177
* `Refine.Aggr.FixedPair.wrap` — 1053, 1179, 1136, 1147, 1066–1067, 1148, 1006–1007, 1061–1062, 1517, 1514, 1518, 1118, 1173, 1349, 1519–1521
* `Refine.Aggr.FixedParent.child` — 1053, 1005, 1054, 1229–1230, 1136, 1147, 1146, 1149, 1007, 1061–1062, 1522, 1185, 1163, 1165, 1523, 1289, 1524–1528, 1154, 1372
* `Refine.Aggr.FixedParent.covered_miss_le` — 187, 1529, 26, 1530
* `Refine.Aggr.FixedParent.extract` — 1053, 1005, 1054, 1230–1231, 1007, 1061–1062, 1006, 1531, 1522, 1185, 1163, 1165, 1526, 1532–1533, 1154, 1372, 1118, 1173, 1534–1537
* `Refine.Aggr.FixedParent.of_replay` — 1053, 1005, 1054, 1230–1231, 1007, 1061, 1006, 1062, 1538–1539, 1118, 1173, 1534–1537
* `Refine.Aggr.FixedPinLoop.result` — 1053, 1055–1056, 1540–1541, 1187, 1542, 1006–1007, 1061–1062, 1543–1548
* `Refine.Aggr.FixedPinRows.result` — 1053–1056, 1549, 1057, 1550, 1058, 1201, 1007, 1061–1062, 1551–1554
* `Refine.Aggr.FixedPolicy.extract` — 1053, 1005, 1054, 1145, 54, 1146, 1136, 1147, 1067, 1148–1149, 1007, 1110, 1062, 1555, 1185, 1163, 1165, 1151–1154, 1118–1119, 1118, 1120, 1118, 1121, 1118, 1122, 1118, 1123, 1118, 1124, 1118, 1125, 1118, 1126, 1118, 1141, 1138–1140, 1156, 1556, 1162
* `Refine.Aggr.FixedPolicy.tableFacts` — 1053–1054, 1062, 1107, 1007, 1061, 1005, 1557, 1112, 1130, 1163, 1558, 1127
* `Refine.Aggr.FixedPolicy.widths` — 1053–1054, 1062, 1107, 1007, 1061, 1559, 1115, 1127, 1560
* `Refine.Aggr.FixedPrep.merkle` — 1053, 1007, 1061, 1262, 1062, 1561–1563
* `Refine.Aggr.FixedPrep.result` — 1053, 1007, 1061, 1262, 1062, 1561–1563
* `Refine.Aggr.FixedRangeEntry.child` — 1053, 1229–1230, 1007, 1061, 1006, 1062, 1136, 1147, 1146, 1564, 1289–1291, 1565, 1338–1339, 1118, 1173, 1161, 1303–1304
* `Refine.Aggr.FixedRangeEntry.join` — 1053, 1229–1230, 1007, 1061, 1006, 1174, 1062, 1136, 1147, 1564, 1289–1291, 1566, 1338–1339, 1118, 1567, 1118, 1568, 1118, 1173, 1161, 1303–1304, 1118, 1173, 1161, 1303–1304, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173
* `Refine.Aggr.FixedRangeEntry.leaf` — 1053, 1007, 1061, 1006, 1174, 1062, 1569, 1397, 1136, 1147, 1564, 1570–1572, 1338, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173
* `Refine.Aggr.FixedRangeEntry.output` — 1053, 1007, 1061, 1006, 1174, 1062, 1564, 1573, 1154
* `Refine.Aggr.FixedRangeEntry.root` — 1053, 1229–1230, 1007, 1061, 1006, 1174, 1062, 1397, 1136, 1147, 1564, 1570, 1523, 1289–1291, 1574, 1338–1339, 1118, 1567, 1118, 1173, 1161, 1303–1304, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173, 1118, 1173
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 187, 1529, 26, 1530
* `Refine.Aggr.FixedRangeExecution.extract` — 1053, 1005, 1054, 1230–1231, 1007, 1061, 1006, 1062, 1575, 1538, 1372, 1118, 1173, 1534–1537
* `Refine.Aggr.FixedRangeExecution.of_replay` — 1053, 1005, 1054, 1230–1231, 1007, 1061, 1006, 1062, 1575, 1538–1539, 1118, 1173, 1534–1537
* `Refine.Aggr.FixedRangeLeaf.verify` — 1053, 1005, 1054, 1062, 1061, 1576–1578, 1264, 1579, 1187, 1200, 1542, 1202–1205, 1580–1581, 1185, 1163, 1582–1589, 1154, 1372, 1590–1592, 1118, 1173, 1118, 1173
* `Refine.Aggr.FixedRangeTree.join` — 1005, 1054, 1229–1231, 1593–1596, 1594–1604
* `Refine.Aggr.FixedRangeTree.leaf` — 1005, 1054, 1229–1231, 1605
* `Refine.Aggr.FixedRangeTree.reconstruct` — 1005, 1054, 1229–1230, 1576, 1606–1615, 1590–1591
* `Refine.Aggr.FixedRangeTree.result` — 1005, 1054, 1229–1231, 1185, 1163, 1131, 1165, 1616, 1594–1596, 1617–1620, 1247, 1162
* `Refine.Aggr.FixedRecursive.extract_lenient` — 1053, 1136, 1147, 1278, 1146, 1006, 1404, 1007, 1281, 1110, 1285–1286, 1621, 1112, 1405, 1292, 1622, 1300–1301, 1623–1624, 1012–1015, 1014, 1016–1020, 1017–1022, 1019, 1023, 1019, 1023–1025, 1014, 1026–1028, 1014, 1029–1031, 1019, 1032–1036, 1017, 1037, 1019–1020, 1038–1043, 1027, 1044, 1038, 1045, 1027, 1046–1048, 1042, 1049, 1027, 1044, 1047, 1050, 1042, 1049, 1027, 1044, 1047, 1051, 1042, 1049, 1027, 1044, 1047, 1052, 1042, 1049, 1027, 1044
* `Refine.Aggr.FixedRecursive.extract_pinned` — 1053, 1136, 1147, 1278, 1146, 1006, 1404, 1007, 1281, 1110, 1285–1286, 1621, 1112, 1405, 1292, 1622, 1300–1302, 1623–1624, 1304, 1161, 1303
* `Refine.Aggr.FixedRecursive.result` — 1053, 1136, 1147, 1278, 1146, 1006–1007, 1281, 1110, 1285–1286, 1621, 1229–1230, 1112, 1289, 1292, 1622, 1300–1302, 1623–1627, 1161, 1303–1304
* `Refine.Aggr.FixedRomPull.result` — 1053–1054, 1359, 1390, 1007, 1061, 1149, 1062, 1628–1633
* `Refine.Aggr.FixedRoots.facts` — 1053–1054, 1390, 1055, 1307–1308, 1634, 1453, 1635
* `Refine.Aggr.FixedRoots.result` — 1053, 1359, 1376, 737, 1360, 1636, 1312, 1361, 1418, 1317, 1485, 1493, 1006–1007, 1061–1062, 1637–1638, 1412, 1639–1642, 1368, 1643
* `Refine.Aggr.FixedSamples.bound` — 1062, 1644–1647, 1006–1007, 1110, 1648–1651
* `Refine.Aggr.FixedSamples.covered_failure_le` — 187, 1529, 26, 1530
* `Refine.Aggr.FixedSamples.failure` — 1062, 1652, 1140, 1653–1654, 1140, 1655
* `Refine.Aggr.FixedSamples.twoRejected` — 1220, 1062, 1656, 1652
* `Refine.Aggr.FixedShard.result` — 737, 1053–1054, 1470, 1657–1660, 1313–1314, 1661, 1550, 1187, 1662–1666, 1201, 1006–1007, 1110, 1062, 1667–1687
* `Refine.Aggr.FixedShardLoop.shards` — 1053, 1005, 1129, 1107, 1062, 1688, 1371, 1373, 1007, 1061, 1187, 1542, 1201, 1205, 1202–1204, 1689, 1149, 1206, 1690–1699
* `Refine.Aggr.FixedSplit.result` — 1053–1055, 1700, 1474, 1056, 1550, 1007, 1061, 1059–1060, 1542, 1665, 1200, 1062, 1701–1707
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 1053, 1005, 45, 1054, 1240, 906, 1340, 1708
* `Refine.Aggr.FixedTraversal.extract_range` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340–1341, 1709–1711, 1231, 1712–1714, 1247, 1715–1720
* `Refine.Aggr.FixedTraversal.extract_tree` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340–1341, 1709–1711, 1231, 1721, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1729–1731
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1732
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 1053, 1005, 1054, 1240, 1733–1737
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1729, 1738–1741, 1118, 1173, 1742, 1590–1591, 1594–1596, 1594–1596, 1743–1748
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340–1341, 1709–1710, 1231, 1749–1750, 1713–1714, 1247, 1162, 1751, 1717–1720
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1729, 1738–1740, 1752–1754, 1118, 1173, 1742
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 1005, 47–48, 906, 1231, 1221, 1226
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340–1341, 1709–1711, 1576, 1755–1756
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1729, 1738, 1757–1758
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1729, 1738, 1759
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 45, 47–48, 1240, 1230–1231, 1221, 1760
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 45, 47–48, 1240, 906, 1761, 1230–1231, 1221, 1762
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 1053, 1005, 45, 1054, 1240, 1340, 1709–1711, 1231, 1729, 1738, 1763
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 1053, 1005, 45, 1054, 47–48, 1239, 1232, 1240, 906, 1340–1341, 1709–1710, 1764–1766, 1247
* `Refine.Aggr.FixedVerifiedNode.extract` — 1767, 1005, 1054, 54, 47–48, 52–53, 50–51, 1212–1217, 1220, 45, 1711, 1768–1771, 1575, 1522, 1185, 1163, 1165, 1772–1773, 674, 1774, 676–678, 1775–1777, 244, 1778–1779, 1118, 1173, 1534–1537
* `Refine.Aggr.FixedVerifier.acceptance` — 1053, 1005, 1129, 1054, 1107, 1062, 1007, 1061, 1370, 1185, 1163, 1165, 1371, 1191, 1154, 1127, 1780, 1372–1373, 1162
* `Refine.Aggr.FixedVerifier.extract` — 1053, 1005, 1054, 1145, 54, 1146, 1136, 1147, 1067, 1148–1149, 1007, 1110, 1062, 1522, 1185, 1163, 1165, 1151–1154, 1118–1119, 1118, 1120, 1118, 1121, 1118, 1122, 1118, 1123, 1118, 1124, 1118, 1125, 1118, 1126, 1118, 1141, 1138–1140, 1374, 1162
* `Refine.Aggr.FixedVerifier.gates` — 1053, 1005, 1054, 1145, 54, 1146, 1136, 1147, 1067, 1148–1149, 1007, 1110, 1062, 1522, 1185, 1163, 1165, 1151–1154, 1339, 1781, 299, 1782–1784, 1162, 1785
* `Refine.Aggr.FixedVerifier.ood` — 1053–1054, 1470, 1786, 1474–1482, 1315, 1313–1314, 1317, 1483–1484, 1321, 1327, 1485–1494, 1006–1007, 1110, 1206, 1495–1511
* `Refine.Aggr.FixedVerifier.output` — 1005, 1129, 1107, 54, 1621, 1149, 1371, 1787–1790
* `Refine.Aggr.FixedVerifier.shards` — 1053, 1005, 1129, 1054, 1107, 1062, 1007, 1061, 1791–1792, 1185, 1163, 1371, 1191, 1154, 1372, 1127, 1793, 1657, 1390, 1659, 1550, 1187, 1542, 1663, 1666, 1664–1665, 1201, 1006–1007, 1061, 1206, 1794, 1690, 1795–1805, 1553, 1806
* `Refine.Aggr.FixedWeights.weights` — 1053–1054, 1062, 1007, 1110, 1149, 1807–1811
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1819–1820, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1819–1820, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1819–1820, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 464, 426, 404, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1821–1822, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1819–1820, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973, 944–945
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1819–1820, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973, 944–945
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1819–1820, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973, 944–945
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 464, 426, 404, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 327–328, 858–861, 1821–1822, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973, 944–945
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` — 464, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 912, 1824–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 47–48, 1240, 906, 1711, 1230, 1843, 1710, 43–44, 1233, 1844–1852
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 47–48, 1240, 906, 1711, 1853, 1710, 43–44, 1854–1856, 1847–1852
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 47–48, 1240, 906, 1857, 1711, 1853, 1710, 43–44, 1858–1859, 1856, 1860
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 47–48, 1240, 906, 1711, 1220, 1710, 1861–1867, 1233, 1868, 1844, 1869–1873, 1870–1872, 1874, 1848–1852, 1848–1852, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922–1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922–1934, 74–77, 1935, 1942, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 464, 450, 167–168, 1943, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922–1926, 1929, 1944, 1930–1933, 1247, 1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1929, 1944, 1930–1933, 1247, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 464, 450, 167–168, 1943, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922–1926, 1929, 1944, 1930–1933, 1247, 1934, 74–77, 1935, 1942, 79–91, 88–90, 1937, 1929, 1944, 1930–1933, 1247, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 464, 450, 167–168, 1945, 170, 1946, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 1923–1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 464, 450, 1947–1953, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 1923–1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 464, 450, 1947–1953, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1923–1934, 74–77, 1935, 1942, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 464, 450, 1947–1953, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 1923–1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 464, 426, 404, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922–1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875, 1954, 544, 551–554, 379–380, 556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379–380, 556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379–380, 556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 464, 426, 404, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922–1934, 74–77, 1935, 1942, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875, 1954, 544, 551–554, 379–380, 556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379–380, 556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379–380, 556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922–1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922–1934, 74–77, 1935, 1942, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 1934, 74–77, 1935–1936, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 464, 450, 167–168, 1945, 170, 1946, 49, 45, 47, 50, 52, 61–63, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922, 71–77, 1955, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1945, 67–70, 67–69, 1922, 71–77, 1961, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 464, 450, 189, 167–168, 1962, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922, 71–77, 1961, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 189, 167–168, 67–70, 67–69, 1922, 71–77, 1961, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 464, 450, 167–168, 1963, 170, 1964, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922, 71–77, 1961, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1963, 67–70, 67–69, 1922, 71–77, 1961, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 464, 450, 1947–1953, 49, 45, 47, 50, 52, 61–63, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922, 71–77, 1955, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 1947–1953, 67–70, 67–69, 1922, 71–77, 1961, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 464, 450, 167–168, 1945, 170, 1946, 45, 47, 50, 52, 61–63, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922, 96, 72–77, 1965, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1945, 67–70, 67–69, 1922, 96, 72–77, 1966, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 464, 450, 189, 167–168, 1962, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922, 96, 72–77, 1966, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 189, 167–168, 67–70, 67–69, 1922, 96, 72–77, 1966, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 464, 450, 167–168, 1963, 170, 1964, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922, 96, 72–77, 1966, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1963, 67–70, 67–69, 1922, 96, 72–77, 1966, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 464, 450, 1947–1953, 45, 47, 50, 52, 61–63, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922, 96, 72–77, 1965, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 1947–1953, 67–70, 67–69, 1922, 96, 72–77, 1966, 79–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 1711, 1967, 1230, 1254, 1968–1974
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 54, 1711, 1975
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 54, 1711, 47–48, 52–53, 50–51, 1212–1217, 1220, 45, 1768–1770, 1976
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 54, 1711, 43–44, 1230–1231, 1977–1982
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 54, 1711, 47–48, 52–53, 50–51, 1212–1217, 1220, 45, 43–44, 1768–1770, 1983–1985, 1976, 1986–1988, 1982
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 54, 47–48, 52–53, 50–51, 1212–1215, 45, 43–44, 1989–1990, 1768–1770, 1983–1985, 1991–1992, 1992–1994, 1986–1988, 1982, 1995–1996, 87, 1997–1998, 1848–1852
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1230–1231, 1977
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 47–48, 1240, 906, 1230–1231, 43–44, 1999, 1220, 2000, 1710, 2001–2004, 1848–1852
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 47, 1240, 43–44, 450, 55, 2005–2006, 911, 914, 957, 912, 2007–2008, 906, 46, 48, 53, 1910–1913, 2009, 1958, 66, 64, 1917, 1959–1960, 575, 2010–2020, 26, 2021–2026, 88–90, 1937, 88–89, 92–93
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 43–44, 54, 1711, 1230–1231, 1977
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 43–44, 54, 1711, 2027, 47–48, 2028–2034, 1220, 2035–2039
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 43–44, 54, 1711, 2027, 47–48, 2028, 2035–2036
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 464, 450, 167–168, 1963, 170, 1964, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 6, 71–77, 2056, 79, 2057, 81, 2058–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 464, 450, 189, 167–168, 1962, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 6, 96, 72–77, 2069, 79, 2057, 81, 2058–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1963, 170, 1964, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 6, 71–77, 2056, 79, 2057, 81, 2058, 2060–2061, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 464, 450, 189, 167–168, 1962, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 6, 96, 72–77, 2069, 79, 2057, 81, 2058, 2060–2061, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1963, 170, 1964, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 6, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–77, 2056, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 464, 450, 189, 167–168, 1962, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 6, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–77, 2069, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 464, 450, 2093, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 6, 2094–2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 71–77, 2056, 79, 2057, 81, 2058, 2060–2061, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 464, 450, 2093, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 6, 2094–2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 96, 72–77, 2069, 79, 2057, 81, 2058, 2060–2061, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 464, 450, 2093, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 2103–2104, 2094–2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2105–2106, 71–77, 2056, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 464, 450, 2093, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2103–2104, 2094–2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2099, 674, 2100, 676–678, 2101–2102, 2105–2106, 96, 72–77, 2069, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 575, 2019, 125, 2011, 2114–2116, 2020, 26, 2021, 2117
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 187, 1529, 26, 1530
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 187, 1529, 26, 1530
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 187, 1529, 26, 1530
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1220, 1607, 2118–2120
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 1053, 1005, 45, 1054, 47–48, 53, 1239, 1232, 1240, 906, 1340, 450, 1341, 55, 2005–2006, 911, 914, 957, 912, 2007–2008, 1910–1913, 2009, 1958, 66, 1917, 1959, 2121, 1709–1711, 1231, 1721, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122–2123, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 1053, 1005, 45, 1054, 47–48, 53, 1239, 1232, 1240, 906, 1340, 450, 1341, 55, 2005–2006, 911, 914, 957, 912, 2007–2008, 1910–1913, 2009, 1958, 66, 1917, 1959, 2121, 1862, 1866, 2124, 1129, 2125–2127, 1709–1710, 1231, 2128, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122–2123, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 2129–2130
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 1005, 47–48, 53, 906, 450, 55, 2005–2006, 911, 914, 957, 912, 2007–2008, 1910–1913, 2009, 1958, 66, 1234, 1917, 1959, 2121, 2131–2135, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875, 2136, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1899, 2137, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 2138, 1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 2138, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 1053, 1005, 45, 1054, 47–48, 52–53, 50–51, 1212–1215, 1239, 1232, 1240, 906, 1340, 1989–1990, 1341, 62–63, 2139, 1991–1992, 2140, 1992, 2141–2145, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 1005, 1129, 1134, 54, 1781, 299, 1782–1783, 1130, 2146, 1787, 1784–1785
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 946, 870–893, 895–898, 948–949, 899, 2185–2190, 2047–2048, 2191–2192, 2073–2079, 2193–2195, 167–168, 1945, 170, 2196–2227
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2185–2190, 2193, 167–168, 1945, 170, 2196–2226, 2228
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2185–2190, 2193, 189, 167–168, 1962, 2197–2226, 2229
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2185–2190, 2193, 167–168, 1963, 170, 2230, 2197–2226, 2231
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2185–2190, 2193, 2197–2214, 2232, 2215, 2233, 2217–2223, 2234, 2225–2226, 2235–2236
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2186, 2189, 2237–2240, 2073–2074, 2241, 2076–2078, 2242–2245, 2197–2201, 2246, 2203–2205, 2247–2249, 2209–2210, 2212, 2250–2252, 2220, 2253–2256
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2187, 2186, 2190, 2189, 2237–2240, 2073–2074, 2241, 2076–2078, 2242–2245, 167–168, 1945, 170, 2196–2201, 2257, 2203–2205, 2258–2260, 2209–2210, 2213, 2212, 2250, 2261–2263, 2221, 2220, 2253, 2264–2267
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2187, 2186, 2190, 2189, 2237–2240, 2073–2074, 2241, 2076–2078, 2242–2245, 189, 167–168, 1962, 2197–2201, 2257, 2203–2205, 2258–2260, 2209–2210, 2213, 2212, 2250, 2261–2263, 2221, 2220, 2253, 2264–2266, 2268
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2187, 2186, 2190, 2189, 2237–2240, 2073–2074, 2241, 2076–2078, 2242–2245, 167–168, 1963, 170, 2230, 2197–2201, 2257, 2203–2205, 2258–2260, 2209–2210, 2213, 2212, 2250, 2261–2263, 2221, 2220, 2253, 2264–2266, 2269
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2187, 2186, 2190, 2189, 2047–2048, 2191–2192, 2073–2079, 2193–2195, 2197–2201, 2257, 2203–2205, 2270–2272, 2209–2210, 2213, 2212, 2214, 2232, 2273–2275, 2221, 2220, 2222, 2276–2280
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 464, 450, 947, 2147–2164, 2281–2282, 2167–2173, 2283–2284, 911, 914, 2285, 912, 2286, 915–916, 53, 917–921, 2287–2288, 925–927, 929–930, 2289–2293, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2187, 2186, 2190, 2189, 2047–2048, 2191–2192, 2073–2079, 2193–2195, 2197–2201, 2257, 2203–2205, 2270–2272, 2209–2210, 2213, 2212, 2214, 2232, 2273–2275, 2221, 2220, 2222, 2276–2280
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2186, 2189, 2197–2201, 2294, 2203–2205, 2295–2297, 2209–2210, 2212, 2232, 2298, 2220, 2299–2301
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2186, 2189, 2047–2048, 2191–2192, 2073–2079, 2193–2195, 2197–2201, 2302, 2203–2205, 2303–2305, 2209–2210, 2214, 2212, 2306–2307, 2222, 2220, 2308–2311
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 464, 426, 404, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 847, 849, 957, 210, 958, 850, 326, 298, 851, 259, 852–854, 2312, 961, 256, 343, 255, 2313, 858, 962–964, 2314–2315, 6, 79, 282, 81, 290, 865
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 1861–1862, 47–48, 1240, 906, 1863–1866, 1710, 1220, 2316–2318, 1129, 2126, 2319–2320, 1848–1852, 1848–1852, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 2321, 2130
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 47–48, 1240, 906, 1230–1231, 1977, 2322–2323
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 43–44, 47, 52, 50, 1240, 2324, 1984–1985, 1711, 2325–2327
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 450, 272, 338–339, 2045, 341, 2046–2055, 43–44, 47, 1240, 55, 2005–2006, 911, 914, 957, 912, 2007–2008, 906, 46, 48, 53, 1910–1913, 2009, 1958, 66, 64, 1917, 1959–1960, 2328–2330, 77, 2331, 79, 282, 81, 2059, 290, 2332, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 450, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 43–44, 47, 1240, 55, 2005–2006, 911, 914, 957, 912, 2007–2008, 906, 46, 48, 53, 1910–1913, 2009, 1958, 66, 64, 1917, 1959–1960, 2328–2330, 77, 2331, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 163, 2345, 306–307, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 1934, 74–77, 2346, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94, 287, 67, 288, 79, 282, 81, 289–292, 1934, 74–77, 2346, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2348–2349, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 163, 2350, 306, 2351–2353, 307, 2354–2357, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 163, 2345, 306, 2351–2353, 307, 2354–2356, 2358, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 464, 450, 2359–2360, 1949–1951, 2361, 1953, 2362–2375, 168, 272, 338–339, 2045, 341, 2046–2055, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1923–1927, 2376, 1929–1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927, 2376, 1929–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 272, 338–339, 2045, 341, 2046–2055, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 338–339, 2045, 341, 2046–2055, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1945, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 338–339, 2045, 341, 2046–2055, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 338–339, 2045, 341, 2046–2055, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 1947–1953, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 272, 338–339, 2045, 341, 2046–2055, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 96, 72–77, 1966, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 338–339, 2045, 341, 2046–2055, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1945, 96, 72–77, 1966, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 338–339, 2045, 341, 2046–2055, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 96, 72–77, 1966, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 338–339, 2045, 341, 2046–2055, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 1947–1953, 96, 72–77, 1966, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 464, 450, 167–168, 272, 338–339, 2045, 341, 2046–2055, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922–1934, 74–77, 1935–1936, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 338–339, 2045, 341, 2046–2055, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922–1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1923–1934, 74–77, 1935, 1942, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 71–77, 1961, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 71–77, 1961, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 96, 72–77, 1966, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 96, 72–77, 1966, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–77, 1961, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1945, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–77, 1961, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 1940–1941, 6, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–77, 1961, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 1947–1953, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–77, 1961, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–77, 1966, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 167–168, 1945, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–77, 1966, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–77, 1966, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 464, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 1947–1953, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–77, 1966, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 464, 450, 167–168, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1921, 6, 67–70, 67–69, 1922–1934, 74–77, 1935–1936, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 67–70, 67–69, 1922–1934, 74–77, 1935, 1942, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 338–341, 2070, 2046–2048, 2072–2079, 2377, 2051, 2378–2380, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 338–341, 2070, 2046–2048, 2072, 2381, 2377, 2051, 2378–2380, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1782, 2382, 272, 338–339, 2383, 341, 2070, 2046–2048, 2192, 2073–2079, 2377, 2051, 2384, 2379–2380, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 2070, 274–276, 2046–2048, 2192, 2385–2387, 2377, 2051, 2388, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 2070, 274–275, 2071, 2047–2048, 2072, 2381, 2080–2082, 2051, 2083–2084, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 2070, 274–275, 2071, 2047–2048, 2192, 2073–2079, 2086, 2081–2082, 2051, 2083–2084, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 272, 2070, 274–275, 2071, 2047–2048, 2192, 2385, 2086, 2081–2082, 2051, 2083–2084, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1934, 74–77, 1935, 1942, 79, 2088, 81, 2089, 2064, 2090–2091, 2067, 2092, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 338–339, 2045, 341, 2046–2055, 167–168, 1945, 170, 1946, 49, 57, 2389, 71–73, 2328–2330, 77, 2390, 79, 282, 81, 2059, 290, 2332, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 338–339, 2045, 341, 2046–2055, 2391–2397, 49, 57, 2389, 71–73, 2328–2330, 77, 2390, 79, 282, 81, 2059, 290, 2332, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 464, 450, 272, 338–339, 2045, 341, 2046–2055, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 48, 53, 1914–1916, 66, 1918, 1940–1941, 49, 2398, 2389, 71–73, 2328–2330, 77, 2390, 79, 282, 81, 2059, 290, 2332, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 338–339, 2045, 341, 2046–2055, 167–168, 1945, 170, 1946, 2399, 96, 72–73, 2328–2330, 77, 2390, 79, 282, 81, 2059, 290, 2332, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 338–339, 2045, 341, 2046–2055, 2391–2397, 2399, 96, 72–73, 2328–2330, 77, 2390, 79, 282, 81, 2059, 290, 2332, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 464, 450, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 48, 53, 1914–1916, 66, 1918, 1940–1941, 49, 2398, 2389, 71–73, 2328–2330, 77, 2400, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 464, 450, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 47, 2399, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 48, 53, 1914–1916, 66, 1918, 1940–1941, 96, 72–73, 2328–2330, 77, 2400, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 167–168, 1945, 170, 1946, 49, 57, 2389, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–73, 2328–2330, 77, 2400, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 2391–2397, 49, 57, 2389, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 71–73, 2328–2330, 77, 2400, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 167–168, 1945, 170, 1946, 2399, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–73, 2328–2330, 77, 2400, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 272, 2070, 274–275, 2071, 2047–2048, 2085, 2050, 2086, 2081–2082, 2051, 2083–2084, 2391–2397, 2399, 279–284, 88, 2087, 296, 287, 67, 288, 79, 282, 81, 290, 292, 96, 72–73, 2328–2330, 77, 2400, 79, 282, 81, 290, 292, 2333, 87–88, 2334, 90, 2335, 88, 2334, 92–93, 2335, 88, 2334, 2336
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 167–168, 1945, 170, 1946, 49, 57, 2389, 2401–2404, 2404–2407, 2404–2406, 2408, 71–73, 2409–2411, 77, 2412, 79, 282, 81, 2059, 290, 2332, 292, 2413–2416, 87–88, 2417, 90, 2418, 88, 2417, 92–93, 2418, 88, 2417, 2419–2420
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 167–168, 1963, 170, 1964, 49, 57, 2389, 2401–2404, 2404–2407, 2404–2406, 2408, 71–73, 2409–2411, 77, 2412, 79, 282, 81, 2059, 290, 2332, 292, 2413–2416, 87–88, 2417, 90, 2418, 88, 2417, 92–93, 2418, 88, 2417, 2419–2420
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 2391–2397, 49, 57, 2389, 2401–2404, 2404–2407, 2404–2406, 2408, 71–73, 2409–2411, 77, 2412, 79, 282, 81, 2059, 290, 2332, 292, 2413–2416, 87–88, 2417, 90, 2418, 88, 2417, 92–93, 2418, 88, 2417, 2419–2420
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 167–168, 1945, 170, 1946, 2399, 2401–2404, 2404–2407, 2404–2406, 2408, 96, 72–73, 2409–2411, 77, 2412, 79, 282, 81, 2059, 290, 2332, 292, 2413–2416, 87–88, 2417, 90, 2418, 88, 2417, 92–93, 2418, 88, 2417, 2419–2420
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 2391–2397, 2399, 2401–2404, 2404–2407, 2404–2406, 2408, 96, 72–73, 2409–2411, 77, 2412, 79, 282, 81, 2059, 290, 2332, 292, 2413–2416, 87–88, 2417, 90, 2418, 88, 2417, 92–93, 2418, 88, 2417, 2419–2420
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 48, 53, 1914–1916, 66, 1918, 1940–1941, 49, 2398, 2389, 2421–2422, 2403, 2105, 2105, 2405–2407, 2105, 2405–2406, 2408, 71–73, 2423–2425, 77, 2426, 79, 282, 81, 2059, 290, 2332, 292, 2413, 2427–2429, 87–88, 2430, 90, 2431, 88, 2430, 92–93, 2431, 88, 2430, 2432–2433
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 48, 53, 1914–1916, 66, 1918, 1940–1941, 167–168, 1963, 170, 1964, 49, 2398, 2389, 2434–2436, 2403, 2437, 2437, 2405–2407, 2437, 2405–2406, 2408, 71–73, 2438–2440, 77, 2441, 79, 282, 81, 2059, 290, 2332, 292, 2413, 2442–2444, 87–88, 2445, 90, 2446, 88, 2445, 92–93, 2446, 88, 2445, 2447–2448
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 464, 450, 47, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 48, 53, 1914–1916, 66, 1918, 1940–1941, 2391–2397, 49, 2398, 2389, 2434–2436, 2403, 2437, 2437, 2405–2407, 2437, 2405–2406, 2408, 71–73, 2438–2440, 77, 2441, 79, 282, 81, 2059, 290, 2332, 292, 2413, 2442–2444, 87–88, 2445, 90, 2446, 88, 2445, 92–93, 2446, 88, 2445, 2447–2448
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 946, 870–893, 895–898, 948–949, 899, 167–168, 1945, 170, 2196–2201, 2449, 2203–2205, 2450, 2271, 2451, 2209–2213, 2452–2454, 2219–2221, 2455–2458
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 946, 870–893, 895–898, 948–949, 899, 189, 167–168, 1962, 2197–2201, 2449, 2203–2205, 2450, 2271, 2451, 2209–2213, 2452–2454, 2219–2221, 2455–2457, 2459
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 946, 870–893, 895–898, 948–949, 899, 167–168, 1963, 170, 2460, 2197–2201, 2449, 2203–2205, 2450, 2271, 2451, 2209–2213, 2452–2454, 2219–2221, 2455–2457, 2461
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 2185–2186, 2191, 2188–2189, 2046–2049, 2462–2463, 2194–2195, 2197–2201, 2464, 2203–2205, 2465, 2271, 2466, 2209–2212, 2214, 2467–2469, 2219–2220, 2222, 2470–2473
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 2185–2186, 2191, 2188–2189, 2047–2048, 2192, 2073–2079, 2193–2195, 2197–2201, 2464, 2203–2205, 2465, 2271, 2466, 2209–2212, 2214, 2467–2469, 2219–2220, 2222, 2470–2472, 2474
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2187, 2186, 2190, 2189, 2193, 167–168, 1945, 170, 2196–2201, 2257, 2203–2205, 2270–2272, 2209–2210, 2213, 2212, 2214, 2273, 2475, 2275, 2221, 2220, 2222, 2276, 2476, 2278, 2477
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 464, 450, 947, 2147–2164, 2281–2282, 2167–2173, 2283–2284, 911, 914, 2285, 912, 2286, 915–916, 53, 917–921, 2287–2288, 925–927, 929–930, 2289–2293, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2187, 2186, 2190, 2189, 2193, 167–168, 1945, 170, 2196–2201, 2257, 2203–2205, 2270–2272, 2209–2210, 2213, 2212, 2214, 2273, 2475, 2275, 2221, 2220, 2222, 2276, 2476, 2278, 2477
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2187, 2186, 2190, 2189, 2193, 189, 167–168, 1962, 2197–2201, 2257, 2203–2205, 2270–2272, 2209–2210, 2213, 2212, 2214, 2273, 2475, 2275, 2221, 2220, 2222, 2276, 2476, 2278, 2478
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 1904–1905, 47, 52, 50, 1240, 1906–1908, 2181–2184, 2047–2048, 2191–2192, 2073–2079, 2194–2195, 2187, 2186, 2190, 2189, 2193, 167–168, 1963, 170, 2460, 2197–2201, 2257, 2203–2205, 2270–2272, 2209–2210, 2213, 2212, 2214, 2273, 2475, 2275, 2221, 2220, 2222, 2276, 2476, 2278, 2479
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2047–2048, 2191, 2072–2079, 2480, 2194–2195, 2186, 2189, 2197–2201, 2302, 2203–2205, 2303–2305, 2209–2210, 2214, 2212, 2306, 2481, 2222, 2220, 2308, 2482–2483
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2047–2048, 2191–2192, 2073–2079, 2193–2195, 2186, 2189, 2197–2201, 2302, 2203–2205, 2303–2305, 2209–2210, 2214, 2212, 2306, 2481, 2222, 2220, 2308, 2482, 2484
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2047–2048, 2191–2192, 2073–2079, 2193–2195, 2186, 2189, 2197–2201, 2302, 2203–2205, 2303–2305, 2209–2210, 2214, 2212, 2306–2307, 2222, 2220, 2308–2310, 2485
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 464, 450, 870–893, 895–901, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–933, 2486–2487, 2197–2201, 2488, 2203–2205, 2489, 2304, 2490, 2209–2212, 2491–2492, 2219–2220, 2493–2496
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 464, 450, 870–882, 2185, 883–893, 895–899, 2188, 900–901, 2147–2175, 911–912, 2176, 914–916, 53, 2186, 917–921, 2177–2178, 924–927, 929–933, 2189, 2486–2487, 2197–2201, 2488, 2203–2205, 2489, 2304, 2490, 2209–2212, 2497–2498, 2219–2220, 2493–2495, 2499
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 464, 450, 870–893, 895–901, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–933, 2486–2487, 2197–2201, 2488, 2203–2205, 2489, 2304, 2490, 2209–2212, 2491–2492, 2219–2220, 2493–2495, 2500
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 464, 450, 870–882, 2185, 883–893, 895–899, 2188, 900–901, 2147–2175, 911–912, 2176, 914–916, 53, 2186, 917–921, 2177–2178, 924–927, 929–933, 2189, 2486–2487, 2197–2201, 2488, 2203–2205, 2489, 2304, 2490, 2209–2212, 2497–2498, 2219–2220, 2493–2495, 2501
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 464, 450, 870–893, 895–901, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–933, 2486–2487, 2197–2201, 2488, 2203–2205, 2489, 2304, 2490, 2209–2212, 2491, 2502, 2219–2220, 2493, 2503–2504
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 464, 450, 870–882, 2185, 883–893, 895–899, 2188, 900–901, 2147–2175, 911–912, 2176, 914–916, 53, 2186, 917–921, 2177–2178, 924–927, 929–933, 2189, 2486–2487, 2197–2201, 2488, 2203–2205, 2489, 2304, 2490, 2209–2212, 2497, 2505, 2219–2220, 2493, 2503, 2506
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 328, 858–861, 1819–1820, 2197–2201, 2507, 2203–2205, 2508, 2296, 2509, 2209–2210, 2510–2514
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 464, 426, 404, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 2515, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 328, 858–861, 246, 1819–1820, 2197–2201, 2507, 2203–2205, 2508, 2296, 2509, 2209–2210, 2510, 2516, 2512–2513, 2517
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 2515, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 328, 858–861, 246, 1819–1820, 2197–2201, 2507, 2203–2205, 2508, 2296, 2509, 2209–2210, 2510, 2516, 2512, 2518–2520
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 464, 450, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 847, 849, 957, 210, 958, 850, 326, 298, 2515, 851, 259, 852–854, 2312, 961, 256, 343, 255, 328, 858, 962–964, 246, 2314–2315, 2197–2201, 2507, 2203–2205, 2508, 2296, 2509, 2209–2210, 2510, 2516, 2512, 2518–2519, 2521
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 847, 210, 1817, 849–850, 326, 298, 851, 259, 852–854, 1818, 960, 857, 256, 343, 255, 328, 858–861, 1819–1820, 2197–2201, 2507, 2203–2205, 2508, 2296, 2509, 2209–2210, 2510–2512, 2518–2519, 2522
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2523–2528
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2523–2524, 2527, 2525–2526, 2529
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2523–2524, 2530, 2527, 2525–2526, 2531–2532
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2523–2527, 2533, 2532, 2534
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2523–2524, 2532, 2535–2537
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2523–2524, 2532, 2535–2536
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2523–2524, 2526, 449, 2538, 1408, 2539, 2527, 2540–2550
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2523–2524, 2527, 2526, 449, 2538, 1408, 2539–2549, 2551
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2523, 2535–2536, 1140, 2552, 1140, 2552, 1140, 2552
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2553–2558
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2559–2561, 2553–2555, 2562–2564
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2553–2555, 2562–2564
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2523–2526, 2532, 2565
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2523–2524, 2434, 2532, 2535–2536, 2566–2567
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 449, 2527, 2568–2569
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2523, 2535–2536
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2523, 2535–2536, 2570–2571
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2523, 26, 449, 2527, 2540, 2572, 404, 43–44, 2573, 54–55, 2574–2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2523, 26, 449, 2527, 2540, 2572, 404, 43–44, 2573, 54–55, 2574–2585, 2593, 2587–2591, 2594, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2523, 26, 449, 2527, 2540, 2572, 404, 43–44, 2573, 54–55, 2574–2580, 2595–2598, 2582, 2584, 2599–2600, 2587–2589, 2601–2602, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2523, 26, 449, 2527, 2540, 2572, 404, 43–44, 2573, 54–55, 2574–2580, 2595–2598, 2582, 2584, 2599, 2603, 2587–2589, 2601–2602, 2604, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2523, 26, 2572, 404, 43–44, 326, 54–55, 2538, 1408, 2540, 2574, 2605–2606, 2577–2578, 2607–2612, 2589, 2613–2614, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2523, 26, 449, 2527, 2572, 404, 43–44, 326, 54–55, 2538, 2574, 2605–2606, 2577–2578, 2607–2611, 2586, 2615, 2589, 2613, 2616, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2523, 26, 449, 2539, 2572, 404, 43–44, 326, 54–55, 2538, 2574, 2605–2606, 2577–2578, 2607–2611, 2568, 2615, 2617, 2589, 2613, 2618, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2523, 26, 449, 2572, 404, 43–44, 326, 54–55, 2574, 2605–2606, 2577–2578, 2607–2611, 2586, 2619, 2589, 2613, 2620–2621, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2523, 26, 449, 2539, 2572, 404, 43–44, 326, 54–55, 2538, 2574, 2605–2606, 2577–2578, 2607–2608, 255, 2622–2624, 2610, 2600, 2615, 2589, 2613, 2625, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2523, 26, 449, 2539, 2572, 404, 43–44, 326, 54–55, 2538, 2574, 2605–2606, 2577–2578, 2607–2608, 255, 2622–2624, 2610, 2626, 2615, 2617, 2589, 2613, 2625, 2592
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2523, 26, 449, 2527, 2540, 2572, 404, 43–44, 2573, 54–55, 2574–2584, 2627, 2545, 2589, 2628, 2586–2588, 2629–2630, 2592
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 2185, 2188, 2186, 2189, 2631–2632, 2047–2048, 2633–2637, 2195, 2638–2641, 2192, 2075, 2642–2645, 2197–2200, 2646–2647, 2203–2205, 2648–2650, 2209–2212, 2214, 2467, 2651, 2469, 2219–2220, 2652–2657
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 946, 870–893, 895–898, 948–949, 899, 2185, 2188, 2186, 2189, 2631, 2658, 2047–2048, 2633, 2659–2661, 2635–2636, 2662, 2083, 2663, 2639–2641, 2192, 2075, 2642–2645, 2197–2200, 2664, 2647, 2203–2205, 2665, 2649, 2666, 2209–2212, 2214, 2667–2669, 2219–2220, 2652, 2670–2674
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2675, 2197–2200, 2676–2677, 2203–2205, 2678–2680, 2209–2210, 2212, 2681–2683, 2220, 2684–2687
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2186, 2189, 2688, 2197–2200, 2689–2690, 2203–2205, 2691, 2679, 2692, 2209–2210, 2212, 2681, 2693–2694, 2220, 2684, 2695–2697
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 464, 450, 947, 2147–2164, 2281–2282, 2167–2173, 2283–2284, 911, 914, 2285, 912, 2286, 915–916, 53, 917–921, 2287–2288, 925–927, 929–930, 2289–2293, 2186, 2189, 2688, 2197–2200, 2689–2690, 2203–2205, 2691, 2679, 2692, 2209–2210, 2212, 2681, 2693–2694, 2220, 2684, 2695–2697
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2698–2700, 2070, 2632, 2047–2048, 2701, 2636, 2702, 2639–2641, 2192, 2075, 2642–2645, 2197–2200, 2646, 2703, 2203–2205, 2704–2706, 2209–2210, 2212, 2214, 2707–2708, 2220, 2652, 2709–2711
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2698, 2712, 2070, 2658, 2047–2048, 2713, 2636, 2714, 2639–2641, 2192, 2075, 2642–2645, 2197–2200, 2664, 2703, 2203–2205, 2715, 2705, 2716, 2209–2210, 2212, 2214, 2717–2718, 2220, 2652, 2719–2721
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2186, 2189, 2631–2632, 2047–2048, 2633–2637, 2195, 2638–2641, 2192, 2075, 2642–2645, 2197–2200, 2646, 2703, 2203–2205, 2704–2706, 2209–2210, 2212, 2214, 2307, 2306, 2220, 2652, 2722–2723, 2710, 2724
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 464, 450, 947, 2147–2175, 911–912, 2176, 914–916, 53, 917–921, 2177–2178, 924–927, 929–932, 2179–2180, 933, 2186, 2189, 2631, 2658, 2047–2048, 2633, 2659–2661, 2635–2636, 2662, 2083, 2663, 2639–2641, 2192, 2075, 2642–2645, 2197–2200, 2664, 2703, 2203–2205, 2715, 2705, 2716, 2209–2210, 2212, 2214, 2725–2726, 2220, 2652, 2727–2728, 2720, 2729
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 167–168, 1963, 170, 1964, 49, 57, 2731, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 1947–1953, 49, 57, 2731, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 167–168, 1963, 170, 1964, 2731, 2106, 96, 72–77, 2069, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 1947–1953, 2731, 2106, 96, 72–77, 2069, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 1947–1953, 49, 57, 2731, 2739, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 167–168, 1963, 170, 1964, 49, 57, 2740, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 1947–1953, 49, 57, 2740, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 167–168, 1963, 170, 1964, 2740, 2106, 96, 72–77, 2069, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 1947–1953, 2740, 2106, 96, 72–77, 2069, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 1947–1953, 49, 57, 2740, 2739, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1947–1953, 49, 57, 2740, 2106, 71–77, 2056, 79, 2107, 81, 2059, 2108, 2741, 2110–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2434, 2742–2745, 2436, 2746–2759
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1408, 2760–2775, 2758–2759
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 167–168, 1945, 170, 1946, 49, 57, 2103–2106, 71–77, 2056, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 167–168, 1963, 170, 1964, 49, 57, 2103–2106, 71–77, 2056, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 189, 167–168, 1962, 2103–2106, 96, 72–77, 2069, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 1947–1953, 2103–2106, 96, 72–77, 2069, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2776, 2104, 2777–2778, 1934, 74–77, 1935, 1942, 79, 2779, 81, 2059, 2780–2784, 2067, 2785, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2103–2106, 1934, 74–77, 1935, 1942, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2786–2787, 2105–2106, 1934, 74–77, 1935, 1942, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2788–2789, 2105–2106, 1934, 74–77, 1935, 1942, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2786, 2790, 2105–2106, 1934, 74–77, 1935, 1942, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2788, 2791, 2105–2106, 1934, 74–77, 1935, 1942, 79, 2107, 81, 2059, 2108–2112, 2067, 2113, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 2434, 2792, 2104, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 2437, 2757, 1934, 74–77, 1935, 1942, 79, 2793, 81, 2059, 2794–2798, 2067, 2799, 87–91, 88–90, 1937, 1927–1933, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 49, 57, 167–168, 1945, 170, 1946, 2103–2104, 6, 2105–2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733, 2800–2801, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 49, 57, 167–168, 1963, 170, 1964, 2103–2104, 6, 2105–2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733, 2800–2801, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 189, 167–168, 1962, 2103–2104, 6, 2105–2106, 96, 72–77, 2069, 79, 2732, 81, 2058–2059, 2733, 2800–2801, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 1947–1953, 2103–2104, 6, 2105–2106, 96, 72–77, 2069, 79, 2732, 81, 2058–2059, 2733, 2800–2801, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 49, 57, 1947–1953, 2103–2104, 2739, 6, 2105–2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733, 2800–2801, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 1934, 74–77, 1935, 2804, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–339, 2045, 341, 2046–2055, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 1904–1905, 1240, 45, 47, 50, 52, 61–63, 1906–1908, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 1934, 74–77, 1935, 2804, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–90, 94, 94, 1938–1939, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338, 2337–2339, 2071, 2047–2048, 2085, 2050–2052, 2340–2344, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–341, 2070, 2046–2048, 2072–2079, 2377, 2051, 2378–2380, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 338–341, 2070, 2046–2048, 2072–2079, 2377, 2051, 2378–2380, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 1782, 2382, 272, 338–339, 2383, 341, 2070, 2046–2048, 2192, 2073–2079, 2377, 2051, 2384, 2379–2380, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058–2060, 2805, 2062–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 464, 450, 167–168, 1945, 170, 1946, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2072–2082, 2051, 2083–2084, 49, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1913, 57, 1914–1916, 66, 64, 1917–1919, 2802–2803, 6, 71–77, 2806, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 464, 450, 1947–1953, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 899, 948–949, 902–904, 272, 2070, 274–275, 2071, 2047–2048, 2192, 2073–2079, 2086, 2081–2082, 2051, 2083–2084, 45, 47, 50, 52, 61–63, 947, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 2802–2803, 6, 96, 72–77, 2807, 79, 2057, 81, 2058, 2060, 2805, 2063–2068, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — 2808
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 49, 57, 167–168, 1945, 170, 1946, 2809, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 49, 57, 189, 167–168, 1962, 2809, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 49, 57, 167–168, 1963, 170, 1964, 2809, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 946, 870–882, 2040, 884, 2041–2043, 888–897, 2044, 2730, 948–949, 902–904, 6, 49, 57, 1947–1953, 2809, 2106, 71–77, 2056, 79, 2732, 81, 2058–2059, 2733–2735, 2063, 2110, 2736–2737, 2067, 2738, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 49, 57, 167–168, 1945, 170, 1946, 2809, 2106, 71–77, 2056, 79, 2107, 81, 2059, 2108, 2741, 2110–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 49, 57, 189, 167–168, 1962, 2809, 2106, 71–77, 2056, 79, 2107, 81, 2059, 2108, 2741, 2110–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 49, 57, 167–168, 1963, 170, 1964, 2809, 2106, 71–77, 2056, 79, 2107, 81, 2059, 2108, 2741, 2110–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 464, 450, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 1812–1813, 484–487, 653–654, 1814–1816, 911–912, 1909, 914, 906, 46, 48, 53, 1910–1916, 66, 64, 1917–1919, 1940–1941, 6, 49, 57, 1947–1953, 2809, 2106, 71–77, 2056, 79, 2107, 81, 2059, 2108, 2741, 2110–2112, 2067, 2113, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 946, 880–882, 2810, 2434, 2811, 49, 47, 50, 52, 48, 51, 53, 906, 55, 2812–2814, 2757, 71–77, 2815, 79, 2816, 81, 2058–2059, 2817–2819, 2063, 2796, 2820–2821, 2067, 2822–2826, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2434, 2811, 49, 47, 50, 52, 48, 51, 53, 906, 55, 2812, 2827–2828, 2757, 71–77, 2815, 79, 2793, 81, 2059, 2794, 2829, 2796–2798, 2067, 2799, 2823–2826, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2434, 2811, 2830–2831, 2436, 2746–2747, 2832–2833, 2437, 2437, 2757–2759
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 2313, 858, 962–971, 6, 79, 282, 81, 290, 865
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 464, 450, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 847, 849, 957, 210, 958, 850, 326, 298, 851, 259, 852–854, 2312, 961, 256, 343, 255, 2313, 858, 962–964, 2314–2315, 6, 79, 282, 81, 290, 865
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 464, 450, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 847, 849, 957, 210, 958, 850, 326, 298, 851, 259, 852–854, 2312, 961, 256, 343, 255, 327–328, 858, 962–964, 2314–2315, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864–867
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 464, 450, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 847, 849, 957, 210, 958, 850, 326, 298, 851, 259, 852–854, 2312, 961, 256, 343, 255, 327–328, 858, 962–964, 2314–2315, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973, 944–945
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 464, 450, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 847, 957, 210, 958, 849–850, 326, 298, 851, 259, 852–854, 959–961, 256, 343, 255, 327–328, 858, 962–971, 331–333, 6, 79, 282, 81, 289–290, 864, 972–973, 944–945
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 464, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 163, 2345, 306–307, 279–284, 88, 285–287, 67, 288, 79, 282, 81, 289–292, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94, 287, 67, 288, 79, 282, 81, 289–292, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2348–2349, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 464, 272, 338–341, 2070, 2046–2048, 2072–2079, 2377, 2051, 2378–2380, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 464, 1782, 2382, 272, 338–339, 2383, 341, 2070, 2046–2048, 2192, 2073–2079, 2377, 2051, 2384, 2379–2380, 450, 49, 45, 47, 50, 52, 61–63, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 906, 46, 48, 53, 1910–1913, 57, 1957–1958, 66, 64, 1917, 1959–1960, 1825–1826, 6, 71–77, 1961, 79, 2088, 81, 2059, 2089, 2347, 2064, 2090–2091, 2067, 2092, 87–91, 88–89, 92–93, 91, 88–89, 94
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 464, 450, 1053, 1005, 45, 1054, 47–48, 52–53, 50–51, 1212–1215, 1989–1990, 1239, 1232, 1240, 906, 1340–1341, 62–63, 2139, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 1910–1913, 1957–1958, 66, 1917, 1959, 2121, 1825–1826, 1847, 1992, 2140, 1992, 2834, 2142–2145, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122–2123, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 464, 450, 1053, 1005, 45, 1054, 47–48, 53, 1239, 1232, 1240, 906, 1340–1341, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 1910–1913, 1957–1958, 66, 1917, 1959, 2121, 1825–1826, 1709–1711, 1231, 1721, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122–2123, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 464, 450, 1053, 1005, 45, 1054, 47–48, 53, 1239, 1232, 1240, 906, 1340–1341, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 911, 957, 912, 1956, 914, 1910–1913, 2835, 1915, 1958, 66, 1917, 1959, 2121, 2836–2837, 967–970, 2838, 1709–1711, 1231, 1721, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122, 2839, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 464, 450, 1005, 47–48, 53, 906, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 1910–1913, 1957–1958, 66, 1234, 1917, 1959, 2121, 1825–1826, 2131–2135, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875, 2136, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1899, 2137, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 2138, 1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 2138, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 464, 450, 1053, 1005, 45, 1054, 47–48, 53, 1239, 1232, 1240, 906, 1340–1341, 55, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 653–654, 1814, 956, 1823, 911, 914, 957, 912, 1956, 1910–1913, 1957–1958, 66, 1917, 1959, 2121, 1825–1826, 1862, 1866, 2124, 1129, 2125–2127, 1709–1710, 1231, 2128, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122–2123, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 2129–2130
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 464, 450, 1053, 1005, 45, 1054, 47–48, 53, 1239, 1232, 1240, 906, 1340–1341, 465–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 911, 957, 912, 1956, 914, 1910–1913, 2835, 1915, 1958, 66, 1917, 1959, 2121, 2836–2837, 967–970, 2838, 1862, 1866, 2124, 1129, 2125–2127, 1709–1710, 1231, 2128, 1713, 1722, 1247, 1723–1724, 1162, 1725, 1717, 1726, 1719–1720, 1727–1728, 1723–1724, 2122, 2839, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1875–1876, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1877–1882, 1878, 1883, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1889, 409, 423, 1885–1886, 1890, 1880–1882, 1878, 1883, 1891, 545–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 551, 1884–1886, 1892–1893, 1887–1889, 409, 423, 1885–1886, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1894, 544, 551–554, 379, 555–556, 409, 557–563, 561–562, 564, 409, 423, 565, 1895–1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902–1903, 1901, 569–571, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1901, 569–571, 1895–1899, 1902, 1837–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842, 1903, 1901, 569–571, 2129–2130
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned` — 464–468, 407, 469–473, 443, 474–475, 952, 476, 953, 477–478, 954–955, 484–487, 956, 912, 1824, 2836–2837, 967–970, 2838, 1827–1831, 2840–2841, 1834–1838, 1837, 1839, 1837, 1840, 1837, 1841, 1837, 1842
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 273, 2842–2844
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 2845, 2842
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 2846–2847, 298–299, 2848–2862, 1873
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 2863–2866, 298, 104, 342, 2867–2868, 2854, 2869–2878, 1873
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 2879–2881, 2325–2326, 2882–2886, 1873
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 2863–2864, 2887–2889, 2325–2326, 2882–2884, 2890–2891, 1873
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 2863–2864, 2887–2889, 2325–2326, 2882–2884, 2890–2896
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 2897–2899, 2875–2876, 2882–2884, 2900, 2886, 2862, 1873
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 2897–2899, 2875–2876, 2882–2884, 2900, 2886, 2892, 2901–2902, 2893–2894, 2903, 2862, 2904, 2896
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 2863–2864, 2887–2888, 2905, 2875–2876, 2882–2884, 2906, 2891, 1873
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 2863–2864, 2887–2888, 2905, 2875–2876, 2882–2884, 2906, 2891–2894, 2907, 2896, 2908–2910
* `Refine.StarkVerifier.FixedSource.count` — 1053, 1006–1007, 1110, 1062, 2911–2914
* `Refine.StarkVerifier.FixedSource.pairs` — 1053, 1006–1007, 1110, 1062, 2915, 1200, 2912, 2916–2917
* `Refine.StarkVerifier.FixedSource.rows` — 1053, 1006–1007, 1110, 1062, 1005, 1054, 1254, 2918, 1540, 2919, 1187, 2854, 2912, 2920–2925
* `Refine.StarkVerifier.FixedSource.transfer` — 1053, 1006–1007, 1110, 1062, 2926–2927, 2912, 2928–2929
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 1005, 1129, 1134, 1130, 2146
* `WireBridge.FixedChild.pinned_of_domain` — 1005, 1129, 1134, 1254, 1130, 2146, 2930–2931
* `WireBridge.FixedChild.pinned_of_log23` — 1005, 1129, 1134, 1130, 2146, 2932
* `WireBridge.FixedChild.reject_claim_change` — 1054, 1005, 1129, 1134, 2933–2937
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 2938–2953, 1005, 1129, 1134, 1254, 2954–2956, 2930, 2957–2962
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 2963–2964, 1005, 1129, 1134, 1254, 2965–2974, 2930, 2957, 2975–2976, 2958, 2977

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
[101] open  {D} : Type
[102] open  {p} : Ix.Cert.ProgramBridge.FixedRootStream.StreamPar
[103] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D
[104] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[105] open  {logRows} : ℕ → ℕ
[106] open  {col} : ℕ → ℕ → Array Cryptix.CertiFRI.P3.Goldilocks
[107] open  {commit} : Option (Array Ix.Cert.Aggr.RelativizedQrom.B2bDigest64✝)
[108] open  {rootOut} : Ix.Cert.Aggr.RelativizedQrom.B2bDigest64✝
[109] open  hcommit : commit = some #[rootOut]
[110] open  hw : Ix.Cert.Aggr.RelativizedQrom.FixedRootProofWitness ByteArray.empty p sys T logRows col rootOut
[111] open  {salt} : ByteArray
[112] open  hw : Ix.Cert.Aggr.RelativizedQrom.FixedRootProofWitness salt p sys T logRows col rootOut
[113] open  hzk : Ix.Cert.ProgramBridge.FixedRootStream.B2b512.fixedRootZkStreamedB2b512 p salt sys logRows col = Except.ok rootOut
[114] open  {Msg} : Type u_1
[115] open  {Chal} : ℕ → Type u_2
[116] open  [inst] : (i : ℕ) → Fintype (Chal i)
[117] open  {X} : Type u_3
[118] open  {W} : Type u_4
[119] open  {Y} : Type u_5
[120] open  [inst] : Fintype X
[121] open  [inst] : DecidableEq X
[122] open  [inst] : Fintype W
[123] open  [inst] : Fintype Y
[124] open  [inst] : Nonempty Y
[125] open  {Node} : Type
[126] open  {Witness} : Type
[127] open  {r} : ℕ
[128] open  {doomed} : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
[129] open  {ε} : ℕ → ℝ
[130] open  {ε_rbr} : ℝ
[131] open  hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε
[132] open  hε : ∀ i < r, ε i ≤ ε_rbr
[133] open  hε0 : 0 ≤ ε_rbr
[134] open  hε_v7 : ε_rbr ≤ 3 / 4 / 2 ^ 261
[135] open  hnil : doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil
[136] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)
[137] open  extractChal : (i : ℕ) → Y → Chal i
[138] open  hExtract : ∀ (i : ℕ) (p : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[139] open  obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64
[140] open  hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiFRI.Oracle.FractionLE (fun y => obs x y = some z) (1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64))
[141] open  targets : Finset Cryptix.CertiFRI.P3.Digest64
[142] open  {m_hops} : ℕ
[143] open  htarg : targets.card ≤ m_hops
[144] open  hm_cap : m_hops ≤ 2 ^ 250
[145] open  {V} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[146] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x u)
[147] open  alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y
[148] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V
[149] open  bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[150] open  hN : Q + bq.total ≤ 2 ^ 128
[151] open  extractNode : (X → Option Y) → Node → Option Witness
[152] open  childrenOf : (X → Option Y) → Node → List Node
[153] open  queriesOf : Node → List (X × Y)
[154] open  ValidW : Witness → Prop
[155] open  rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node
[156] open  d : ℕ
[157] open  Accepts : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[158] open  hTreeAcc : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d
[159] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true
[160] open  hval : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → ∀ (n : Node) (w : Witness), extractNode s.2 n = some w → ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ (doomed i t → ValidW w)
[161] open  [inst] : DecidablePred fun s => Accepts s ∧ ¬∃ t, Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid ValidW t
[162] open  p : Ix.Cert.MultiStark.OuterZkCompiled.Ep1Mode03Profile
[163] open  bs : ByteArray
[164] open  h : Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile p bs = true
[165] open (local)  wantVk : Cryptix.CertiFRI.P3.Digest
[166] open (local)  a : p.pinnedVkDigest? = some wantVk
[167] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[168] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[169] open  {Valid} : Address → (Address → Prop) → Address → Prop
[170] open  hWf : WellFounded fun y x => sem.Dep x y
[171] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[172] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[173] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[174] open  b : Address
[175] open  S : Address → Prop
[176] open  Ax : Address → Prop
[177] open  a : members (b, S, Ax)
[178] open  x : Address
[179] open  a : S x
[180] open  {mode} : Aggr.ValidatorMode Address
[181] open  {S} : Address → Prop
[182] open  {Ax} : Address → Prop
[183] open  hDis : mode.isBindingDischarged = true
[184] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[185] open (local)  x : Address
[186] open (local)  a : S x
[187] open  {α} : Type
[188] open  {β} : Type
[189] open  {accepts} : Ix.DynamicLink.TraceRelation
[190] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[191] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[192] open  {encode} : α → β → Array UInt64
[193] open  {R} : α → β → Prop
[194] open  {x} : α
[195] open  {y} : β
[196] open  hEnc : encode x y = s.expectedMultiStarkClaim
[197] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[198] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[199] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[200] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[201] open  {b} : Address
[202] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[203] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[204] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[205] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[206] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[207] open  {cfg} : Aiur.Optimized.Depth.Config
[208] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[209] open  bits : cfg.bits ≤ 24
[210] open  {id} : String → Except String ℕ
[211] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[212] open  activated : plan.WellFormedActivation
[213] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[214] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[215] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[216] open  ivlsOf : ℕ → List (ℕ × ℕ)
[217] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[218] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[219] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[220] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[221] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[222] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[223] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[224] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[225] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[226] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[227] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[228] open  outside : root.channel ∉ cfg.names
[229] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[230] open  hrows_len : rows.length ≤ 2 ^ 39
[231] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[232] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[233] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[234] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[235] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[236] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[237] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[238] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[239] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[240] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[241] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[242] open (local)  a : c ∈ calls
[243] open (local)  v : Aiur.SourceValue MultiStark.F
[244] open (local)  a : v ∈ c.args
[245] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[246] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[247] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[248] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[249] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[250] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[251] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[252] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[253] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[254] open  key : Cryptix.CertiFRI.P3.Wire.Key
[255] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[256] open  hsys : key.toPinnedSystem = some sys
[257] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[258] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[259] open  {vkBytes} : ByteArray
[260] open  {claimsBytes} : ByteArray
[261] open  {proofBytes} : ByteArray
[262] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[263] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[264] open (local)  a : hdr ∈ pb.batch.preamble.headers
[265] open (local)  pos : ℕ
[266] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[267] open (local)  k : ℕ
[268] open (local)  a : k ∈ hdr.logDegrees
[269] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[270] open (local)  a : p ∈ pb.batch.proofs
[271] open (local)  a : k ∈ p.logDegrees
[272] open  {profile} : String
[273] open  {key} : ByteArray
[274] open  {claims} : ByteArray
[275] open  {proof} : ByteArray
[276] open  {fixed} : ByteArray
[277] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[278] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[279] open (local)  {A} : Type
[280] open (local)  {Att} : Type
[281] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[282] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[283] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[284] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[285] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[286] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[287] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[288] open (local)  compactBytes : ByteArray
[289] open (local)  W : ℕ
[290] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[291] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[292] open (local)  output : A → ByteArray × ByteArray
[293] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[294] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[295] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[296] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[297] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[298] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[299] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[300] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[301] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[302] open  hsys : k.toSystem = some sys
[303] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[304] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[305] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[306] open (local)  fixed : ByteArray
[307] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[308] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[309] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[310] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[311] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[312] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[313] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[314] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[315] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[316] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[317] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[318] open (local)  a : k.toSystem = some sys
[319] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[320] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[321] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[322] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[323] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[324] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[325] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[326] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[327] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[328] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[329] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[330] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[331] open  hbl : key.params.logBlowup = 2
[332] open  hqn : 128 ≤ key.params.numQueries
[333] open  hqpow : key.params.queryPowBits = 20
[334] open (local)  d : Cryptix.CertiFRI.P3.Digest
[335] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[336] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[337] open (local)  output : A → ByteArray × ByteArray × ByteArray
[338] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[339] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[340] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[341] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[342] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[343] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[344] open  hsys : key.toSystem = some sys
[345] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[346] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[347] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[348] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[349] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[350] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[351] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[352] open  env : Ix.Environment
[353] open  roots : List Ix.Name
[354] open  sub : Ix.Environment
[355] open  ixe : Ixon.Env
[356] open  failures : Ix.Cert.Failures
[357] open  t : Ix.Kernel.RoleTable
[358] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[359] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[360] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[361] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[362] open  a : Ix.Cert.NoFailure failures sub
[363] open  a : Ix.Cert.PublishedRolesBound t ixe
[364] open  a : Ix.Cert.PublishedAgree ixe
[365] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[366] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[367] open (local)  n : Ix.Name
[368] open (local)  ci : Ix.ConstantInfo
[369] open (local)  a : sub.consts.get? n = some ci
[370] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[371] open (local)  a : c ∈ envQ.consts
[372] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[373] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[374] open (local)  V : Type w
[375] open (local)  [inst] : Ix.Kernel.SetTheory V
[376] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[377] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[378] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[379] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[380] open (local)  ρ : Ix.Kernel.BVarIdx → V
[381] open (local)  a : (n, ci) ∈ sub.consts.toList
[382] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[383] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[384] open  {vk} : ByteArray
[385] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[386] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[387] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[388] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[389] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[390] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[391] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[392] open  {Pub} : Type
[393] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[394] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[395] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[396] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[397] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[398] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[399] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[400] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[401] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[402] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[403] open  V : Type u
[404] open  [inst] : Ix.Kernel.SetTheory V
[405] open  {statement} : Ix.HostAdmission.Statement
[406] open  {artifact} : Ixon.Env
[407] open  {limits} : Ix.Kernel.Admission.Limits
[408] open  checked : Ix.HostAdmission.Checked statement artifact limits
[409] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[410] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[411] open (local)  T : V
[412] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[413] open (local)  a : T = Ix.Kernel.SetTheory.empty
[414] open  V : Type v
[415] open  {hash} : ByteArray → Address
[416] open  {binding} : Ix.Kernel.Admission.Binding
[417] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[418] open  {records} : Ix.Kernel.Admission.Records
[419] open  {blobs} : Ix.Kernel.Ingress.Blobs
[420] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[421] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[422] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[423] open (local)  a : ci ∈ env.consts
[424] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[425] open  {md} : Ix.Kernel.Mode
[426] open  V : Type w
[427] open  ev : Ix.Kernel.Evidences md
[428] open  ds : Array (Ix.Kernel.Declaration md)
[429] open  env : Ix.Kernel.Env md
[430] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[431] open  cfg : Ix.Kernel.Cached.FoldConfig
[432] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[433] open  {cfg} : IxCC.Recheck.Config
[434] open  {c} : IxCC.Recheck.Cert
[435] open  {f} : IxCC.Recheck.FrontFir
[436] open  {g} : IxCC.Fir.FunId
[437] open  {view} : IxCC.Correct.View
[438] open  {target} : IxCC.Ixon.Address
[439] open  {rootC} : IxCC.Src.CId
[440] open  {abi} : IxCC.Correct.Abi
[441] open  {shapes} : IxCC.SrcShape.Cert
[442] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[443] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[444] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[445] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[446] open  {prepared} : Aiur.Modules.Prepared modProg
[447] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[448] open  {ns} : List ℕ
[449] open  {n} : ℕ
[450] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[451] open  {env} : IxCC.Ixon.V3.Env
[452] open  {inp} : IxCC.Recheck.Input
[453] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[454] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[455] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[456] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[457] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[458] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[459] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[460] open  hlen : ns.length = abi.arity
[461] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[462] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[463] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[464] open  {profileRows} : Std.HashMap String ℕ
[465] open  {bytes} : ByteArray
[466] open  {equations} : Json
[467] open  {roots} : List String
[468] open  {noInlineAddrs} : List IxCC.Ixon.Address
[469] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[470] open  {fr} : IxCC.AiurBackend.Driver.Front
[471] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[472] open  {env?} : Option IxCC.Ixon.V3.Env
[473] open  {rootIdx} : ℕ
[474] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[475] open  {fuelErase} : Bool
[476] open  {deadFieldErase} : Bool
[477] open  {partialEvalTargeted} : Bool
[478] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[479] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[480] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[481] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[482] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[483] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[484] open  {manifestRoot} : IxCC.Src.CId
[485] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[486] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[487] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[488] open  {compCfg} : Aiur.Optimized.Config
[489] open  {perChipDegreeBudget} : Bool
[490] open  {logBlowup} : ℕ
[491] open  {extDegree} : ℕ
[492] open  {isZk} : Bool
[493] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[494] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 1710
[495] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[496] open  {finalGroups} : List (String × List String)
[497] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[498] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[499] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[500] open  {trace} : ByteArray
[501] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[502] open  {bindings} : List (IxCC.Fir.FunId × String)
[503] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[504] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[505] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[506] open  valid : rom.Valid
[507] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 29295387810463744
[508] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[509] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[510] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[511] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[512] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[513] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[514] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[515] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[516] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[517] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[518] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[519] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[520] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[521] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[522] open  {refClaim} : ByteArray
[523] open  {refRoleBytes} : ByteArray
[524] open  {refConstBytes} : ByteArray
[525] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[526] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[527] open  hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7
[528] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[529] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[530] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[531] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[532] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[533] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[534] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × List UInt8
[535] open (local)  a : x ∈ p.consts
[536] open (local)  a : x ∈ p.blobs
[537] open (local)  a : x ∈ p.roles
[538] open (local)  a : x ∈ p.trees
[539] open (local)  x : IxCCAiur.IxVM.Wire.DigestWords × ℕ
[540] open (local)  a : x ∈ p.hints
[541] open (local)  a : x ∈ p.advice
[542] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[543] open (local)  a : IxCCAiur.IxVM.claimStoreFrontier (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).index (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w0 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w1 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w2 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w3 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w4 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w5 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w6 (IxCC.AiurBackend.IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7).w7 = none
[544] open (local)  a : env.consts = []
[545] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[546] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[547] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[548] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[549] open (local)  a : caps.eta = true
[550] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[551] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[552] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[553] open (local)  hint : Ix.Kernel.ReducibilityHint
[554] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[555] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[556] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[557] open (local)  a : env.find? n = some ci
[558] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[559] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[560] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[561] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[562] open (local)  a : c ∈ env.consts
[563] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[564] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[565] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[566] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[567] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim
[568] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p).claim = refClaim
[569] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw = refRoleBytes
[570] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList raw' = refConstBytes
[571] open (local)  a : image = refConstBytes
[572] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[573] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[574] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[575] open  {K} : Type
[576] open  [inst] : Field K
[577] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[578] open  β : K
[579] open  γ : K
[580] open  {P0} : IxCC.Fir.Program
[581] open  {P1} : IxCC.Fir.Program
[582] open  {P2} : IxCC.Fir.Program
[583] open  {P3} : IxCC.Fir.Program
[584] open  {P4} : IxCC.Fir.Program
[585] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[586] open  {minFuel} : ℕ
[587] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[588] open  {origOf} : Array IxCC.Fir.FunId
[589] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[590] open  {cert} : IxCC.Fir.Shape.ShapeCert
[591] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[592] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[593] open  prepared : Aiur.Modules.Prepared moduleProg
[594] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[595] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[596] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[597] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[598] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[599] open  {external} : String
[600] open  {entryNm} : String
[601] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[602] open  selected : prepared.find? external = some entry
[603] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[604] open  {root} : IxCC.Fir.FunId
[605] open  {fd} : IxCC.Fir.Fun
[606] open  hfun : P4.fun? root = some fd
[607] open  hsz : root < P4.size
[608] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[609] open  hexp0 : root ∈ P0.exports
[610] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[611] open  hdesc : desc.matches P4 cert root = true
[612] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[613] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[614] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[615] open  {recheckCfg} : IxCC.Recheck.Config
[616] open  {Psrc} : IxCC.Src.Program
[617] open  {recheckCert} : IxCC.Recheck.Cert
[618] open  {front} : IxCC.Recheck.FrontFir
[619] open  {rootAddr} : IxCC.Ixon.Address
[620] open  {srcRoot} : IxCC.Src.CId
[621] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[622] open  hP0 : front.fir = P0
[623] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[624] open  hexpFront : front.fir.exports[rootIdx]? = some root
[625] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[626] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[627] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[628] open  outside : rootMsg.channel ∉ cfg.names
[629] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7]))
[630] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[631] open  callableId : String → ℕ
[632] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[633] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[634] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[635] open  romWidths : List ℕ
[636] open  hndRom : romWidths.Nodup
[637] open  logBlowup : ℕ
[638] open  extDegree : ℕ
[639] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[640] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[641] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[642] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[643] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[644] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[645] open  acc : ℕ → ℕ → ℕ → K
[646] open  accInitial : ℕ → K
[647] open  accFinal : ℕ → K
[648] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[649] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[650] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[651] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[652] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[653] open  {bindSlope} : ℕ
[654] open  {bindSlack} : ℕ
[655] open  {ptrSlope} : ℕ
[656] open  {ptrSlack} : ℕ
[657] open  {romDepth} : ℕ
[658] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[659] open  hRowCap : rowCap ≤ 2 ^ 39
[660] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[661] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[662] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[663] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[664] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[665] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[666] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[667] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[668] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[669] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[670] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[671] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[672] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[673] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[674] open (local)  a : a ∈ rom.entries
[675] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[676] open (local)  a : b ∈ rom.entries
[677] open (local)  a : a.1 = b.1
[678] open (local)  a : a.2.length = b.2.length
[679] open  {pB} : IxCCAiur.IxVM.VerifyParams
[680] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[681] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[682] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[683] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[684] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[685] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[686] open  preB : Bool
[687] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[688] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[689] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[690] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[691] open  {F} : Type
[692] open  [inst] : Field F
[693] open  [inst] : DecidableEq F
[694] open  {encoder} : IxCC.Fir.FunId
[695] open  {P} : IxCC.Fir.Program
[696] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[697] open  {s} : Aiur.Generic.Source F
[698] open  {skip} : List String
[699] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[700] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[701] open  {ids} : List IxCC.Fir.FunId
[702] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[703] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[704] open  {closed} : List String
[705] open  {extSet} : List String
[706] open  {sub} : List String
[707] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[708] open  {slope} : ℕ
[709] open  {slack} : ℕ
[710] open  {cap} : ℕ
[711] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[712] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[713] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[714] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[715] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[716] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[717] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[718] open  hs : 63 ≤ slope
[719] open  ht : 139 ≤ slack
[720] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[721] open  g : IxCC.Fir.FunId
[722] open  a : g ∈ ids
[723] open  fd : IxCC.Fir.Fun
[724] open  a : P.fun? g = some fd
[725] open  a : g < P.size
[726] open  n : ℕ
[727] open  a : n < cap
[728] open  vs : List IxCC.Fir.Val
[729] open  ws : List (Aiur.SourceValue F)
[730] open  h : Aiur.Heap F
[731] open  r : Aiur.SourceValue F
[732] open  h' : Aiur.Heap F
[733] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[734] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[735] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[736] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[737] open  {fuel} : ℕ
[738] open  {front} : Option IxCC.AiurBackend.Driver.Front
[739] open  {fold} : Bool
[740] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[741] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[742] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[743] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[744] open  a : l.loweredRaw? = some lp
[745] open  a : l.loweredPreFuse? = some run
[746] open  a : l.paramsDesc? = some desc
[747] open  a : l.bigNatPlan.isEmpty = false
[748] open (local)  f : IxCC.Fir.FunId
[749] open (local)  a : f ∉ l.boundFunIds
[750] open (local)  vs : List IxCC.Fir.Val
[751] open (local)  a : f ∈ l.boundFunIds
[752] open (local)  fd : IxCC.Fir.Fun
[753] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[754] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[755] open (local)  d' : ℕ
[756] open (local)  a : d' < cap
[757] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[758] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[759] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[760] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[761] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[762] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[763] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[764] open (local)  a : guard.allowed f vs
[765] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[766] open  f : IxCC.Fir.FunId
[767] open  a : f ∈ ids
[768] open  a : P.fun? f = some fd
[769] open  a : f < P.size
[770] open  d' : ℕ
[771] open  a : d' < cap
[772] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[773] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[774] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[775] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[776] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[777] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[778] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[779] open (local)  a : l.loweredRaw? = some lp
[780] open (local)  a : l.loweredPreFuse? = some run
[781] open (local)  a : l.paramsDesc? = some desc
[782] open (local)  a : l.bigNatPlan.isEmpty = false
[783] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[784] open (local)  a : sp ∈ w.2.2.2.2.2
[785] open (local)  g : IxCC.Fir.FunId
[786] open (local)  a : g ∈ l.boundFunIds
[787] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[788] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[789] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[790] open  a : f ∈ l.boundFunIds
[791] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[792] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[793] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[794] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[795] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[796] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[797] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[798] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[799] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[800] open  {w} : Aiur.Generic.SourceSemantics.World F
[801] open  {vs} : List IxCC.Fir.Val
[802] open  {ws} : List (Aiur.SourceValue F)
[803] open  {h} : Aiur.Heap F
[804] open  {h'} : Aiur.Heap F
[805] open  {r} : Aiur.SourceValue F
[806] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[807] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[808] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[809] open  hf : P.fun? g = some fd
[810] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[811] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[812] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[813] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[814] open  V₀ : Type w
[815] open  [inst] : Ix.Kernel.SetTheory V₀
[816] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[817] open  {exe} : ByteArray
[818] open  {bin} : ByteArray
[819] open  {thm} : ByteArray
[820] open  {eqs} : Option ByteArray
[821] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[822] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[823] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[824] open (local)  args : List (List ℕ)
[825] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[826] open (local)  s₀ : IxCC.X86.ByteEval.State
[827] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[828] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[829] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[830] open (local)  e : IxCC.X86.Exe.Process.Sys
[831] open (local)  a : e ∈ σ
[832] open (local)  s : IxCC.X86.ByteEval.State
[833] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[834] open (local)  a : IxCC.X86.Word
[835] open (local)  a : ¬IxCC.Correct.Writable exe a
[836] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[837] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[838] open (local)  fd : IxCC.X86.Word
[839] open (local)  b : List UInt8
[840] open (local)  r : IxCC.X86.Word
[841] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[842] open (local)  a : fd = 0
[843] open (local)  N : Ix.Kernel.Model V out.t.kenv
[844] open  {front} : IxCC.AiurBackend.Driver.Front
[845] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[846] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[847] open  {groups} : List (String × List String)
[848] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[849] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[850] open  {entryIdx} : ℕ
[851] open  {packageBytes} : ByteArray
[852] open  {sourceBytes} : ByteArray
[853] open  {pinnedPkgDigest} : ByteArray
[854] open  {pinnedVkDigest} : ByteArray
[855] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[856] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[857] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[858] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[859] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[860] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[861] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[862] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[863] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[864] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[865] open (local)  out : A → ByteArray × ByteArray × ByteArray
[866] open (local)  a : work ≤ 2 ^ 60
[867] open (local)  a : work ≤ 2 ^ 80
[868] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[869] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[870] open  {frontF} : IxCC.AiurBackend.Driver.Front
[871] open  {idxF} : ℕ
[872] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[873] open  {ptrSlopeF} : ℕ
[874] open  {ptrSlackF} : ℕ
[875] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[876] open  {groupsF} : List (String × List String)
[877] open  {idF} : String → Except String ℕ
[878] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[879] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[880] open  {entryIdxF} : ℕ
[881] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[882] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[883] open  {packageBytesF} : ByteArray
[884] open  {vkBytesF} : ByteArray
[885] open  {sourceBytesF} : ByteArray
[886] open  {pinnedPkgDigestF} : ByteArray
[887] open  {pinnedVkDigestF} : ByteArray
[888] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[889] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[890] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[891] open  hsysF : keyF.toPinnedSystem = some sysF
[892] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[893] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[894] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[895] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[896] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[897] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[898] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[899] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[900] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[901] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[902] open  hblF : keyF.params.logBlowup = 2
[903] open  hqnF : 128 ≤ keyF.params.numQueries
[904] open  hqpowF : keyF.params.queryPowBits = 20
[905] open  {frontV} : IxCC.AiurBackend.Driver.Front
[906] open  {idxV} : ℕ
[907] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[908] open  {ptrSlopeV} : ℕ
[909] open  {ptrSlackV} : ℕ
[910] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[911] open  {groupsV} : List (String × List String)
[912] open  {idV} : String → Except String ℕ
[913] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[914] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[915] open  {entryIdxV} : ℕ
[916] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[917] open  {packageBytesV} : ByteArray
[918] open  {vkBytesV} : ByteArray
[919] open  {sourceBytesV} : ByteArray
[920] open  {pinnedPkgDigestV} : ByteArray
[921] open  {pinnedVkDigestV} : ByteArray
[922] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[923] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[924] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[925] open  hsysV : keyV.toPinnedSystem = some sysV
[926] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[927] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[928] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[929] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[930] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[931] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[932] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[933] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[934] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[935] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[936] open  hblV : keyV.params.logBlowup = 2
[937] open  hqnV : 128 ≤ keyV.params.numQueries
[938] open  hqpowV : keyV.params.queryPowBits = 20
[939] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[940] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[941] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[942] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[943] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[944] open (local)  a : work2 ≤ 2 ^ 60
[945] open (local)  a : work2 ≤ 2 ^ 80
[946] open  {rowCapF} : ℕ
[947] open  {rowCapV} : ℕ
[948] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[949] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[950] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[951] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[952] open  {fuelEraseMin} : ℕ
[953] open  {constFold} : Bool
[954] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[955] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[956] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[957] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[958] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[959] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[960] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[961] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[962] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[963] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[964] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[965] open  hCount : pc.cert.compiled.inlined.program.functions.length = 1710
[966] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[967] open  hFuel : fuelEraseMin = 4611686018427387903
[968] open  hFold : constFold = true
[969] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[970] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[971] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744
[972] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[973] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[974] open  {u32D} : ℕ
[975] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[976] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[977] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[978] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[979] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[980] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[981] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[982] open  compiled : Aiur.Optimized.GenericArtifact specialized
[983] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[984] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[985] open  a : cfg.bits ≤ 24
[986] open  a : plan.WellFormedActivation
[987] open  {rom} : Aiur.WidthROM IxVM_A.F
[988] open  a : rom.Valid
[989] open  a : rom.entries.length ≤ 2 ^ 39
[990] open  d : IxVM.Refinement.Digest
[991] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[992] open  {output} : Aiur.WireValue IxVM_A.F
[993] open  {result} : Aiur.Value IxVM_A.F
[994] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[995] open  {root} : Aiur.Circuit.Message IxVM_A.F
[996] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[997] open  a : root.channel ∉ cfg.names
[998] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[999] open  a : rows.length ≤ 2 ^ 39
[1000] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[1001] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[1002] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[1003] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[1004] open (local)  v : Aiur.SourceValue IxVM_A.F
[1005] open  {kb} : ByteArray
[1006] open  {r} : Aiur.SourceValue MultiStark.F
[1007] open  {h} : Aiur.Heap MultiStark.F
[1008] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[1009] open (local)  c : StarkWire.U64List
[1010] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1011] open (local)  a : StarkWire.u64ListLen c ≤ 18
[1012] open (local)  hd : StarkWire.ShardHeader
[1013] open (local)  a : hd ∈ Refine.ProofDes.headersL B.headers
[1014] open (local)  b : ℕ
[1015] open (local)  a : b ∈ hd.active.toL
[1016] open (local)  a : b ∈ hd.logDegrees.toL
[1017] open (local)  xs : StarkWire.U64List
[1018] open (local)  a : xs ∈ hd.claims.toL
[1019] open (local)  x : StarkWire.U64Bytes
[1020] open (local)  a : x ∈ xs.toL
[1021] open (local)  m : StarkWire.BatchMessage
[1022] open (local)  a : m ∈ Refine.ProofDes.messagesL B.messages
[1023] open (local)  a : x ∈ m.args.toL
[1024] open (local)  p : StarkWire.ShardProof
[1025] open (local)  a : p ∈ Refine.ProofDes.proofsL B.proofs
[1026] open (local)  a : b ∈ p.active.toL
[1027] open (local)  e : StarkWire.ExtGl
[1028] open (local)  a : e ∈ Refine.ProofDes.extsL p.intermediateAccs
[1029] open (local)  a : b ∈ p.logDegrees.toL
[1030] open (local)  c : StarkWire.DigestBytesList
[1031] open (local)  a : c ∈ Refine.ProofDes.capsL p.openingProof.commitPhaseCommits
[1032] open (local)  a : x ∈ p.openingProof.commitPowWitnesses.toL
[1033] open (local)  bo : StarkWire.BatchMultiOpening
[1034] open (local)  a : bo ∈ Refine.ProofDes.openingsL p.openingProof.inputOpenings
[1035] open (local)  xss : StarkWire.U64ListList
[1036] open (local)  a : xss ∈ Refine.ProofDes.u64sssL bo.openedValues
[1037] open (local)  a : xs ∈ xss.toL
[1038] open (local)  d : StarkWire.DigestBytes
[1039] open (local)  a : d ∈ Refine.ProofDes.digestsL bo.openingProof
[1040] open (local)  st : StarkWire.CommitPhaseMultiStep
[1041] open (local)  a : st ∈ Refine.ProofDes.stepsL p.openingProof.commitPhaseOpenings
[1042] open (local)  es : StarkWire.ExtGlList
[1043] open (local)  a : es ∈ Refine.ProofDes.extssL st.siblingValues
[1044] open (local)  a : e ∈ Refine.ProofDes.extsL es
[1045] open (local)  a : d ∈ Refine.ProofDes.digestsL st.openingProof
[1046] open (local)  a : e ∈ Refine.ProofDes.extsL p.openingProof.finalPoly
[1047] open (local)  ess : StarkWire.ExtGlListList
[1048] open (local)  a : ess ∈ Refine.ProofDes.roundL p.quotientOpened
[1049] open (local)  a : es ∈ Refine.ProofDes.extssL ess
[1050] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage1Opened
[1051] open (local)  a : ess ∈ Refine.ProofDes.roundL p.stage2Opened
[1052] open (local)  a : ess ∈ Refine.ProofDes.roundL B.pinned
[1053] open  {s} : Aiur.Generic.Source MultiStark.F
[1054] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[1055] open  {C} : StarkWire.SysCircuitList
[1056] open  {I} : StarkWire.OptIdxList
[1057] open  {A} : StarkWire.NatList
[1058] open  {av} : Aiur.SourceValue MultiStark.F
[1059] open  {idv} : Aiur.SourceValue MultiStark.F
[1060] open  {prv} : Aiur.SourceValue MultiStark.F
[1061] open  {t} : Aiur.Heap MultiStark.F
[1062] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1063] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[1064] open  ha : Refine.RepNatList h A av
[1065] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[1066] open  {vi} : Aiur.SourceValue MultiStark.F
[1067] open  {ai} : Aiur.SourceValue MultiStark.F
[1068] open  {aidx} : Aiur.SourceValue MultiStark.F
[1069] open  {vb} : Aiur.SourceValue MultiStark.F
[1070] open  {dh} : Aiur.SourceValue MultiStark.F
[1071] open  {vpd} : Aiur.SourceValue MultiStark.F
[1072] open  {addr1} : Aiur.SourceValue MultiStark.F
[1073] open  {as1} : Aiur.SourceValue MultiStark.F
[1074] open  {w1} : Aiur.SourceValue MultiStark.F
[1075] open  {as2} : Aiur.SourceValue MultiStark.F
[1076] open  {addr2} : Aiur.SourceValue MultiStark.F
[1077] open  {as3} : Aiur.SourceValue MultiStark.F
[1078] open  {w2} : Aiur.SourceValue MultiStark.F
[1079] open  {astop} : Aiur.SourceValue MultiStark.F
[1080] open  {mV} : Aiur.Heap MultiStark.F
[1081] open  {mA} : Aiur.Heap MultiStark.F
[1082] open  {m1} : Aiur.Heap MultiStark.F
[1083] open  {mh} : Aiur.Heap MultiStark.F
[1084] open  {mpd} : Aiur.Heap MultiStark.F
[1085] open  {m2} : Aiur.Heap MultiStark.F
[1086] open  {m3} : Aiur.Heap MultiStark.F
[1087] open  {m4} : Aiur.Heap MultiStark.F
[1088] open  {m5} : Aiur.Heap MultiStark.F
[1089] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1090] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1091] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1092] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1093] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1094] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1095] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1096] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1097] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1098] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[1099] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[1100] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[1101] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1102] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1103] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1104] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1105] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[1106] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1107] open  {B} : StarkWire.BatchProof
[1108] open  {bv} : Aiur.SourceValue MultiStark.F
[1109] open  {found} : Aiur.SourceValue MultiStark.F
[1110] open  {h'} : Aiur.Heap MultiStark.F
[1111] open  checked : Refine.Aggr.FixedBatch.check s = true
[1112] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1113] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1114] open  rep : Refine.RepBatch h B bv
[1115] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1116] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1117] open (local)  a : StarkWire.shardHeaderListLen B.headers = 0
[1118] open (local)  ⦃a⦄ : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1119] open (local)  a : a ∈ bounds
[1120] open (local)  a : a ∈ budget
[1121] open (local)  a : a ∈ widths
[1122] open (local)  a : a ∈ unseg
[1123] open (local)  a : a ∈ challenges
[1124] open (local)  a : a ∈ messages
[1125] open (local)  a : a ∈ shards
[1126] open (local)  a : a ∈ zero
[1127] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1128] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1129] open  {cb} : ByteArray
[1130] open  key : WireBridge.FixedChild.checkKey kb = true
[1131] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1132] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1133] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1134] open  {pb} : ByteArray
[1135] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1136] open  {dv} : Aiur.SourceValue MultiStark.F
[1137] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1138] open (local)  name : String
[1139] open (local)  a : name ∈ Refine.retainedNames
[1140] open (local)  j : ℕ
[1141] open (local)  a : a ∈ vc
[1142] open (local)  X : StarkWire.U64ListList
[1143] open (local)  a : Refine.RepU64ListList t X found
[1144] open (local)  a : a ∈ bs
[1145] open  {d} : Refine.Aggr.B2M16.Addr64
[1146] open  {key} : Aiur.SourceValue MultiStark.F
[1147] open  {da} : Aiur.SourceValue MultiStark.F
[1148] open  {ad} : Aiur.SourceValue MultiStark.F
[1149] open  {out} : Aiur.SourceValue MultiStark.F
[1150] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[1151] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[1152] open  index : Refine.Canon idx
[1153] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1154] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1155] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1156] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1157] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1158] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1159] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1160] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1161] open (local)  a : kb.size < 2 ^ 40
[1162] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1163] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1164] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1165] open  klen : kb.size < 2 ^ 40
[1166] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1167] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1168] open  {spec} : Aiur.SourceValue MultiStark.F
[1169] open  {binding} : Aiur.SourceValue MultiStark.F
[1170] open  {cert} : Aiur.SourceValue MultiStark.F
[1171] open  ok : Refine.Aggr.FixedBinding.check s = true
[1172] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1173] open (local)  a : a ∈ calls
[1174] open  {od} : Aiur.SourceValue MultiStark.F
[1175] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1176] open (local)  a : a ∈ cl
[1177] open (local)  a : a ∈ cr
[1178] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1179] open  {kind} : Aiur.SourceValue MultiStark.F
[1180] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1181] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1182] open (local)  a : a ∈ external
[1183] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1184] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1185] open  valid : WireBridge.FixedChild.checkKey kb = true
[1186] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1187] open  {hv} : Aiur.SourceValue MultiStark.F
[1188] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1189] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1190] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1191] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1192] open  hh : Refine.RepShardHeaderList h B.headers hv
[1193] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1194] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1195] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1196] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1197] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1198] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1199] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1200] open  {mv} : Aiur.SourceValue MultiStark.F
[1201] open  {nv} : Aiur.SourceValue MultiStark.F
[1202] open  {z} : Aiur.SourceValue MultiStark.F
[1203] open  {l} : Aiur.SourceValue MultiStark.F
[1204] open  {f} : Aiur.SourceValue MultiStark.F
[1205] open  {input} : Aiur.SourceValue MultiStark.F
[1206] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1207] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1208] open  sample : Refine.Lenient.SampleBound 64 calls
[1209] open  hm : Refine.RepBatchMessageList h B.messages mv
[1210] open  hn : Refine.RepOpenedRound h B.pinned nv
[1211] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1212] open  {NA} : ℕ
[1213] open  {NV} : ℕ
[1214] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1215] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1216] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1217] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1218] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[1219] open  {dA} : Cryptix.CertiFRI.P3.Digest
[1220] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1221] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1222] open  hrA : kA.preprocessedCommit = some #[d₀]
[1223] open  hwA : kA.wireOk = true
[1224] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1225] open  hkey : node.1 = vkA
[1226] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1227] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1228] open  hne : dA ≠ d₀
[1229] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[1230] open  {ad} : StarkWire.Digest32Words
[1231] open  {od} : StarkWire.Digest32Words
[1232] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[1233] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1234] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[1235] open  hrV : kV.preprocessedCommit = some #[rootV]
[1236] open  hidxV : ap.verifyIdx = idxV
[1237] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1238] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1239] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[1240] open  {idxA} : ℕ
[1241] open  hrA : kA.preprocessedCommit = some #[rootA]
[1242] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[1243] open  hidxA : ap.aggrIdx = idxA
[1244] open  hkSize : vkA.size < 2 ^ 40
[1245] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1246] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1247] open (local)  a : a = b
[1248] open (local)  a : node.2.2.size < 2 ^ 40
[1249] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1250] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1251] open  hsize : node.2.2.size < 2 ^ 40
[1252] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1253] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1254] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[1255] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[1256] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1257] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1258] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1259] open  {m} : Aiur.Heap MultiStark.F
[1260] open  {n} : Aiur.Heap MultiStark.F
[1261] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1262] open  {v} : Aiur.SourceValue MultiStark.F
[1263] open  {a} : Aiur.Heap MultiStark.F
[1264] open  {b} : Aiur.Heap MultiStark.F
[1265] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1266] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1267] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1268] open  claims : Refine.Aggr.FixedClaims.check s = true
[1269] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1270] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1271] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1272] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1273] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1274] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1275] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1276] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1277] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1278] open  {sys} : Aiur.SourceValue MultiStark.F
[1279] open  {allowed} : Aiur.SourceValue MultiStark.F
[1280] open  {unit} : Aiur.SourceValue MultiStark.F
[1281] open  {mid} : Aiur.Heap MultiStark.F
[1282] open  {child} : Aiur.Heap MultiStark.F
[1283] open  {d} : Aiur.Heap MultiStark.F
[1284] open  {e} : Aiur.Heap MultiStark.F
[1285] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1286] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1287] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1288] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1289] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[1290] open  idx : Refine.Canon ap.aggrIdx
[1291] open  adOk : Refine.Aggr.WordsCanon ad
[1292] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[1293] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1294] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1295] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1296] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1297] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1298] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1299] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1300] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1301] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1302] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1303] open (local)  a : pb.size < 2 ^ 40
[1304] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1305] open  ok : Refine.Aggr.FixedComp.check s = true
[1306] open  steps : Refine.Aggr.FixedComp.Steps s
[1307] open  {c} : StarkWire.SysCircuit
[1308] open  {row} : Array ℕ
[1309] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1310] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1311] open  hw : Refine.StarkVerifier.CircuitWf c
[1312] open  {ctx} : CompressWrapPure.EvalCtx
[1313] open  {lch} : StarkWire.ExtGl
[1314] open  {fch} : StarkWire.ExtGl
[1315] open  {accp} : StarkWire.ExtGl
[1316] open  {naccp} : StarkWire.ExtGl
[1317] open  {alpha} : StarkWire.ExtGl
[1318] open  {inorm} : ℕ
[1319] open  {vm} : Aiur.SourceValue MultiStark.F
[1320] open  {vmn} : Aiur.SourceValue MultiStark.F
[1321] open  {vp} : Aiur.SourceValue MultiStark.F
[1322] open  {vpn} : Aiur.SourceValue MultiStark.F
[1323] open  {vs2} : Aiur.SourceValue MultiStark.F
[1324] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1325] open  {vpub} : Aiur.SourceValue MultiStark.F
[1326] open  {vf} : Aiur.SourceValue MultiStark.F
[1327] open  {vl} : Aiur.SourceValue MultiStark.F
[1328] open  {vt} : Aiur.SourceValue MultiStark.F
[1329] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1330] open  hfch : Refine.ExtOk fch
[1331] open  halpha : Refine.ExtOk alpha
[1332] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1333] open  code : Refine.Aggr.FixedDispatch.check s = true
[1334] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1335] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1336] open (local)  a : a ∈ child
[1337] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1338] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1339] open  sample : Refine.Lenient.SampleBound 64 cs
[1340] open  {blob} : List UInt8
[1341] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1342] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[1343] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1344] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1345] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1346] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1347] open  hfalse : ¬ExtStmt od
[1348] open (local)  kind : Bool
[1349] open (local)  d : StarkWire.Digest32Words
[1350] open (local)  a : (Refine.Aggr.FixedPair.context l).ctx.axioms = (Refine.Aggr.FixedPair.context o).ctx.axioms
[1351] open (local)  a : (Refine.Aggr.FixedPair.context l).root = (Refine.Aggr.FixedPair.context o).root
[1352] open (local)  a : (Refine.Aggr.FixedPair.context l).assumptions = (Refine.Aggr.FixedPair.context o).assumptions
[1353] open  {shape} : ℕ
[1354] open  hlo : 2 ≤ shape
[1355] open  hhi : shape ≤ 9
[1356] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[1357] open  ok : Refine.Aggr.FixedEntry.check s = true
[1358] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1359] open  {base} : ℕ
[1360] open  {ns} : StarkWire.SysNodeList
[1361] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1362] open  ok : Refine.Aggr.FixedEval.check s = true
[1363] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1364] open  i : ℕ
[1365] open  {f} : ℕ
[1366] open  hi : i < StarkWire.sysNodeListLen ns
[1367] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1368] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1369] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1370] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1371] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1372] open  samples : Refine.Lenient.SampleBound 64 cs
[1373] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1374] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1375] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1376] open  {start} : ℕ
[1377] open  {args} : StarkWire.NatList
[1378] open  {gv} : CompressWrapPure.ExtTriple
[1379] open  {vg0} : Aiur.SourceValue MultiStark.F
[1380] open  {vg1} : Aiur.SourceValue MultiStark.F
[1381] open  {vg2} : Aiur.SourceValue MultiStark.F
[1382] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1383] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1384] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1385] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1386] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1387] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1388] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1389] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1390] open  {i} : ℕ
[1391] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1392] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1393] open  hb : base < 2 ^ 32
[1394] open  hi : Refine.Canon i
[1395] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1396] open  {a} : Refine.Aggr.B2M16.Addr64
[1397] open  {expected} : Refine.Aggr.B2M16.Addr64
[1398] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1399] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[1400] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[1401] open  {tl} : StarkWire.U64List
[1402] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1403] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1404] open  {aA} : Refine.Aggr.B2M16.Addr64
[1405] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[1406] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1407] open  {lcount} : ℕ
[1408] open  {k} : ℕ
[1409] open  {inj} : CompressWrapPure.ExtTriple
[1410] open  {bv} : CompressWrapPure.ExtTriple
[1411] open  ok : Refine.Aggr.FixedLogup.check s = true
[1412] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1413] open  hlc : lcount < 2 ^ 16
[1414] open  hk1 : 1 ≤ k
[1415] open  hk : k ≤ 8
[1416] open  hgv : Refine.StarkVerifier.TripOk gv
[1417] open  lks : StarkWire.SysLookupList
[1418] open  {acc} : StarkWire.ExtGl
[1419] open  {j} : ℕ
[1420] open  {g} : ℕ
[1421] open  {rem} : ℕ
[1422] open  {p0} : StarkWire.ExtGl
[1423] open  {p1} : StarkWire.ExtGl
[1424] open  {p2} : StarkWire.ExtGl
[1425] open  {r0} : StarkWire.ExtGl
[1426] open  {r1} : StarkWire.ExtGl
[1427] open  {r2} : StarkWire.ExtGl
[1428] open  hacc : Refine.ExtOk acc
[1429] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1430] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1431] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1432] open  hg : g ≤ j
[1433] open  hr1 : 1 ≤ rem
[1434] open  hrk : rem ≤ k
[1435] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1436] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1437] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1438] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1439] open  hi : i < tbl.circuits.size
[1440] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1441] open  {base} : Aiur.SourceValue MultiStark.F
[1442] open  {zeros} : Aiur.SourceValue MultiStark.F
[1443] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1444] open  {md} : Aiur.SourceValue MultiStark.F
[1445] open  {lookup} : Aiur.SourceValue MultiStark.F
[1446] open  {nlk} : Aiur.SourceValue MultiStark.F
[1447] open  {k} : Aiur.SourceValue MultiStark.F
[1448] open  {mw} : Aiur.SourceValue MultiStark.F
[1449] open  {pw} : Aiur.SourceValue MultiStark.F
[1450] open  {ph} : Aiur.SourceValue MultiStark.F
[1451] open  {s2w} : Aiur.SourceValue MultiStark.F
[1452] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1453] open  atCircuit : C.toL[i]? = some c
[1454] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1455] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1456] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1457] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1458] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1459] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1460] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1461] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1462] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1463] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1464] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1465] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1466] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1467] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1468] open  a : i < StarkWire.sysNodeListLen ns
[1469] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1470] open  {S} : StarkWire.SysKey
[1471] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1472] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1473] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1474] open  {ids} : StarkWire.NatList
[1475] open  {circs} : StarkWire.SysCircuitList
[1476] open  {pis} : StarkWire.OptIdxList
[1477] open  {lds} : StarkWire.NatList
[1478] open  {accs} : StarkWire.ExtGlList
[1479] open  {s1} : StarkWire.OpenedRound
[1480] open  {s2} : StarkWire.OpenedRound
[1481] open  {q} : StarkWire.OpenedRound
[1482] open  {po} : StarkWire.PreprocessedOpt
[1483] open  {zeta} : StarkWire.ExtGl
[1484] open  {vc} : Aiur.SourceValue MultiStark.F
[1485] open  {va} : Aiur.SourceValue MultiStark.F
[1486] open  {v1} : Aiur.SourceValue MultiStark.F
[1487] open  {v2} : Aiur.SourceValue MultiStark.F
[1488] open  {vpo} : Aiur.SourceValue MultiStark.F
[1489] open  {vq} : Aiur.SourceValue MultiStark.F
[1490] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1491] open  {vlch} : Aiur.SourceValue MultiStark.F
[1492] open  {vfch} : Aiur.SourceValue MultiStark.F
[1493] open  {valpha} : Aiur.SourceValue MultiStark.F
[1494] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1495] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1496] open  _hc : Refine.RepNatList h ids vc
[1497] open  _hp : Refine.RepOptIdxList h pis vp
[1498] open  _hl : Refine.RepNatList h lds vl
[1499] open  _ha : Refine.RepExtList h accs va
[1500] open  _h1 : Refine.RepOpenedRound h s1 v1
[1501] open  _h2 : Refine.RepOpenedRound h s2 v2
[1502] open  _hpo : Refine.RepPrepOpt h po vpo
[1503] open  _hq : Refine.RepOpenedRound h q vq
[1504] open  _haccp : Refine.RepExt h accp vaccp
[1505] open  _hlch : Refine.RepExt h lch vlch
[1506] open  _hfch : Refine.RepExt h fch vfch
[1507] open  _halpha : Refine.RepExt h alpha valpha
[1508] open  _hzeta : Refine.RepExt h zeta vzeta
[1509] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1510] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1511] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1512] open  {lk} : Aiur.SourceValue MultiStark.F
[1513] open  {rk} : Aiur.SourceValue MultiStark.F
[1514] open  ok : Refine.Aggr.FixedPair.check s = true
[1515] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1516] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1517] open  {out} : StarkWire.Digest32Words
[1518] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1519] open (local)  a : child = Refine.Aggr.wordsV d
[1520] open (local)  a : Refine.Aggr.WordsCanon d
[1521] open (local)  a : Refine.Aggr.WordsCanon out
[1522] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1523] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[1524] open  vi : Refine.Canon ap.verifyIdx
[1525] open  ai : Refine.Canon ap.aggrIdx
[1526] open  auth : Refine.Aggr.WordsCanon ad
[1527] open  recursive : Bool
[1528] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1529] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[1530] open  hc : c.QueryBound Q
[1531] open  code : Refine.Aggr.FixedParent.check s = true
[1532] open  output : Refine.Aggr.WordsCanon od
[1533] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1534] open (local)  a : shape < 10
[1535] open (local)  a : 10 ≤ shape
[1536] open (local)  a : shape ≤ 12
[1537] open (local)  a : 13 ≤ shape
[1538] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1539] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1540] open  {H} : StarkWire.ShardHeaderList
[1541] open  {P} : StarkWire.OpenedRound
[1542] open  {pv} : Aiur.SourceValue MultiStark.F
[1543] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1544] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1545] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1546] open  hP : Refine.StarkVerifier.RepRound h P pv
[1547] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1548] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1549] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1550] open  {pins} : StarkWire.ExtGlListList
[1551] open  a : Refine.RepNatList h A av
[1552] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1553] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1554] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1555] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1556] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1557] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1558] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1559] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1560] open (local)  a : (CompressWrapPure.assertClosureWidthsLoop B.messages (WireBridge.fixedRomWidths tbl) 0).fst = 0
[1561] open  {c} : StarkWire.DigestBytesList
[1562] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1563] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1564] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1565] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1566] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1567] open (local)  a : a ∈ lc
[1568] open (local)  a : a ∈ rc
[1569] open  {vk} : Refine.Aggr.B2M16.Addr64
[1570] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1571] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[1572] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[1573] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1574] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1575] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1576] open  {out} : StarkWire.ByteList
[1577] open  {pb} : StarkWire.ByteList
[1578] open  {pre} : Refine.Range.Preamble
[1579] open  {c} : Aiur.Heap MultiStark.F
[1580] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1581] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1582] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[1583] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1584] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1585] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1586] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1587] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1588] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1589] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[1590] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1591] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[1592] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1593] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1594] open (local)  a : k.size < 2 ^ 40
[1595] open (local)  a : p.size < 2 ^ 40
[1596] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey k 18 = true
[1597] open (local)  {l} : StarkWire.ByteList
[1598] open (local)  {r} : StarkWire.ByteList
[1599] open (local)  {ls} : List StarkWire.ByteList
[1600] open (local)  {rs} : List StarkWire.ByteList
[1601] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[1602] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[1603] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1604] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1605] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1606] open  {bytes} : List StarkWire.ByteList
[1607] open  {xs} : List StarkWire.ByteList
[1608] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1609] open  nc : ¬Refine.Range.Collision64 xs
[1610] open  sub : bytes ⊆ xs
[1611] open (local)  {pb} : StarkWire.ByteList
[1612] open (local)  {pre} : Refine.Range.Preamble
[1613] open (local)  a : pb ∈ xs
[1614] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1615] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1616] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1617] open (local)  {out} : StarkWire.ByteList
[1618] open (local)  {bytes} : List StarkWire.ByteList
[1619] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[1620] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1621] open  {c} : StarkWire.U64List
[1622] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1623] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1624] open  width : StarkWire.u64ListLen c = 18
[1625] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1626] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1627] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1628] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1629] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1630] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1631] open  baseOk : base < 2 ^ 32
[1632] open  canon : Refine.Canon i
[1633] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1634] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1635] open  hit : tbl.circuits[i]? = some row
[1636] open  {zs} : StarkWire.NatList
[1637] open  ok : Refine.Aggr.FixedRoots.check s = true
[1638] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1639] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1640] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1641] open  hacc : Refine.RepExt h acc va
[1642] open  halpha : Refine.RepExt h alpha valpha
[1643] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[1644] open  ok : Refine.Aggr.FixedSamples.check cs = true
[1645] open  {st} : CompressWrapPure.ChallengerState
[1646] open  {ip} : Aiur.SourceValue MultiStark.F
[1647] open  {op} : Aiur.SourceValue MultiStark.F
[1648] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1649] open  a : ∀ c ∈ cs', c ∈ cs
[1650] open  a : Refine.Transcript.ChRep h st ip op
[1651] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[1652] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[1653] open (local)  a : j < k
[1654] open (local)  a : StarkWire.glLtPBytes (CompressWrapPure.chSample8 (Refine.Lenient.drawn st j)).word = 1
[1655] open (local)  a : j ≤ k
[1656] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[1657] open  {hd} : StarkWire.ShardHeader
[1658] open  {shard} : ℕ
[1659] open  {q} : StarkWire.ShardProof
[1660] open  {inp} : StarkWire.ByteList
[1661] open  {z0} : StarkWire.ExtGl
[1662] open  {qv} : Aiur.SourceValue MultiStark.F
[1663] open  {iv} : Aiur.SourceValue MultiStark.F
[1664] open  {lv} : Aiur.SourceValue MultiStark.F
[1665] open  {fv} : Aiur.SourceValue MultiStark.F
[1666] open  {zv} : Aiur.SourceValue MultiStark.F
[1667] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[1668] open  ood : Refine.Aggr.FixedShard.Ood s S
[1669] open  hSok : Refine.StarkVerifier.SysOk S
[1670] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[1671] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[1672] open  hHd : Refine.RepShardHeader h hd hv
[1673] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1674] open  hShard : shard < 2 ^ 32
[1675] open  hQ : Refine.RepProof h q qv
[1676] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1677] open  hInp : Refine.RepBytes h inp iv
[1678] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[1679] open  hLch : Refine.RepExt h lch lv
[1680] open  hFch : Refine.RepExt h fch fv
[1681] open  hZ0 : Refine.RepExt h z0 zv
[1682] open  hPins : Refine.RepExtListList h pins nv
[1683] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1684] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[1685] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[1686] open  hb : Refine.StarkVerifier.Bounded cs
[1687] open  hsamp : Refine.Lenient.SampleBound fuel cs
[1688] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[1689] open  {acc} : Aiur.SourceValue MultiStark.F
[1690] open  a : calls ⊆ cs
[1691] open  a : Refine.RepShardHeaderList h B.headers hv
[1692] open  a : Refine.RepProofList h B.proofs pv
[1693] open  a : Refine.RepOpenedRound h B.pinned nv
[1694] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[1695] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[1696] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[1697] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[1698] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[1699] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[1700] open  {active} : StarkWire.SysCircuitList
[1701] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[1702] open  ha : Refine.RepNatList h ids idv
[1703] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[1704] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[1705] open  hp : Refine.RepExtListList h pins pv
[1706] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1707] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[1708] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[1709] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1710] open  {d} : ℕ
[1711] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[1712] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[1713] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1714] open (local)  a : cs ∈ traces
[1715] open (local)  ⦃a⦄ : StarkWire.ByteList
[1716] open (local)  a : a ∈ bytes
[1717] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[1718] open (local)  a : rn ∈ recNodes
[1719] open (local)  a : rn.2.2.size < 2 ^ 40
[1720] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[1721] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[1722] open (local)  a : cs ∈ sum.traces
[1723] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[1724] open (local)  a : lf ∈ sum.leaves
[1725] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[1726] open (local)  a : rn ∈ sum.recNodes
[1727] open (local)  ex : StarkWire.Digest32Words
[1728] open (local)  a : ex ∈ sum.externals
[1729] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[1730] open  hsome : read n = some step
[1731] open  hne : step.od ≠ od
[1732] open  hnone : read n = none
[1733] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[1734] open  vkA : ByteArray
[1735] open  blob : List UInt8
[1736] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[1737] open  od : StarkWire.Digest32Words
[1738] open  hread : read n = some step
[1739] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[1740] open  hod : step.od = od
[1741] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[1742] open (local)  a : blob' = blob
[1743] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[1744] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[1745] open (local)  a : nL.1 = vkA
[1746] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[1747] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[1748] open (local)  a : nR.1 = vkA
[1749] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[1750] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[1751] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[1752] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[1753] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[1754] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[1755] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[1756] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[1757] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[1758] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[1759] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[1760] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[1761] open  {d} : Ix.Cert.IxVMBridge.Digest8
[1762] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor idxV d node.2.1
[1763] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[1764] open  {cd} : StarkWire.Digest32Words
[1765] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[1766] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[1767] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1768] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[1769] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[1770] open  hs : kA.toPinnedSystem = some sysA
[1771] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[1772] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1773] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1774] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[1775] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[1776] open (local)  a : c ∈ cs
[1777] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[1778] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[1779] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[1780] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[1781] open  {P} : Cryptix.CertiFRI.Stark.Profile
[1782] open  {balance} : Bool
[1783] open  {plain} : Bool
[1784] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[1785] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1786] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[1787] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[1788] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1789] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[1790] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[1791] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1792] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[1793] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[1794] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[1795] open  a : i < 65536
[1796] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[1797] open  a : Refine.RepShardHeader h hd hv
[1798] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[1799] open  a : Refine.RepProof h q pv
[1800] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[1801] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[1802] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[1803] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[1804] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[1805] open  a : Refine.RepExtListList h pins nv
[1806] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[1807] open  ok : Refine.Aggr.FixedWeights.check s = true
[1808] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[1809] open  count : Refine.Canon tbl.circuits.size
[1810] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[1811] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[1812] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[1813] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[1814] open  {maxDepth} : ℕ
[1815] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[1816] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[1817] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[1818] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[1819] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1820] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1821] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[1822] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1823] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[1824] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1825] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[1826] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[1827] open (local)  d8 : Ix.Cert.IxVMBridge.Digest8
[1828] open (local)  rom : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1829] open (local)  rows : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[1830] open (local)  heap : Aiur.Heap Ix.Cert.MultiStark.Fp
[1831] open (local)  a : rom.Valid
[1832] open (local)  a : rom.entries.length ≤ rowCap
[1833] open (local)  a : rows.length ≤ rowCap
[1834] open (local)  a : Aiur.HeapInROM (pcV.cert.compiled.traceROM rom) heap
[1835] open (local)  a : (pcV.cert.compiled.traceROM rom).Valid
[1836] open (local)  a : Aiur.Generic.OpenSource.EvalFnBounded l.prepared.environment.source.world (Ix.Cert.ProgramBridge.depthCallBound pcV.cert rows.length) l.entry ((fun d => List.map Aiur.Value.field (List.ofFn d)) d8) [] (Aiur.Value.tuple []) heap
[1837] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[1838] open (local)  a : kv ∈ p.consts
[1839] open (local)  a : kv ∈ p.blobs
[1840] open (local)  a : kv ∈ p.roles
[1841] open (local)  a : kv ∈ p.trees
[1842] open (local)  a : kv ∈ p.advice
[1843] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1844] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[1845] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[1846] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1847] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1848] open (local)  {ap} : AggregatePure.AllowedParams
[1849] open (local)  {w} : AggregatePure.ChildProofWitness
[1850] open (local)  {dig} : StarkWire.Digest32Words
[1851] open (local)  a : AggregateSpec.TreeUsesChild t w
[1852] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[1853] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[1854] open  {blob} : ByteArray
[1855] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[1856] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[1857] open  {allow} : StarkWire.ByteList
[1858] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[1859] open  canonical : CompressWrapSpec.ValidBytes allow
[1860] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[1861] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[1862] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1863] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[1864] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[1865] open  {ko} : Cryptix.CertiFRI.P3.Digest
[1866] open  {cp} : ByteArray × ByteArray
[1867] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[1868] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[1869] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[1870] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[1871] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[1872] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[1873] open (local)  a : cb.size < 2 ^ 35
[1874] open (local)  a : n.2.1.size < 2 ^ 35
[1875] open (local)  a : have hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p.claim;
hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.eval ∨ hdr.kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1876] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1877] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.contains
[1878] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk p.claim
[1879] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[1880] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 10 ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 11
[1881] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim
[1882] open (local)  a : evalLeaves = []
[1883] open (local)  a : pCtx.hasAxioms = true
[1884] open (local)  a : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ env.consts
[1885] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1886] open (local)  a : c₀ ∈ block
[1887] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[1888] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[1889] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[1890] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[1891] open (local)  a : seeds = []
[1892] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[1893] open (local)  a : a ∈ seeds
[1894] open (local)  a : ((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv) ∧ IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained p.claim ∨ (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[1895] open (local)  refClaim : ByteArray
[1896] open (local)  refRoleBytes : ByteArray
[1897] open (local)  refConstBytes : ByteArray
[1898] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[1899] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[1900] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1901] open (local)  a : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refClaim
[1902] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[1903] open (local)  a : ∀ (seeds : List IxCCAiur.IxVM.Wire.Addr64), IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr seeds → IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) ∈ seeds
[1904] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[1905] open  {entryA} : String
[1906] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[1907] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1908] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[1909] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[1910] open  {pkgBytesV} : ByteArray
[1911] open  {srcBytesV} : ByteArray
[1912] open  {pinnedPkgV} : ByteArray
[1913] open  {pinnedVkV} : ByteArray
[1914] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[1915] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[1916] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[1917] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[1918] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[1919] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1920] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1921] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[1922] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[1923] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[1924] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[1925] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[1926] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[1927] open (local)  {tbl} : List ByteArray
[1928] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[1929] open (local)  t : AggregatePure.AggrTreeWitness
[1930] open (local)  a : t.rootStep = w
[1931] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[1932] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[1933] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[1934] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[1935] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[1936] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1937] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[1938] open (local)  dd : Ix.Cert.IxVMBridge.Digest8
[1939] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[1940] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[1941] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[1942] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[1943] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[1944] open (local)  tbl : List ByteArray
[1945] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[1946] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[1947] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[1948] open  view : IxVM.Refinement.View
[1949] open  hashedBlobs : List ByteArray
[1950] open  refs : List ByteArray
[1951] open  b₀ : Address
[1952] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[1953] open  Dep : Address → Address → Prop
[1954] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dd).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract V (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[1955] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1956] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[1957] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[1958] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[1959] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[1960] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[1961] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[1962] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1963] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1964] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[1965] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1966] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[1967] open  {ap} : AggregatePure.AllowedParams
[1968] open  {root} : Cryptix.CertiFRI.P3.Digest
[1969] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[1970] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[1971] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[1972] open  hr : k.preprocessedCommit = some #[root]
[1973] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1974] open (local)  a : kind = 1
[1975] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[1976] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[1977] open  {s} : AggregatePure.AggrStepWitness
[1978] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[1979] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1980] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[1981] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1982] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[1983] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[1984] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[1985] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[1986] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[1987] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[1988] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[1989] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1990] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1991] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1992] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[1993] open (local)  s : AggregatePure.AggrStepWitness
[1994] open (local)  a : raw m = some s
[1995] open (local)  idxV : ℕ
[1996] open (local)  blob : ByteArray
[1997] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[1998] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[1999] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[2000] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[2001] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[2002] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[2003] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[2004] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[2005] open  {sourceV} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[2006] open  {entryV} : String
[2007] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV
[2008] open  hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV pcV.cert
[2009] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip sourceV entryV groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[2010] open  {ι} : Type
[2011] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[2012] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[2013] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[2014] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[2015] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[2016] open  {κ} : ℕ → ℕ → ℝ
[2017] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[2018] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[2019] open  {A} : Type
[2020] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2021] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[2022] open  {W} : ι → ℕ
[2023] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[2024] open  hcl : Class A adv root
[2025] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[2026] open  depth : ℕ
[2027] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2028] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[2029] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[2030] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[2031] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2032] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2033] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2034] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2035] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[2036] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[2037] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[2038] open (local)  i : Bool
[2039] open (local)  a : Ix.Cert.Aggr.RecursionPinned.familyIdx kA kV m = some i
[2040] open  {pkgBytesF} : ByteArray
[2041] open  {srcBytesF} : ByteArray
[2042] open  {pinnedPkgF} : ByteArray
[2043] open  {pinnedVkF} : ByteArray
[2044] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[2045] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[2046] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[2047] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2048] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2049] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2050] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2051] open  hsysO : keyO.toSystem = some sysO
[2052] open  hckO : keyO.check = true
[2053] open  hwO : keyO.wireOk = true
[2054] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[2055] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[2056] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2057] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2058] open (local)  WF : ℕ
[2059] open (local)  WO : ℕ
[2060] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[2061] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2062] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[2063] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[2064] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2065] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2066] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[2067] open (local)  WI : Bool → ℕ
[2068] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2069] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2070] open  {vkBytesO} : ByteArray
[2071] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2072] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2073] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2074] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2075] open  hsrcO : LO.base.source = prepO.environment.source
[2076] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2077] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2078] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2079] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2080] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2081] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2082] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[2083] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[2084] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2085] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2086] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2087] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2088] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2089] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2090] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2091] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2092] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2093] open  vkDigest : Address
[2094] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2095] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2096] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2097] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2098] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2099] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2100] open (local)  b : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × List Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2101] open (local)  target : Aiur.Circuit.Chip IxCC.AiurBackend.FibCert.G✝
[2102] open (local)  a : IxCC.AiurBackend.FibCert.fibGenericArtifact.system.findChip? { channel := "Prog::main0", args := wires, result := output }.channel = some target
[2103] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2104] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2105] open (local)  i : Fin 7
[2106] open (local)  i : Fin (7 + 1)
[2107] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2108] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2109] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2110] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2111] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2112] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2113] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2114] open  {NS} : ℕ
[2115] open  hS : setup.QueryBound NS
[2116] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[2117] open  root : K × A → Node
[2118] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2119] open  hcol : Refine.Range.Collision64 xs
[2120] open (local)  a : e₁.fst = e₂.fst
[2121] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true
[2122] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2123] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2124] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2125] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2126] open  hlen : cb.size < 2 ^ 35
[2127] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2128] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2129] open (local)  a : x = vkA
[2130] open (local)  a : x = cb
[2131] open  {leafOd} : StarkWire.Digest32Words
[2132] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2133] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2134] open  hfit : leafNode.2.2.size < 2 ^ 40
[2135] open  hknow : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV leafNode
[2136] open (local)  a : ∀ (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv), IxCCAiur.IxVM.claimStoreFrontier p.index (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w0 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w1 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w2 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w3 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w4 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w5 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w6 (IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 d).w7 = some (rt, st) → IxCCAiur.IxVM.ConditionalSound.ShardedLeafContract Ix.Kernel.VSet (IxCCAiur.IxVM.ClaimVerify.validatorAllowsNativePrims (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator) rt st
[2137] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2138] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr
[2139] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2140] open (local)  a : (read m).isSome = true
[2141] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2142] open (local)  {d} : ℕ
[2143] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2144] open (local)  {od} : StarkWire.Digest32Words
[2145] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2146] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2147] open  {bytesV} : ByteArray
[2148] open  {equationsV} : Json
[2149] open  {rootsV} : List String
[2150] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2151] open  {limitsV} : Ix.Kernel.Admission.Limits
[2152] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2153] open  {frV} : IxCC.AiurBackend.Driver.Front
[2154] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2155] open  {envV?} : Option IxCC.Ixon.V3.Env
[2156] open  {rootIdxV} : ℕ
[2157] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2158] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2159] open  {fuelEraseV} : Bool
[2160] open  {fuelEraseMinV} : ℕ
[2161] open  {deadFieldEraseV} : Bool
[2162] open  {constFoldV} : Bool
[2163] open  {partialEvalTargetedV} : Bool
[2164] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2165] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[2166] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2167] open  {manifestRootV} : IxCC.Src.CId
[2168] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2169] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2170] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))
[2171] open  {bindSlopeV} : ℕ
[2172] open  {bindSlackV} : ℕ
[2173] open  {maxDepthV} : ℕ
[2174] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2175] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2176] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2177] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2178] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2179] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2180] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2181] open  hsysA : kA.toPinnedSystem = some sysA
[2182] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2183] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[2184] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[2185] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[2186] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[2187] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[2188] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2189] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2190] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2191] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[2192] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2193] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2194] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[2195] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[2196] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2197] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[2198] open (local)  {fslots} : ℕ
[2199] open (local)  {slots} : ℕ
[2200] open (local)  {width} : ℕ
[2201] open (local)  _hfslots : 32 ≤ fslots
[2202] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2203] open (local)  _hwidth : 32 ≤ width
[2204] open (local)  {W_aux} : Type
[2205] open (local)  [inst] : Fintype W_aux
[2206] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2207] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2208] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2209] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[2210] open (local)  {Q} : ℕ
[2211] open (local)  {NvF} : ℕ
[2212] open (local)  {NvV} : ℕ
[2213] open (local)  {NvA} : ℕ
[2214] open (local)  {NvO} : ℕ
[2215] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2216] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2217] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2218] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2219] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2220] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2221] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2222] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2223] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2224] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2225] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2226] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2227] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2228] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2229] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2230] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2231] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2232] open (local)  m : ℕ
[2233] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2234] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2235] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2236] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2237] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2238] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2239] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[2240] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2241] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2242] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2243] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2244] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2245] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2246] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2247] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2248] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2249] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2250] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2251] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2252] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2253] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2254] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2255] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2256] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2257] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2258] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2259] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2260] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2261] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2262] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2263] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2264] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2265] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2266] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2267] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2268] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2269] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2270] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2271] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2272] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2273] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2274] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2275] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2276] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2277] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2278] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2279] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2280] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2281] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[2282] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2283] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2284] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2285] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2286] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2287] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2288] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2289] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2290] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2291] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2292] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2293] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2294] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2295] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2296] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[2297] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2298] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2299] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2300] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2301] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.digestWordsOfDigest8 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2302] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2303] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2304] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2305] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2306] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2307] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2308] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2309] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2310] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2311] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2312] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2313] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2314] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2315] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2316] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l
[2317] open  {rA} : Cryptix.CertiFRI.P3.Digest
[2318] open  hkey : kA.preprocessedCommit = some #[rA]
[2319] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2320] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2321] open (local)  a : x = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[2322] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2323] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2324] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2325] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2326] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2327] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2328] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2329] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2330] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2331] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2332] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[2333] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2334] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2335] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2336] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2337] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[2338] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2339] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2340] open  hwO : keyO.key.wireOk = true
[2341] open  hrwO : keyO.randomizerWidth < 65536
[2342] open  hmlO : keyO.minLogDegree < 65536
[2343] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2344] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[2345] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2346] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2347] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[2348] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2349] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2350] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2351] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[2352] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2353] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2354] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[2355] open (local)  a : keyO.toSystem = some sysO
[2356] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2357] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2358] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2359] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2360] open  Vview : IxVM.Refinement.View
[2361] open  seeds : List Address
[2362] open  AxHolds : Address → Address → Prop
[2363] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2364] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2365] open  LiteralClassOf : Address → Address → Prop
[2366] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2367] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2368] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2369] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2370] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2371] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2372] open  shardCount : ℕ → ℕ
[2373] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2374] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2375] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2376] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2377] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[2378] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2379] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2380] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[2381] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2382] open  {rejectInactive} : Bool
[2383] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2384] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2385] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2386] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2387] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2388] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2389] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2390] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => (Cryptix.CertiFRI.P3.Wire.compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyO default).compactShape cp.1 cp.2).preamble) preparedA argsOf execChildren kA kV) κ
[2391] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2392] open  {view} : IxVM.Refinement.View
[2393] open  {hashedBlobs} : List ByteArray
[2394] open  {refs} : List ByteArray
[2395] open  {b₀} : Address
[2396] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2397] open  {Dep} : Address → Address → Prop
[2398] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[2399] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2400] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterInnerWitnessedRel (fun cp => Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2)) preparedA argsOf execChildren kA kV) κ
[2401] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2402] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2403] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2404] open (local)  i : Fin 0
[2405] open (local)  predKey : ByteArray
[2406] open (local)  hsz : predKey.size < 2 ^ 64
[2407] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2408] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) = Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.fixedHop predKey hsz
[2409] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2410] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0 → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2411] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0)
[2412] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 0 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 0)) pins preparedA argsOf execChildren kA kV) κ
[2413] open (local)  a : Class A (fun ko => adv (specFinal.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode.finalHop p.1 (output p.2)
[2414] open (local)  vkDig : Fin (0 + 1) → ByteArray
[2415] open (local)  cb : Fin (0 + 1) → ByteArray
[2416] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 0)).toCompressWrapNarrowHop.base
[2417] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 0
[2418] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2419] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 0 kA kV n
[2420] open (local)  a : (hops (Fin.last 0)).isTransparent = true
[2421] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2422] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2423] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2424] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7 → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2425] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7)
[2426] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap 7 rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last 7)) pins preparedA argsOf execChildren kA kV) κ
[2427] open (local)  vkDig : Fin (7 + 1) → ByteArray
[2428] open (local)  cb : Fin (7 + 1) → ByteArray
[2429] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last 7)).toCompressWrapNarrowHop.base
[2430] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode 7
[2431] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2432] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf 7 kA kV n
[2433] open (local)  a : (hops (Fin.last 7)).isTransparent = true
[2434] open  {m} : ℕ
[2435] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2436] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2437] open (local)  i : Fin m
[2438] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2439] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2440] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)
[2441] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specFinal.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV) κ
[2442] open (local)  vkDig : Fin (m + 1) → ByteArray
[2443] open (local)  cb : Fin (m + 1) → ByteArray
[2444] open (local)  R_final : Ix.Cert.ProgramBridge.Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base
[2445] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m
[2446] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2447] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractLeaf m kA kV n
[2448] open (local)  a : (hops (Fin.last m)).isTransparent = true
[2449] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2450] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2451] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2452] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2453] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2454] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2455] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2456] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2457] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2458] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2459] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2460] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2461] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2462] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2463] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2464] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2465] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2466] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2467] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2468] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2469] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2470] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2471] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2472] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2473] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2474] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2475] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2476] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2477] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2478] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2479] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2480] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2481] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2482] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2483] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2484] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2485] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2486] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2487] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2488] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2489] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2490] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2491] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2492] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2493] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2494] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2495] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2496] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2497] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2498] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2499] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2500] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2501] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2502] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2503] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2504] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2505] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2506] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2507] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2508] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2509] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2510] open (local)  {Nv} : ℕ
[2511] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2512] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2513] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2514] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2515] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[2516] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2517] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d8, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d8] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d8
[2518] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2519] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2520] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2521] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2522] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2523] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2524] open  {q} : ℕ
[2525] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2526] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2527] open  {δ} : ℝ
[2528] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2529] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[2530] open  {q'} : ℕ
[2531] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2532] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2533] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2534] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2535] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2536] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2537] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2538] open  {budget} : ℕ
[2539] open  {κ} : ℝ
[2540] open  {ε} : ℝ
[2541] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2542] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2543] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2544] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2545] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2546] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2547] open  cost : c.total q ≤ n
[2548] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2549] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2550] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2551] open  loss : δ + ε ≤ κ
[2552] open (local)  a : j ≥ i
[2553] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[2554] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2555] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2556] open (local)  q' : ℕ
[2557] open (local)  δ : ℝ
[2558] open (local)  a : δ < 1
[2559] open  m : ℕ
[2560] open  hm2 : 2 ≤ m
[2561] open  hdvd : m ∣ 2 ^ 32
[2562] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2563] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2564] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2565] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2566] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2567] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2568] open  queries : n ^ 2 ≤ 2 ^ 125
[2569] open  err : δ < 1 / 512
[2570] open (local)  q : ℕ
[2571] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2572] open  V : Type u_1
[2573] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[2574] open  {args} : Ix.Cert.IxVMBridge.Digest8 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2575] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2576] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2577] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2578] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2579] open  fixed : cL.sys.FixedOk
[2580] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[2581] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2582] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2583] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2584] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2585] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2586] open  cap : n ≤ 2 ^ 64
[2587] open  costL : cL.total Q ≤ n
[2588] open  costO : cO.total Q ≤ n
[2589] open  d : Ix.Cert.IxVMBridge.Digest8
[2590] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2591] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2592] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2593] open  queries : n ^ 2 ≤ 2 ^ 127
[2594] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2595] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2596] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2597] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2598] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2599] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2600] open  cap : n ^ 2 ≤ 2 ^ 123
[2601] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2602] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2603] open  queries : n ≤ 2 ^ 61
[2604] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2605] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2606] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2607] open  fixed : c.sys.FixedOk
[2608] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[2609] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2610] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2611] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2612] open  fit : c.Fits budget
[2613] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2614] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2615] open  cost : c.total budget ≤ n
[2616] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2617] open  err : κ < 1 / 512
[2618] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2619] open  cost : c.total Q ≤ n
[2620] open  {tot} : ℝ
[2621] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2622] open  hsys : key.toPinnedSystem = some c.sys
[2623] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2624] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2625] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2626] open  queries : n ≤ 2 ^ 60
[2627] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2628] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2629] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2630] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2631] open  PO : Cryptix.CertiFRI.Stark.Profile
[2632] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[2633] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[2634] open  hwO : kO.wireOk = true
[2635] open  hckO : kO.check = true
[2636] open  hksO : kO.toSystem = some sysO
[2637] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2638] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2639] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2640] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2641] open  hmO : outerProg.Matches prepO
[2642] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2643] open  hfindO : prepO.find? outerProg.entry = some selO
[2644] open  hresO : selO.resolved.name = outerProg.entry
[2645] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2646] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2647] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2648] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2649] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2650] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2651] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2652] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2653] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2654] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2655] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2656] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2657] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2658] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2659] open  hwO : kO.key.wireOk = true
[2660] open  hrwO : kO.randomizerWidth < 65536
[2661] open  hmlO : kO.minLogDegree < 65536
[2662] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2663] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2664] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[2665] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2666] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2667] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2668] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2669] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2670] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2671] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2672] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2673] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2674] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2675] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2676] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2677] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2678] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2679] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2680] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2681] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2682] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2683] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2684] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2685] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2686] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2687] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2688] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2689] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2690] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2691] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2692] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2693] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2694] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2695] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2696] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2697] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2698] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[2699] open  preO : Cryptix.CertiFRI.Stark.Preset
[2700] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[2701] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[2702] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2703] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2704] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2705] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2706] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2707] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2708] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2709] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2710] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2711] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2712] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[2713] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[2714] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2715] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2716] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2717] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2718] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2719] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2720] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2721] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2722] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2723] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2724] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2725] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2726] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2727] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2728] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2729] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2730] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2731] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2732] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2733] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2734] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((Ix.Cert.MultiStark.Pinned.aiurProfile keyF).bounds.shards + 1)) (adv p) WF
[2735] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2736] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2737] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2738] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2739] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2740] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2741] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2742] open  {extNames} : Fin (m + 1) → String
[2743] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2744] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2745] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2746] open  vkDig : Fin (m + 1) → ByteArray
[2747] open  cb : Fin (m + 1) → ByteArray
[2748] open  hvk0 : (vkDig 0).size = 32
[2749] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2750] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2751] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2752] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2753] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2754] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2755] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2756] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2757] open (local)  i : Fin (m + 1)
[2758] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig i ++ (AddressV05.blake3Pure (cb i)).hash
[2759] open (local)  a : cb = cb✝ i
[2760] open  {fuels} : Fin k → ℕ
[2761] open  {extNames} : Fin k → String
[2762] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2763] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2764] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[2765] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[2766] open  vkDig : Fin k → ByteArray
[2767] open  cb : Fin k → ByteArray
[2768] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[2769] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[2770] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2771] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[2772] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digestValue Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digestValue (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2773] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2774] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[2775] open (local)  i : Fin k
[2776] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2777] open (local)  i : Fin 3
[2778] open (local)  i : Fin (3 + 1)
[2779] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2780] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[2781] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2782] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2783] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2784] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2785] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2786] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[2787] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[2788] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[2789] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[2790] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[2791] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[2792] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2793] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2794] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2795] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2796] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2797] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2798] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2799] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2800] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2801] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2802] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2803] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[2804] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2805] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2806] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2807] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2808] open (local)  a : Refine.EndToEnd.NonVacuityWitnesses.s6ReferenceVkDigest = Refine.EndToEnd.NonVacuityWitnesses.handwrittenIxvmVkDigest
[2809] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2810] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2811] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[2812] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2813] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[2814] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[2815] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[2816] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2817] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[2818] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[2819] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2820] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2821] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[2822] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2823] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2824] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[2825] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[2826] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2827] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[2828] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[2829] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2830] open  cps : Fin (m + 1) → ByteArray × ByteArray
[2831] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[2832] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[2833] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[2834] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[2835] open  hbV : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = Except.ok ⟨idV, pcV⟩
[2836] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 1710
[2837] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[2838] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744
[2839] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) idxV lf.2
[2840] open (local)  a : rom.entries.length ≤ 2 ^ 39
[2841] open (local)  a : rows.length ≤ 2 ^ 39
[2842] open  hsz : key.size < 2 ^ 64
[2843] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[2844] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[2845] open  key : ByteArray
[2846] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2847] open  hm : Refine.Outer.NarrowCW.Matches prep
[2848] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[2849] open  hsrc : LO.base.source = prep.environment.source
[2850] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[2851] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[2852] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2853] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2854] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2855] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[2856] open  reserved : Ix.Cert.IxVMBridge.Digest8
[2857] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[2858] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[2859] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2860] open  a : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2861] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[2862] open (local)  i : Fin 8
[2863] open  {predKey} : ByteArray
[2864] open  hsz : predKey.size < 2 ^ 64
[2865] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2866] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[2867] open  hsrc : L.base.source = prep.environment.source
[2868] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[2869] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[2870] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[2871] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[2872] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2873] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[2874] open  hname : R.name = sel.resolved.name
[2875] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[2876] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[2877] open  hargs : R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
[2878] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[2879] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2880] open  hm : Refine.Outer.NarrowRec.Matches prepared
[2881] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2882] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2883] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2884] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[2885] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2886] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[2887] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[2888] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[2889] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[2890] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls
[2891] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[2892] open  h64 : Refine.Lenient.SampleBound 64 calls
[2893] open  cb₀ : ByteArray
[2894] open  hcb₀ : cb₀.size < 2 ^ 35
[2895] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[2896] open (local)  a : cb = cb₀
[2897] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[2898] open  hm : Refine.Outer.NarrowCW.Matches prepared
[2899] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[2900] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2901] open  vkDig₀ : ByteArray
[2902] open  hvk32 : vkDig₀.size = 32
[2903] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[2904] open (local)  a : x = Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash
[2905] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[2906] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls
[2907] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[2908] open (local)  a : Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList)))) = Ix.Cert.AiurCompression.compressWrapPreimage (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)))) (Vector.toList (Blake3.Pure.digest (CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList))))
[2909] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes predKey.data.toList)
[2910] open (local)  a : CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb.data.toList) = CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes cb₀.data.toList)
[2911] open  {x} : MultiStark.F
[2912] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[2913] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[2914] open (local)  a : ZMod.val x = 0
[2915] open  {ms} : StarkWire.BatchMessageList
[2916] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[2917] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[2918] open  {ws} : StarkWire.NatList
[2919] open  {wv} : Aiur.SourceValue MultiStark.F
[2920] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[2921] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[2922] open  weights : Refine.RepNatList h ws wv
[2923] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[2924] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[2925] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[2926] open  {name} : String
[2927] open  {args} : List (Aiur.SourceValue MultiStark.F)
[2928] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[2929] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[2930] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[2931] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[2932] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2933] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2934] open  {kb'} : ByteArray
[2935] open  {cb'} : ByteArray
[2936] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[2937] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[2938] open  {r0} : ℕ
[2939] open  {r1} : ℕ
[2940] open  {r2} : ℕ
[2941] open  {r3} : ℕ
[2942] open  {r4} : ℕ
[2943] open  {r5} : ℕ
[2944] open  {r6} : ℕ
[2945] open  {r7} : ℕ
[2946] open  {s0} : ℕ
[2947] open  {s1} : ℕ
[2948] open  {s2} : ℕ
[2949] open  {s3} : ℕ
[2950] open  {s4} : ℕ
[2951] open  {s5} : ℕ
[2952] open  {s6} : ℕ
[2953] open  {s7} : ℕ
[2954] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[2955] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[2956] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[2957] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[2958] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[2959] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[2960] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2961] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[2962] open (local)  a : k.toPinnedSystem = some S
[2963] open  {dV} : StarkWire.Digest32Words
[2964] open  {dA} : StarkWire.Digest32Words
[2965] open  {len} : ℕ
[2966] open  {rowsK} : ℕ
[2967] open  {rowsP} : ℕ
[2968] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[2969] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2970] open  hkb : kb.size ≤ 8 * rowsK + 7
[2971] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[2972] open  hpb : pb.size ≤ 8 * rowsP + 7
[2973] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[2974] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[2975] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[2976] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[2977] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
