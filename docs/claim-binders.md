# Claim binder inventory

564 theorems, 33745 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked` — 1–31
* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked` — 1–8, 32–34, 10–12, 35–37, 15–16, 38, 18–19, 39–41, 21–30, 42
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128` — 43, 5, 44–46, 23, 47, 25–27, 48–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128` — 43, 5, 44–46, 23, 47, 25–27, 48–50, 54, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128` — 43, 5, 44–46, 23, 47, 25–27, 48–50, 55, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128` — 43, 5, 44–46, 23, 47, 25–27, 48–50, 56, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128` — 43, 5, 44–46, 23, 47, 25–27, 48–50, 57, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128` — 43, 5, 44–46, 23, 47, 25–27, 48–50, 58–60, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128` — 43, 5, 44–45, 61, 46, 23, 47, 25–27, 48–50, 62, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128` — 43, 5, 44–46, 23, 47, 25–27, 48–50, 63, 59–60, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128` — 43, 5, 44–45, 61, 46, 23, 47, 25–27, 48–50, 64, 52–53
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23` — 65–101
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23` — 65–88, 102–105, 93–101
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 106–129, 6, 130–154, 151–152, 155–156, 154, 151–152, 157
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 106–129, 6, 130–131, 158, 134–154, 151–152, 155–156, 154, 151–152, 157
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 106–111, 113–119, 121–129, 6, 130–131, 158–159, 135–140, 160, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 108–111, 113–117, 124–129, 161, 6, 130–133, 159, 135, 162, 137–140, 163, 142–147, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs` — 164
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true` — none
* `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` — 165–193, 26, 194–206
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone` — 207–212, 43, 5, 44–46, 23, 47, 25–27, 48–50, 213–228, 228, 228–229, 214, 230–232, 214, 233–235, 214, 233, 236–238, 214, 239–241
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone` — 207–211, 242, 43, 5, 44–45, 61, 46, 23, 47, 25–27, 48–50, 243, 214–221, 223–226, 214, 230, 244, 222, 231–232, 214, 233–235, 214, 233, 245–246, 214, 233–235, 214, 233, 245, 214, 247–251, 222, 252–257, 227–228, 228, 228–229, 214, 258, 231, 259, 214, 233–235, 214, 233, 260–301, 100–101, 274–289, 302, 292, 303–304, 293–301, 305–314, 277–278, 280, 315–319, 297, 320–334, 314, 277–278, 280, 335–337, 318, 338, 297, 320, 339–345, 326, 346, 328–334, 314, 277–278, 280, 347–349, 318, 350, 297, 320, 351–355, 344–345, 274–284, 356–358, 288, 359, 290–295, 360, 297, 361–365, 101, 274–284, 356–358, 288, 359, 366, 292, 303–304, 293–295, 360, 297, 361–364, 274–284, 356–357, 367, 288, 368, 290–295, 360, 297, 369–372, 365, 101, 274–284, 356–357, 367, 288, 368, 366, 292, 303–304, 293–295, 360, 297, 369–372, 274–284, 356, 286–297, 373–376, 100–101, 274–284, 356, 286–289, 302, 292, 303–304, 293–297, 373–376, 274–284, 356, 286–297, 377–380, 100–101, 274–284, 356, 286–289, 302, 292, 303–304, 293–297, 377–380
* `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional` — 381–382, 167, 383–385, 171–188, 386–388, 192, 389, 26, 194–203, 390, 205–206
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone` — 391, 208–209, 392–396, 1–3, 397, 19, 398, 21, 399–402, 171–175, 403–409, 192, 410, 26–27, 49, 411–413
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone` — 391, 208–209, 414, 305–314, 277–278, 280, 315–319, 297, 320–334, 314, 277–278, 280, 335–337, 318, 338, 297, 320, 339–345, 326, 346, 328–334, 314, 277–278, 280, 347–349, 318, 350, 297, 320, 351–355, 344–345, 274–284, 356–358, 288, 359, 290–295, 360, 297, 361–365, 101, 274–284, 356–358, 288, 359, 366, 292, 303–304, 293–295, 360, 297, 361–364, 274–284, 356–357, 367, 288, 368, 290–295, 360, 297, 369–372, 365, 101, 274–284, 356–357, 367, 288, 368, 366, 292, 303–304, 293–295, 360, 297, 369–372, 274–284, 356, 286–297, 373–376, 100–101, 274–284, 356, 286–289, 302, 292, 303–304, 293–297, 373–376, 274–284, 356, 286–297, 377–380, 100–101, 274–284, 356, 286–289, 302, 292, 303–304, 293–297, 377–380
* `Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound` — 415–428
* `Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound` — 415–420, 429–433, 427–428
* `Ix.Cert.Aggr.acceptedAggrTreeV7_sound` — 415–418, 434–438
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 439, 418–419, 440–441, 421, 442–448
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 439, 418–419, 440–441, 429–432, 449, 427–428
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 450–452, 439, 418, 453–461
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 439, 418, 462, 440, 463–464, 430–431, 465–466, 447–448
* `Ix.Cert.Aggr.aggregated_root_sound` — 467–501, 439, 418, 502–507
* `Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok` — 508–509
* `Ix.Cert.Aggr.quadJoin_sound_19` — 450–451, 510–540, 540, 540, 540, 540, 540–544, 541
* `Ix.Cert.Aggr.quadJoin_sound_20` — 450–451, 510–537, 545, 539–540, 540, 540, 540, 540, 540–544
* `Ix.Cert.Frontend.verifyElabProof_e2e_sound` — 546–562, 559–562
* `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` — 546–548, 563–564, 549–553, 556–557, 565, 559–562, 559–562
* `Ix.Cert.Frontend.verifyStandaloneElabV1_sound` — 566, 548–553, 567–568
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 569, 8, 570–572, 19, 39–41, 21, 573–574, 24–27, 575, 29, 576–577
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 578, 7, 569, 8, 579–581, 572, 19, 39, 21, 573–574, 24–27, 575, 29, 576, 582
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 391, 208, 583–588, 585–586, 589–592, 589, 593
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 594–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 594–598, 615–616, 601–606, 151, 617–618, 609, 130, 610, 142, 604, 144, 612, 614
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 594–597, 619–621, 615, 622–626, 601–606, 151, 617–618, 609, 130, 610, 142, 604, 144, 612, 614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 627–630, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 627, 631, 629–630, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 627, 632, 629–630, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 627, 633, 629, 634, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 627, 635–643, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 629, 644, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 627, 645–646, 637–643, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 629, 647, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 627, 648, 629, 634, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 609, 130, 610, 142, 604, 144, 611–614
* `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds` — 305–314, 277–278, 280, 315–319, 297, 320–334, 314, 277–278, 280, 335–337, 318, 338, 297, 320, 339–345, 326, 346, 328–334, 314, 277–278, 280, 347–349, 318, 350, 297, 320, 351–355, 344–345, 274–284, 356–358, 288, 359, 290–295, 360, 297, 361–365, 101, 274–284, 356–358, 288, 359, 366, 292, 303–304, 293–295, 360, 297, 361–364, 274–284, 356–357, 367, 288, 368, 290–295, 360, 297, 369–372, 365, 101, 274–284, 356–357, 367, 288, 368, 366, 292, 303–304, 293–295, 360, 297, 369–372, 274–284, 356, 286–297, 373–376, 100–101, 274–284, 356, 286–289, 302, 292, 303–304, 293–297, 373–376, 274–284, 356, 286–297, 377–380, 100–101, 274–284, 356, 286–289, 302, 292, 303–304, 293–297, 377–380
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 649, 620–621, 579, 650–653, 572, 654–656, 6, 657, 130–132, 658, 142, 604, 144, 611–612, 659–660
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond` — 391, 208, 583, 661, 393–395, 662, 1–3, 397, 19, 398, 21, 399–402, 171–175, 403–409, 192, 663, 26–27, 49, 411–413
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64` — 391, 208, 583, 664–668, 68–69, 71, 669–673, 88, 674–679, 344–345
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 594, 680–683, 391, 649, 620–621, 684–689, 142, 604, 144, 611–614
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 594, 391, 596–598, 649, 620–621, 690–692, 685–686, 693, 142, 604, 144, 611–614
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 694–718, 712–713, 719–722, 709–710, 723–725
* `Ix.Cert.Security.guardedArity_soundness_133` — 726–727, 620–621, 728–733, 572, 6, 142, 604, 144, 612, 660
* `Ix.Cert.Security.guardedField_soundness_133` — 726–727, 620–621, 728–732, 572, 6, 142, 604, 144, 612, 660
* `Ix.Cert.Security.guardedMemo_soundness_133` — 726–727, 620–621, 106–107, 117, 734–737, 728–732, 572, 6, 142, 604, 144, 612, 660
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 726–727, 620–621, 728–733, 572, 6, 142, 604, 144, 612, 660
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 726–727, 620–621, 728–733, 572, 6, 142, 604, 144, 612, 660
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 578, 7, 579–580, 19, 39, 21, 738, 23, 739, 25–27, 740–743
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 569, 8, 570–572, 19, 39–41, 21, 573–574, 24–27, 575, 29, 576, 744
* `Ix.Cert.V7.batch_shard_bounds` — none
* `Ix.Cert.V7.cdhz25_strict_policy_controls` — none
* `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls` — none
* `Ix.Cert.V7.legacy_v7_queries_rejected` — none
* `Ix.Cert.V7.locked_presets_meet_cdhz25_floor` — none
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe` — 745–747
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound` — 236–238, 214–217, 237–238, 748–753, 231, 754–755, 214, 233–235, 214, 233, 237–238, 749–751, 756, 752–753, 757–758, 214, 233–235, 214, 233
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest` — 759, 207, 760–761, 209–210, 762–767
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound` — 207–212, 43, 5, 44–46, 23, 47, 25–27, 48–50, 213–218, 221–226, 768, 227–228, 228, 228–229, 214, 230–231, 769, 214, 233–235, 214, 233
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` — 207–211, 242, 65–88, 770–773, 100–101
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound` — 207–211, 242, 43, 5, 44–45, 61, 46, 23, 47, 25–27, 48–50, 243, 214–218, 221, 223–226, 774, 214, 230, 244, 222, 231, 769, 214, 233–235, 214, 233, 245, 775, 214, 233–235, 214, 233
* `Ix.Cert.compileWritten_sound_live` — 776–802, 709–714, 803, 716–718, 712–713, 719, 804, 721–722, 709–710, 723, 805–806, 709–711, 807–808, 807, 809–810, 712–714, 811, 716–718, 712–713, 719, 812, 721–722, 709–710, 723, 813–814, 709–710, 723, 813–814, 709–711, 807–808, 807, 809–810, 712–714, 811, 716–718, 712–713, 719, 812, 721–722, 709–710, 723, 813–814, 709–710, 723, 813–821
* `Ix.HostAdmission.Checked.no_empty_type` — 822, 777, 823, 793, 787, 824–826, 721–722, 827–828
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 822, 777, 823, 793, 787, 824
* `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound` — 822, 777, 829–834, 824, 835–837, 836, 838–840, 839, 841, 825–826, 721–722, 827–828
* `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound` — 822, 777, 842–843, 831, 844–847, 836–837, 836, 838–839, 841, 825–826, 721–722, 827–828
* `Ix.HostAdmission.certify_pinned_trustAnchors` — 793, 787, 823, 848–849, 839–840
* `Ix.Kernel.Admission.checkBytesStrict_no_empty_type` — 850, 777, 851–853, 787, 854–858, 825, 859, 721–722, 827, 860
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 850, 777, 852–853, 861, 787, 854–857, 862, 825, 859, 721–722, 827, 860
* `Ix.Kernel.model_exists` — 863, 776–777, 864–867
* `Ix.Kernel.model_exists_cfg` — 863, 776–777, 864–865, 868, 866, 869
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 870–888, 787, 889–900
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–977
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–914, 978–979, 917–939, 980, 941–977
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 887, 981–996, 880–881, 997, 938, 998, 473, 999–1002, 468–470, 474, 1003–1024, 909, 1025–1031, 944–961, 488, 1032–1045, 479, 1046–1062, 118, 1063–1078, 966–977, 1079–1084
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 776–777, 1085, 464, 1086–1096
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 1097–1101, 996, 1102–1104, 881, 1105–1142
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 914, 1143, 117, 1114–1116, 1144–1147, 1124–1126, 1148–1149, 1016, 1150–1156, 1154, 1157–1162, 1156, 1163–1170
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 1097–1099, 1101, 996, 1102–1104, 881, 1105–1116, 1171, 1118–1126, 1172–1173, 1129, 1174–1177, 1134–1138, 1178–1180
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 914, 1181–1193, 1191–1192, 1194–1195, 1182–1193, 1191–1192, 1194–1195
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 914, 1143, 117, 1114–1116, 1144–1145, 1181, 1147, 1124–1126, 1148–1149, 1016, 1150–1153, 1172, 1196, 1129, 1197–1198, 1176–1177, 1134, 1199–1205
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 1097–1099, 1101, 996, 1102, 1206, 873, 1011, 886, 1114–1115, 1207–1218
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 914, 1219, 1182–1193, 1191–1192, 1194–1195, 1182–1193, 1191–1192, 1194–1195
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 1220–1226, 787, 1227–1237, 1234, 1238–1241, 716–717, 1230–1235, 1242–1247, 716–717, 1248, 721–722
* `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional` — 822, 777, 1249–1250, 1223, 1251–1252, 787, 1253–1255, 809, 1256–1257, 717, 214, 1258–1260, 1230–1237, 1234, 1238–1239, 1230–1235, 1257, 717, 1261, 721–722, 1242, 1257, 717, 1261, 721–722, 1230–1237, 1234, 1238–1241
* `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional` — 822, 777, 1223, 1251–1252, 787, 1253–1254, 1262, 809, 1256–1257, 717, 214, 1258–1260, 1230–1237, 1234, 1238–1239, 1230–1235, 1257, 717, 1261, 721–722, 1242, 1257, 717, 1261, 721–722, 1230–1237, 1234, 1238–1241
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` — 822, 777, 1223, 1251–1252, 787, 1253, 1263–1264, 1257, 717, 1257, 717, 214, 1258–1260, 1230–1237, 1234, 1238–1239, 1230–1235, 1257, 717, 1261, 721–722, 1242, 1257, 717, 1261, 721–722, 1230–1237, 1234, 1238–1241
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv` — 822, 777, 1223, 1251–1252, 787, 1253, 1263–1264, 809, 1256–1257, 717, 1257, 717, 214, 1258–1260, 1230–1237, 1234, 1238–1239, 1230–1235, 1257, 717, 1261, 721–722, 1242, 1257, 717, 1261, 721–722, 1230–1237, 1234, 1238–1241
* `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional` — 822, 777, 1223, 1251–1252, 787, 1253, 1265–1266, 809, 1256–1257, 717, 1230–1235, 1244–1247, 1257, 717, 1267, 721–722, 1242, 1244–1247, 1257, 717, 1267, 721–722, 1230–1237, 1234, 1238–1241
* `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional` — 822, 777, 1223, 1251–1252, 787, 1253, 1268–1269, 809, 1256–1257, 717, 1230–1235, 1244–1247, 1257, 717, 1267, 721–722, 1242, 1244–1247, 1257, 717, 1267, 721–722, 1230–1237, 1234, 1238–1241
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 1270, 117, 1271, 1061–1062, 1272–1273, 473, 1274–1276, 649, 620, 1277, 391, 1278–1283, 580, 685, 579, 650–651, 1284–1289, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 118, 1270, 117, 1271, 1061–1062, 1272–1273, 473, 1274–1276, 649, 620, 1277, 391, 1278–1283, 580, 685, 579, 650–651, 1284–1287, 1294–1295, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 887, 1296–1342, 116, 1343–1364, 6, 142, 1365, 144, 611, 1366–1371
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 887, 1372–1373, 1296–1325, 1374–1375, 1328–1342, 116, 1343–1359, 1376–1377, 1362–1364, 6, 142, 1365, 144, 611, 1366–1371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1291
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_implementations` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1146, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1291
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1291
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1146, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1291
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1291
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1146, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1291
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1146, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1146, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1146, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 776–777, 118, 1400, 1270, 117, 1401–1402, 1061–1062, 1272–1273, 1275, 1383, 473, 1403, 1276, 649, 620, 1277, 391, 1278–1280, 1404, 1387, 580, 685, 579, 650–651, 1284, 1388–1390, 1405–1406, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399
* `IxVM.Refinement.Endpoint.circuitComposed` — none
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 473, 1407–1409, 470, 1410–1411, 474, 1412–1429, 505, 1430, 507
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — none
* `Refine.Aggr.ChildObserved.single` — 1431–1433, 1143, 1434–1437
* `Refine.Aggr.FixedActive.result` — 1438–1445, 1433, 1446–1450
* `Refine.Aggr.FixedAllowed.entry_blob` — 1451–1466, 1433, 1467–1491
* `Refine.Aggr.FixedBatch.body` — 1438, 1492–1494, 1433, 1495, 1447, 1496–1501
* `Refine.Aggr.FixedBatch.calculations` — 1438, 1431, 1492, 1433, 1446–1447, 1502–1503
* `Refine.Aggr.FixedBatch.canonical` — 1431, 1504, 1492, 1505–1508
* `Refine.Aggr.FixedBatch.canonical_size` — 1509, 1492, 1510
* `Refine.Aggr.FixedBatch.entry` — 1438, 1511, 1432, 1504, 1433, 1495, 1447, 1496–1497, 1512–1514, 234, 1515–1516
* `Refine.Aggr.FixedBatch.extract` — 1438, 1431, 1517, 117, 1518, 1511, 1519, 1452, 1520–1521, 1433, 1495, 1447, 1522–1526, 1513–1514, 234, 1527–1534
* `Refine.Aggr.FixedBatch.pinned` — 1431, 1504, 1492, 1439, 1505–1508, 1535–1538
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 1431, 1439, 1539
* `Refine.Aggr.FixedBinding.bridge` — 1438, 1511, 1519, 1451–1452, 1520, 1432–1433, 1446–1447, 1540–1544, 1526
* `Refine.Aggr.FixedBinding.catalog` — 1438, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1543, 1546, 1526
* `Refine.Aggr.FixedBinding.cross` — 1438, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1543, 1547, 1526
* `Refine.Aggr.FixedBinding.discharge` — 1438, 1548, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1543, 1549, 1526
* `Refine.Aggr.FixedBinding.dynamic` — 1438, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1543, 1550, 1526
* `Refine.Aggr.FixedBinding.eval` — 1438, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1543, 1551, 1526
* `Refine.Aggr.FixedBudget.extract` — 1438, 1431, 1439, 1517, 117, 1518, 1511, 1519, 1452, 1520–1521, 1433, 1495, 1447, 1552–1553, 1535, 1537, 1523–1526, 1513–1514, 234, 1554, 1534
* `Refine.Aggr.FixedBudget.result` — 1438, 1431, 1439, 1492, 1433, 1446, 1555, 1447, 1556–1557, 1553, 1535, 1558, 1500, 1559–1561
* `Refine.Aggr.FixedChallenge.transcript` — 1431, 1504, 1439, 1492, 1438, 1562, 1553, 1535, 1506, 1563, 1507, 1559, 1564–1567, 1433, 1446, 1555, 1568–1576, 1560, 1577–1579
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 110–111, 115–116, 113–114, 1580–1585, 108, 1586–1589, 124, 1590–1596
* `Refine.Aggr.FixedChildBridge.of_leaf` — 1431, 1597–1599, 110–111, 1600, 1332, 1601–1605, 1534, 1606
* `Refine.Aggr.FixedChildBridge.of_recursive` — 1431, 108, 1597–1599, 110–111, 1607–1608, 1601, 124, 1609–1616
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 110–111, 115–116, 113–114, 1580–1585, 1608, 108, 1598–1599, 1588–1589, 1617–1620
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 726, 1504, 1509, 1621–1624
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 726, 1504, 1509, 1621–1623, 1625
* `Refine.Aggr.FixedClaims.leaf` — 1433, 1626–1627, 1495, 1447, 1628, 1432, 1629, 1438, 117, 1504, 1521, 1630–1635, 1524, 1636–1644
* `Refine.Aggr.FixedClaims.recursive` — 1433, 1626–1627, 1495, 1447, 1628, 1432, 1629, 1438, 1597–1598, 1511, 1519, 1645, 1518, 1646–1647, 1521, 1648–1649, 1630–1631, 1650–1653, 1632–1633, 1654–1655, 1634, 1497, 1635, 1656–1661, 1641, 1662–1669, 1533, 1670–1671
* `Refine.Aggr.FixedComp.result` — 1438, 1672–1673, 1433, 1495, 1447, 1674–1695, 1432, 1696–1699
* `Refine.Aggr.FixedDispatch.leaf` — 1438, 1511, 1518, 1433, 1495, 1447, 117, 1519, 1452, 1520–1521, 1700–1701, 1635, 1524–1525, 1702, 1513–1514, 234
* `Refine.Aggr.FixedDispatch.recursive` — 1438, 1597–1598, 1511, 1519, 1518, 1521, 1433, 1495, 1447, 1700, 1497, 1635, 1656–1658, 1703–1705, 1533, 1670–1671
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706, 1599, 1447, 1707–1708
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 1438, 1431, 108, 1597–1599, 1447, 110–111, 1607, 1600, 1608, 1332, 1601, 124, 1602, 1609, 1603, 1610–1611, 1604, 1612–1613, 1709–1710, 1534, 1606, 1615–1616
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 1438, 1599, 1447, 1711–1715
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — none
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706, 1599, 1716, 1707, 1717–1719
* `Refine.Aggr.FixedEntry.result` — 1438, 1520, 1545, 1432–1433, 1446–1447, 1720–1721
* `Refine.Aggr.FixedEval.result` — 1438, 1722–1723, 1679, 1724–1728, 1432–1433, 1495, 1447, 1729–1732
* `Refine.Aggr.FixedExecution.calls` — 1438, 1431, 1504, 1439, 1492, 1447, 1733, 1553, 1535, 1734, 1559, 1526, 1735–1736
* `Refine.Aggr.FixedExecution.extract` — 1438, 1431, 1439, 1517, 117, 1518, 1511, 1519, 1452, 1520–1521, 1433, 1495, 1447, 1733, 1553, 1535, 1537, 1523–1526, 1513–1514, 234, 1737–1738, 1534
* `Refine.Aggr.FixedFingerprint.result` — 1438, 1723, 1679, 1724, 1739, 1722, 1143, 1740–1744, 1432–1433, 1446–1447, 1745–1748, 1731, 1749–1752
* `Refine.Aggr.FixedInputs.pull` — 1438–1439, 1722, 1753, 1433, 1446, 1521, 1447, 1754–1758
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 1438, 1433, 1495, 1574, 1629, 1432, 1759–1763
* `Refine.Aggr.FixedLimbs.result` — 1438, 1764, 1433, 1446, 1521, 1447, 1765–1766
* `Refine.Aggr.FixedLoader.load_sys_one` — 1511, 1519, 1432–1433, 1495, 1447, 1767–1769, 1702
* `Refine.Aggr.FixedLogup.result` — 1438, 1722, 1739, 1143, 1770–1771, 1723, 1679, 1684, 1772–1773, 1741, 1433, 1686–1695, 1774, 1726, 1775, 1696, 1776–1790, 1432, 1495, 1447, 1791–1798
* `Refine.Aggr.FixedLookup.lookup` — 1438–1439, 1722, 1753, 1433, 1446, 1521, 1447, 1799, 1756–1757, 1800
* `Refine.Aggr.FixedMaps.circuit` — 1438, 1433, 1446, 1521, 1447, 1753, 1439, 1801–1803
* `Refine.Aggr.FixedMeta.read` — 1438–1440, 1753, 1674, 1433, 1446–1447, 1521, 1804–1816, 1803, 1817–1827
* `Refine.Aggr.FixedNode.circuit` — 1438–1440, 1753, 1674, 1433, 1446, 1521, 1447, 1828, 1816, 1803
* `Refine.Aggr.FixedNode.reads` — 1438–1439, 1722–1723, 1829–1830, 1753, 1433, 1446, 1521, 1447, 1831–1832
* `Refine.Aggr.FixedOodLoop.result` — 1438–1439, 1833–1845, 1682, 1680–1681, 1684, 1846–1847, 1688, 1694, 1848–1857, 1432–1433, 1495, 1574, 1858–1874
* `Refine.Aggr.FixedPair.pair` — 1438, 1875–1876, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1877–1878, 1526
* `Refine.Aggr.FixedPair.structural` — 1438, 1875–1876, 1511, 1519, 1451–1452, 1520, 1545, 1432–1433, 1446–1447, 1877, 1879, 1526
* `Refine.Aggr.FixedPair.wrap` — 1438, 1548, 1511, 1519, 1451–1452, 1520, 1432–1433, 1446–1447, 1880, 1877, 1881, 1715, 1882–1884
* `Refine.Aggr.FixedParent.child` — 1438, 1431, 1439, 1597–1598, 1511, 1519, 1518, 1521, 1433, 1446–1447, 1885, 1553, 1535, 1537, 1886, 1656, 1887–1891, 1526, 1735
* `Refine.Aggr.FixedParent.covered_miss_le` — 450, 1892, 26, 1893
* `Refine.Aggr.FixedParent.extract` — 1438, 1431, 1439, 1598–1599, 1433, 1446–1447, 1432, 1894, 1885, 1553, 1535, 1537, 1889, 1895–1896, 1526, 1735, 1897–1900
* `Refine.Aggr.FixedParent.of_replay` — 1438, 1431, 1439, 1598–1599, 1433, 1446, 1432, 1447, 1901–1902, 1897–1900
* `Refine.Aggr.FixedPinLoop.result` — 1438, 1440–1441, 1903–1904, 1555, 1905, 1432–1433, 1446–1447, 1906–1911
* `Refine.Aggr.FixedPinRows.result` — 1438–1441, 1912, 1442, 1913, 1443, 1569, 1433, 1446–1447, 1914–1917
* `Refine.Aggr.FixedPolicy.extract` — 1438, 1431, 1439, 1517, 117, 1518, 1511, 1519, 1452, 1520–1521, 1433, 1495, 1447, 1918, 1553, 1535, 1537, 1523–1526, 1513–1514, 234, 1528, 1919, 1534
* `Refine.Aggr.FixedPolicy.tableFacts` — 1438–1439, 1447, 1492, 1433, 1446, 1431, 1920, 1497, 1505, 1535, 1921, 1502
* `Refine.Aggr.FixedPolicy.widths` — 1438–1439, 1447, 1492, 1433, 1446, 1922, 1500, 1502
* `Refine.Aggr.FixedPrep.merkle` — 1438, 1433, 1446, 1629, 1447, 1923–1925
* `Refine.Aggr.FixedPrep.result` — 1438, 1433, 1446, 1629, 1447, 1923–1925
* `Refine.Aggr.FixedRangeEntry.child` — 1438, 1597–1598, 1433, 1446, 1432, 1447, 1511, 1519, 1518, 1926, 1656–1658, 1927, 1704–1705, 1533, 1670–1671
* `Refine.Aggr.FixedRangeEntry.join` — 1438, 1597–1598, 1433, 1446, 1432, 1545, 1447, 1511, 1519, 1926, 1656–1658, 1928, 1704–1705, 1533, 1670–1671, 1533, 1670–1671
* `Refine.Aggr.FixedRangeEntry.leaf` — 1438, 1433, 1446, 1432, 1545, 1447, 1929, 1760, 1511, 1519, 1926, 1930–1932, 1704
* `Refine.Aggr.FixedRangeEntry.output` — 1438, 1433, 1446, 1432, 1545, 1447, 1926, 1933, 1526
* `Refine.Aggr.FixedRangeEntry.root` — 1438, 1597–1598, 1433, 1446, 1432, 1545, 1447, 1760, 1511, 1519, 1926, 1930, 1886, 1656–1658, 1934, 1704–1705, 1533, 1670–1671
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 450, 1892, 26, 1893
* `Refine.Aggr.FixedRangeExecution.extract` — 1438, 1431, 1439, 1598–1599, 1433, 1446, 1432, 1447, 1935, 1901, 1735, 1897–1900
* `Refine.Aggr.FixedRangeExecution.of_replay` — 1438, 1431, 1439, 1598–1599, 1433, 1446, 1432, 1447, 1935, 1901–1902, 1897–1900
* `Refine.Aggr.FixedRangeLeaf.verify` — 1438, 1431, 1439, 1447, 1446, 1936–1938, 1631, 1939, 1555, 1568, 1905, 1570–1573, 1940–1941, 1553, 1535, 1942–1949, 1526, 1735, 1950–1952
* `Refine.Aggr.FixedRangeTree.join` — 1431, 1439, 1597–1599, 1953–1961
* `Refine.Aggr.FixedRangeTree.leaf` — 1431, 1439, 1597–1599, 1962
* `Refine.Aggr.FixedRangeTree.reconstruct` — 1431, 1439, 1597–1598, 1936, 1963–1972, 1950–1951
* `Refine.Aggr.FixedRangeTree.result` — 1431, 1439, 1597–1599, 1553, 1535, 1506, 1537, 1973–1977
* `Refine.Aggr.FixedRecursive.extract_lenient` — 1438, 1511, 1519, 1645, 1518, 1432, 1767, 1433, 1648, 1495, 1652–1653, 1978, 1497, 1768, 1659, 1979, 1667–1668, 1980–1981
* `Refine.Aggr.FixedRecursive.extract_pinned` — 1438, 1511, 1519, 1645, 1518, 1432, 1767, 1433, 1648, 1495, 1652–1653, 1978, 1497, 1768, 1659, 1979, 1667–1669, 1980–1981, 1671, 1533, 1670
* `Refine.Aggr.FixedRecursive.result` — 1438, 1511, 1519, 1645, 1518, 1432–1433, 1648, 1495, 1652–1653, 1978, 1597–1598, 1497, 1656, 1659, 1979, 1667–1669, 1980–1984, 1533, 1670–1671
* `Refine.Aggr.FixedRomPull.result` — 1438–1439, 1722, 1753, 1433, 1446, 1521, 1447, 1985–1990
* `Refine.Aggr.FixedRoots.facts` — 1438–1439, 1753, 1440, 1674–1675, 1991, 1816, 1992
* `Refine.Aggr.FixedRoots.result` — 1438, 1722, 1739, 1143, 1723, 1993, 1679, 1724, 1781, 1684, 1848, 1856, 1432–1433, 1446–1447, 1994–1995, 1775, 1996–1999, 1731, 2000
* `Refine.Aggr.FixedSamples.bound` — 1447, 2001–2004, 1432–1433, 1495, 2005–2008
* `Refine.Aggr.FixedSamples.covered_failure_le` — 450, 1892, 26, 1893
* `Refine.Aggr.FixedSamples.failure` — 1447, 2009, 234, 2010, 234, 2011
* `Refine.Aggr.FixedSamples.twoRejected` — 1588, 1447, 2012, 2009
* `Refine.Aggr.FixedShard.result` — 1143, 1438–1439, 1833, 2013–2016, 1680–1681, 2017, 1913, 1555, 2018–2022, 1569, 1432–1433, 1495, 1447, 2023–2043
* `Refine.Aggr.FixedShardLoop.shards` — 1438, 1431, 1504, 1492, 1447, 2044, 1734, 1736, 1433, 1446, 1555, 1905, 1569, 1573, 1570–1572, 2045, 1521, 1574, 2046–2055
* `Refine.Aggr.FixedSplit.result` — 1438–1440, 2056, 1837, 1441, 1913, 1433, 1446, 1444–1445, 1905, 2021, 1568, 1447, 2057–2063
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 1438, 1431, 108, 1439, 1608, 1332, 1706, 2064
* `Refine.Aggr.FixedTraversal.extract_range` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706–1707, 2065–2067, 1599, 2068–2074
* `Refine.Aggr.FixedTraversal.extract_tree` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706–1707, 2065–2067, 1599, 2075, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2083–2085
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2086
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 1438, 1431, 1439, 1608, 2087–2091
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2083, 2092–2102
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706–1707, 2065–2066, 1599, 2103–2104, 2069–2070, 1534, 2105, 2071–2074
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2083, 2092–2094, 2106–2108
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 1431, 110–111, 1332, 1599, 1589, 1594
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706–1707, 2065–2067, 1936, 2109–2110
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2083, 2092, 2111–2112
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2083, 2092, 2113
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 108, 110–111, 1608, 1598–1599, 1589, 2114
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 108, 110–111, 1608, 1332, 2115, 1598–1599, 1589, 2116
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 1438, 1431, 108, 1439, 1608, 1706, 2065–2067, 1599, 2083, 2092, 2117
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 1438, 1431, 108, 1439, 110–111, 1607, 1600, 1608, 1332, 1706–1707, 2065–2066, 2118–2120
* `Refine.Aggr.FixedVerifiedNode.extract` — 2121, 1431, 1439, 117, 110–111, 115–116, 113–114, 1580–1585, 1588, 108, 2067, 2122–2125, 1935, 1885, 1553, 1535, 1537, 2126–2127, 1080, 2128, 1082–1084, 2129–2131, 507, 2132–2133, 1897–1900
* `Refine.Aggr.FixedVerifier.acceptance` — 1438, 1431, 1504, 1439, 1492, 1447, 1433, 1446, 1733, 1553, 1535, 1537, 1734, 1559, 1526, 1502, 2134, 1735–1736, 1534
* `Refine.Aggr.FixedVerifier.extract` — 1438, 1431, 1439, 1517, 117, 1518, 1511, 1519, 1452, 1520–1521, 1433, 1495, 1447, 1885, 1553, 1535, 1537, 1523–1526, 1513–1514, 234, 1737, 1534
* `Refine.Aggr.FixedVerifier.gates` — 1438, 1431, 1439, 1517, 117, 1518, 1511, 1519, 1452, 1520–1521, 1433, 1495, 1447, 1885, 1553, 1535, 1537, 1523–1526, 1705, 2135, 621, 2136–2138, 1534, 2139
* `Refine.Aggr.FixedVerifier.ood` — 1438–1439, 1833, 2140, 1837–1845, 1682, 1680–1681, 1684, 1846–1847, 1688, 1694, 1848–1857, 1432–1433, 1495, 1574, 1858–1874
* `Refine.Aggr.FixedVerifier.output` — 1431, 1504, 1492, 117, 1978, 1521, 1734, 2141–2144
* `Refine.Aggr.FixedVerifier.shards` — 1438, 1431, 1504, 1439, 1492, 1447, 1433, 1446, 2145–2146, 1553, 1535, 1734, 1559, 1526, 1735, 1502, 2147, 2013, 1753, 2015, 1913, 1555, 1905, 2019, 2022, 2020–2021, 1569, 1432–1433, 1446, 1574, 2148, 2046, 2149–2159, 1916, 2160
* `Refine.Aggr.FixedWeights.weights` — 1438–1439, 1447, 1433, 1495, 1521, 2161–2165
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2173–2174, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2173–2174, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2173–2174, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 901, 776–777, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2175–2176, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2173–2174, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399, 1370–1371
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2173–2174, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399, 1370–1371
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2173–2174, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399, 1370–1371
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 901, 776–777, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 650–651, 1284–1287, 2175–2176, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399, 1370–1371
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields16_of_checkLinked` — 901, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1338, 2178–2180
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 110–111, 1608, 1332, 2067, 1598, 2181, 2066, 106–107, 1601, 2182–2190
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 110–111, 1608, 1332, 2067, 2191, 2066, 106–107, 2192–2194, 2185–2190
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 110–111, 1608, 1332, 2195, 2067, 2191, 2066, 106–107, 2196–2197, 2194, 2198
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 110–111, 1608, 1332, 2067, 1588, 2066, 2199–2205, 1601, 2206, 2182, 2207–2211, 2208–2210, 2212, 2186–2190, 2186–2190
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231–2243, 137–140, 2244, 2251, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 901, 887, 439, 418, 2252, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231–2235, 2238, 2253, 2239–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2238, 2253, 2239–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 901, 887, 439, 418, 2252, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231–2235, 2238, 2253, 2239–2243, 137–140, 2244, 2251, 142–154, 151–153, 2246, 2238, 2253, 2239–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 901, 887, 439, 418, 2254, 440, 2255, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 2232–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 901, 887, 2262–2268, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 2232–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 901, 887, 2262–2268, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2232–2243, 137–140, 2244, 2251, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 901, 887, 2262–2268, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 2232–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 901, 776–777, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 901, 776–777, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231–2243, 137–140, 2244, 2251, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231–2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231–2243, 137–140, 2244, 2251, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 2243, 137–140, 2244–2245, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 901, 887, 439, 418, 2254, 440, 2255, 112, 108, 110, 113, 115, 124–126, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231, 134–140, 2269, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2254, 130–133, 130–132, 2231, 134–140, 2275, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 901, 887, 452, 439, 418, 2276, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231, 134–140, 2275, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 452, 439, 418, 130–133, 130–132, 2231, 134–140, 2275, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 901, 887, 439, 418, 2277, 440, 2278, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231, 134–140, 2275, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2277, 130–133, 130–132, 2231, 134–140, 2275, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 901, 887, 2262–2268, 112, 108, 110, 113, 115, 124–126, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231, 134–140, 2269, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 2262–2268, 130–133, 130–132, 2231, 134–140, 2275, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 901, 887, 439, 418, 2254, 440, 2255, 108, 110, 113, 115, 124–126, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231, 159, 135–140, 2279, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2254, 130–133, 130–132, 2231, 159, 135–140, 2280, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 901, 887, 452, 439, 418, 2276, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231, 159, 135–140, 2280, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 452, 439, 418, 130–133, 130–132, 2231, 159, 135–140, 2280, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 901, 887, 439, 418, 2277, 440, 2278, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231, 159, 135–140, 2280, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2277, 130–133, 130–132, 2231, 159, 135–140, 2280, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 901, 887, 2262–2268, 108, 110, 113, 115, 124–126, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231, 159, 135–140, 2279, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 2262–2268, 130–133, 130–132, 2231, 159, 135–140, 2280, 142–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 2067, 2281, 1598, 1621, 2282–2288
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 117, 2067, 2289
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 117, 2067, 110–111, 115–116, 113–114, 1580–1585, 1588, 108, 2122–2124, 2290
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 117, 2067, 106–107, 1598–1599, 2291–2296
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 117, 2067, 110–111, 115–116, 113–114, 1580–1585, 1588, 108, 106–107, 2122–2124, 2297–2299, 2290, 2300–2302, 2296
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 117, 110–111, 115–116, 113–114, 1580–1583, 108, 106–107, 2303–2304, 2122–2124, 2297–2299, 2305–2306, 2306–2308, 2300–2302, 2296, 2309–2310, 150, 2311–2312, 2186–2190
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 1598–1599, 2291
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 110–111, 1608, 1332, 1598–1599, 106–107, 2313, 1588, 2314, 2066, 2315–2318, 2186–2190
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 110, 1608, 106–107, 2319, 118, 1332, 111, 116, 114, 2320, 981, 514, 2321–2330, 26, 2331–2335, 88, 151–153, 2246, 151–152, 155–156
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 106–107, 117, 2067, 1598–1599, 2291
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 106–107, 117, 2067, 2336, 110–111, 2337–2343, 1588, 2344–2346
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 106–107, 117, 2067, 2336, 110–111, 2337, 2344–2345
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 901, 887, 439, 418, 2277, 440, 2278, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 901, 887, 452, 439, 418, 2276, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2277, 440, 2278, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 901, 887, 452, 439, 418, 2276, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2277, 440, 2278, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 6, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 134–140, 2381, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 901, 887, 452, 439, 418, 2276, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 6, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 159, 135–140, 2389, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 901, 887, 2390, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 6, 2391–2395
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 901, 887, 2390, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 6, 2391–2395
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 901, 887, 2390, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 2396–2397, 2391–2395, 2398–2399, 134–140, 2381, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 901, 887, 2390, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2396–2397, 2391–2395, 2398–2399, 159, 135–140, 2389, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 981, 2329, 176, 2321, 2408–2410, 2330, 26, 2331, 2411
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 450, 1892, 26, 1893
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 450, 1892, 26, 1893
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 450, 1892, 26, 1893
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 1588, 1964, 2412–2413
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 1438, 1431, 108, 1439, 110–111, 116, 1607, 1600, 1608, 1332, 1706, 2319, 1707, 118, 114, 2320, 2065–2067, 1599, 2075, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414–2415
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 1438, 1431, 108, 1439, 110–111, 116, 1607, 1600, 1608, 1332, 1706, 2319, 1707, 118, 114, 2320, 2200, 2204, 2416, 1504, 2417–2419, 2065–2066, 1599, 2420, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414–2415
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 1431, 110–111, 116, 1332, 2319, 118, 114, 2320, 2421–2425
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 1438, 1431, 108, 1439, 110–111, 115–116, 113–114, 1580–1583, 1607, 1600, 1608, 1332, 1706, 2303–2304, 1707, 125–126, 2426, 2305–2306, 2427, 2306, 2428–2432, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 1431, 1504, 1509, 117, 2135, 621, 2136–2137, 1505, 2433, 2141, 2138–2139
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2472–2477, 2354–2355, 2478–2479, 2366–2372, 2480–2482, 439, 418, 2254, 440, 2483–2514
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2472–2477, 2480, 439, 418, 2254, 440, 2483–2513, 2515
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2472–2477, 2480, 452, 439, 418, 2276, 2484–2513, 2516
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2472–2477, 2480, 439, 418, 2277, 440, 2517, 2484–2513, 2518
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2472–2477, 2480, 2484–2501, 2519, 2502, 2520, 2504–2510, 2521, 2512–2513, 2522–2523
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2473, 2476, 2524–2527, 2366–2367, 2528, 2369–2371, 2529–2532, 2484–2488, 2533, 2490–2492, 2534–2536, 2496–2497, 2499, 2537–2539, 2507, 2540–2543
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2474, 2473, 2477, 2476, 2524–2527, 2366–2367, 2528, 2369–2371, 2529–2532, 439, 418, 2254, 440, 2483–2488, 2544, 2490–2492, 2545–2547, 2496–2497, 2500, 2499, 2537, 2548–2550, 2508, 2507, 2540, 2551–2554
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2474, 2473, 2477, 2476, 2524–2527, 2366–2367, 2528, 2369–2371, 2529–2532, 452, 439, 418, 2276, 2484–2488, 2544, 2490–2492, 2545–2547, 2496–2497, 2500, 2499, 2537, 2548–2550, 2508, 2507, 2540, 2551–2553, 2555
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2474, 2473, 2477, 2476, 2524–2527, 2366–2367, 2528, 2369–2371, 2529–2532, 439, 418, 2277, 440, 2517, 2484–2488, 2544, 2490–2492, 2545–2547, 2496–2497, 2500, 2499, 2537, 2548–2550, 2508, 2507, 2540, 2551–2553, 2556
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2474, 2473, 2477, 2476, 2354–2355, 2478–2479, 2366–2372, 2480–2482, 2484–2488, 2544, 2490–2492, 2557–2559, 2496–2497, 2500, 2499, 2501, 2519, 2560–2562, 2508, 2507, 2509, 2563–2567
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 901, 887, 1373, 2434–2451, 2568–2569, 2454–2460, 2570–2571, 1337, 1340, 2572, 1338, 2573, 1341–1342, 116, 1343–1347, 2574–2575, 1351–1353, 1355–1356, 2576–2580, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2474, 2473, 2477, 2476, 2354–2355, 2478–2479, 2366–2372, 2480–2482, 2484–2488, 2544, 2490–2492, 2557–2559, 2496–2497, 2500, 2499, 2501, 2519, 2560–2562, 2508, 2507, 2509, 2563–2567
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2473, 2476, 2484–2488, 2581, 2490–2492, 2582–2584, 2496–2497, 2499, 2519, 2585, 2507, 2586–2588
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2473, 2476, 2354–2355, 2478–2479, 2366–2372, 2480–2482, 2484–2488, 2589, 2490–2492, 2590–2592, 2496–2497, 2501, 2499, 2593–2594, 2509, 2507, 2595–2598
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 901, 776–777, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1273, 1275, 1383, 473, 1384, 1276, 649, 620, 1277, 391, 1278–1280, 2599, 1387, 580, 685, 579, 2600, 1284, 1388–1390, 2601–2602, 6, 142, 604, 144, 612, 1291
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 2199–2200, 110–111, 1608, 1332, 2201–2204, 2066, 1588, 2603–2605, 1504, 2418, 2606–2607, 2186–2190, 2186–2190
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 110–111, 1608, 1332, 1598–1599, 2291, 2608–2609
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 106–107, 110, 115, 113, 1608, 2610, 2298–2299, 2067, 2611–2613
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 2319, 594, 680–681, 2352, 683, 2353–2362, 106–107, 110, 1608, 118, 1332, 111, 116, 114, 2614–2617, 140, 2618, 142, 604, 144, 2401, 612, 2619, 614, 2620, 150–151, 2621, 153, 2622, 151, 2621, 155–156, 2622, 151, 2621, 2623
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 2319, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 106–107, 110, 1608, 118, 1332, 111, 116, 114, 2614–2617, 140, 2618, 142, 604, 144, 612, 614, 2620, 150–151, 2621, 153, 2622, 151, 2621, 155–156, 2622, 151, 2621, 2623
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 627, 2632, 629–630, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 2243, 137–140, 2633, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157, 609, 130, 610, 142, 604, 144, 611–614, 2243, 137–140, 2633, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384, 2635–2636, 2387–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 627, 2637, 629, 2638–2640, 630, 2641–2644, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 627, 2632, 629, 2638–2640, 630, 2641–2643, 2645, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 901, 887, 2646–2647, 2264–2266, 2648, 2268, 2649–2662, 418, 594, 680–681, 2352, 683, 2353–2362, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2232–2236, 2663, 2238–2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236, 2663, 2238–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 594, 680–681, 2352, 683, 2353–2362, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 680–681, 2352, 683, 2353–2362, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2254, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 680–681, 2352, 683, 2353–2362, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 680–681, 2352, 683, 2353–2362, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 2262–2268, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 594, 680–681, 2352, 683, 2353–2362, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 159, 135–140, 2280, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 680–681, 2352, 683, 2353–2362, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2254, 159, 135–140, 2280, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 680–681, 2352, 683, 2353–2362, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 159, 135–140, 2280, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 680–681, 2352, 683, 2353–2362, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 2262–2268, 159, 135–140, 2280, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 901, 887, 439, 418, 594, 680–681, 2352, 683, 2353–2362, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231–2243, 137–140, 2244–2245, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 680–681, 2352, 683, 2353–2362, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231–2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2232–2243, 137–140, 2244, 2251, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 134–140, 2275, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 134–140, 2275, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 159, 135–140, 2280, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 159, 135–140, 2280, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 134–140, 2275, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2254, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 134–140, 2275, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 2249–2250, 6, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 134–140, 2275, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 2262–2268, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 134–140, 2275, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 159, 135–140, 2280, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 439, 418, 2254, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 159, 135–140, 2280, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 159, 135–140, 2280, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 901, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 2262–2268, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614, 159, 135–140, 2280, 142, 2382, 144, 2383–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 901, 887, 439, 418, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2230, 6, 130–133, 130–132, 2231–2243, 137–140, 2244–2245, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 130–133, 130–132, 2231–2243, 137–140, 2244, 2251, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 680–683, 2363, 2353–2355, 2365–2372, 2664, 2358, 2665–2667, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 680–683, 2363, 2353–2355, 2365, 2668, 2664, 2358, 2665–2667, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2136, 2669, 594, 680–681, 2670, 683, 2363, 2353–2355, 2479, 2366–2372, 2664, 2358, 2671, 2666–2667, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 2363, 596–598, 2353–2355, 2479, 2672–2674, 2664, 2358, 2675, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 2363, 596–597, 2364, 2354–2355, 2365, 2668, 2373–2375, 2358, 2376–2377, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 2363, 596–597, 2364, 2354–2355, 2479, 2366–2372, 2379, 2374–2375, 2358, 2376–2377, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 594, 2363, 596–597, 2364, 2354–2355, 2479, 2672, 2379, 2374–2375, 2358, 2376–2377, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2243, 137–140, 2244, 2251, 142, 2382, 144, 2383–2388, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 680–681, 2352, 683, 2353–2362, 439, 418, 2254, 440, 2255, 112, 120, 2676
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 680–681, 2352, 683, 2353–2362, 2677–2683, 112, 120, 2676
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 901, 887, 594, 680–681, 2352, 683, 2353–2362, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 111, 116, 2223–2225, 129, 2227, 2249–2250, 112, 2684, 2676
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 680–681, 2352, 683, 2353–2362, 439, 418, 2254, 440, 2255, 2685
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 680–681, 2352, 683, 2353–2362, 2677–2683, 2685
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 901, 887, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 111, 116, 2223–2225, 129, 2227, 2249–2250, 112, 2684, 2676
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 901, 887, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 110, 2685, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 111, 116, 2223–2225, 129, 2227, 2249–2250
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 439, 418, 2254, 440, 2255, 112, 120, 2676, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 2677–2683, 112, 120, 2676, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 439, 418, 2254, 440, 2255, 2685, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 594, 2363, 596–597, 2364, 2354–2355, 2378, 2357, 2379, 2374–2375, 2358, 2376–2377, 2677–2683, 2685, 601–606, 151, 2380, 618, 609, 130, 610, 142, 604, 144, 612, 614
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 439, 418, 2254, 440, 2255, 112, 120, 2676, 2686–2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 439, 418, 2277, 440, 2278, 112, 120, 2676, 2686–2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 2677–2683, 112, 120, 2676, 2686–2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 439, 418, 2254, 440, 2255, 2685–2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 2677–2683, 2685–2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 111, 116, 2223–2225, 129, 2227, 2249–2250, 112, 2684, 2676, 2689–2690, 2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 111, 116, 2223–2225, 129, 2227, 2249–2250, 439, 418, 2277, 440, 2278, 112, 2684, 2676, 2691–2693, 2688
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 901, 887, 110, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 111, 116, 2223–2225, 129, 2227, 2249–2250, 2677–2683, 112, 2684, 2676, 2691–2693, 2688
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 439, 418, 2254, 440, 2483–2488, 2694, 2490–2492, 2695, 2558, 2696, 2496–2500, 2697–2699, 2506–2508, 2700–2703
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 452, 439, 418, 2276, 2484–2488, 2694, 2490–2492, 2695, 2558, 2696, 2496–2500, 2697–2699, 2506–2508, 2700–2702, 2704
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 439, 418, 2277, 440, 2705, 2484–2488, 2694, 2490–2492, 2695, 2558, 2696, 2496–2500, 2697–2699, 2506–2508, 2700–2702, 2706
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2472–2473, 2478, 2475–2476, 2353–2356, 2707–2708, 2481–2482, 2484–2488, 2709, 2490–2492, 2710, 2558, 2711, 2496–2499, 2501, 2712–2714, 2506–2507, 2509, 2715–2718
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2472–2473, 2478, 2475–2476, 2354–2355, 2479, 2366–2372, 2480–2482, 2484–2488, 2709, 2490–2492, 2710, 2558, 2711, 2496–2499, 2501, 2712–2714, 2506–2507, 2509, 2715–2717, 2719
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2474, 2473, 2477, 2476, 2480, 439, 418, 2254, 440, 2483–2488, 2544, 2490–2492, 2557–2559, 2496–2497, 2500, 2499, 2501, 2560, 2720, 2562, 2508, 2507, 2509, 2563, 2721, 2565, 2722
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 901, 887, 1373, 2434–2451, 2568–2569, 2454–2460, 2570–2571, 1337, 1340, 2572, 1338, 2573, 1341–1342, 116, 1343–1347, 2574–2575, 1351–1353, 1355–1356, 2576–2580, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2474, 2473, 2477, 2476, 2480, 439, 418, 2254, 440, 2483–2488, 2544, 2490–2492, 2557–2559, 2496–2497, 2500, 2499, 2501, 2560, 2720, 2562, 2508, 2507, 2509, 2563, 2721, 2565, 2722
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2474, 2473, 2477, 2476, 2480, 452, 439, 418, 2276, 2484–2488, 2544, 2490–2492, 2557–2559, 2496–2497, 2500, 2499, 2501, 2560, 2720, 2562, 2508, 2507, 2509, 2563, 2721, 2565, 2723
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2213–2214, 110, 115, 113, 1608, 2215–2217, 2468–2471, 2354–2355, 2478–2479, 2366–2372, 2481–2482, 2474, 2473, 2477, 2476, 2480, 439, 418, 2277, 440, 2705, 2484–2488, 2544, 2490–2492, 2557–2559, 2496–2497, 2500, 2499, 2501, 2560, 2720, 2562, 2508, 2507, 2509, 2563, 2721, 2565, 2724
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2354–2355, 2478, 2365–2372, 2725, 2481–2482, 2473, 2476, 2484–2488, 2589, 2490–2492, 2590–2592, 2496–2497, 2501, 2499, 2593, 2726, 2509, 2507, 2595, 2727–2728
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2354–2355, 2478–2479, 2366–2372, 2480–2482, 2473, 2476, 2484–2488, 2589, 2490–2492, 2590–2592, 2496–2497, 2501, 2499, 2593, 2726, 2509, 2507, 2595, 2727, 2729
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2354–2355, 2478–2479, 2366–2372, 2480–2482, 2473, 2476, 2484–2488, 2589, 2490–2492, 2590–2592, 2496–2497, 2501, 2499, 2593–2594, 2509, 2507, 2595–2597, 2730
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 901, 887, 1296–1319, 1321–1327, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1359, 2731–2732, 2484–2488, 2733, 2490–2492, 2734, 2591, 2735, 2496–2499, 2736–2737, 2506–2507, 2738–2741
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 901, 887, 1296–1308, 2472, 1309–1319, 1321–1325, 2475, 1326–1327, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 2473, 1343–1347, 2464–2465, 1350–1353, 1355–1359, 2476, 2731–2732, 2484–2488, 2733, 2490–2492, 2734, 2591, 2735, 2496–2499, 2742–2743, 2506–2507, 2738–2740, 2744
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 901, 887, 1296–1319, 1321–1327, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1359, 2731–2732, 2484–2488, 2733, 2490–2492, 2734, 2591, 2735, 2496–2499, 2736–2737, 2506–2507, 2738–2740, 2745
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 901, 887, 1296–1308, 2472, 1309–1319, 1321–1325, 2475, 1326–1327, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 2473, 1343–1347, 2464–2465, 1350–1353, 1355–1359, 2476, 2731–2732, 2484–2488, 2733, 2490–2492, 2734, 2591, 2735, 2496–2499, 2742–2743, 2506–2507, 2738–2740, 2746
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 901, 887, 1296–1319, 1321–1327, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1359, 2731–2732, 2484–2488, 2733, 2490–2492, 2734, 2591, 2735, 2496–2499, 2736, 2747, 2506–2507, 2738, 2748–2749
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 901, 887, 1296–1308, 2472, 1309–1319, 1321–1325, 2475, 1326–1327, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 2473, 1343–1347, 2464–2465, 1350–1353, 1355–1359, 2476, 2731–2732, 2484–2488, 2733, 2490–2492, 2734, 2591, 2735, 2496–2499, 2742, 2750, 2506–2507, 2738, 2748, 2751
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 651, 1284–1287, 2173–2174, 2484–2488, 2752, 2490–2492, 2753, 2583, 2754, 2496–2497, 2755–2759
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 901, 776–777, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 2760, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 651, 1284–1287, 570, 2173–2174, 2484–2488, 2752, 2490–2492, 2753, 2583, 2754, 2496–2497, 2755, 2761, 2757–2758, 2762
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 2760, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 651, 1284–1287, 570, 2173–2174, 2484–2488, 2752, 2490–2492, 2753, 2583, 2754, 2496–2497, 2755, 2761, 2757, 2763–2765
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 901, 887, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1273, 1275, 1383, 473, 1384, 1276, 649, 620, 2760, 1277, 391, 1278–1280, 2599, 1387, 580, 685, 579, 651, 1284, 1388–1390, 570, 2601–2602, 2484–2488, 2752, 2490–2492, 2753, 2583, 2754, 2496–2497, 2755, 2761, 2757, 2763–2764, 2766
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1273, 473, 2171, 1275–1276, 649, 620, 1277, 391, 1278–1280, 2172, 1386, 1283, 580, 685, 579, 651, 1284–1287, 2173–2174, 2484–2488, 2752, 2490–2492, 2753, 2583, 2754, 2496–2497, 2755–2757, 2763–2764, 2767
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 2768–2773
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 2768–2769, 2772, 2770–2771, 2774
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 2768–2769, 2775, 2772, 2770–2771, 2776–2777
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 2768–2772, 2778, 2777, 2779
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 2768–2769, 2777, 2780–2782
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 2768–2769, 2777, 2780–2781
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 2768–2769, 2771, 886, 2783, 1771, 2784, 2772, 2785–2795
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 2768–2769, 2772, 2771, 886, 2783, 1771, 2784–2794, 2796
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 2768, 2780–2781
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 2797–2802
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 2803–2805, 2797–2799, 2806–2808
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 2797–2799, 2806–2808
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 2768–2771, 2777, 2809
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 2768–2769, 2691, 2777, 2780–2781, 2810–2811
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 886, 2772, 2812–2813
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 2768, 2780–2781
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 2768, 2780–2781, 2814–2815
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 2768, 26, 886, 2772, 2785, 2816, 777, 106–107, 2817, 117–118, 2818–2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 2768, 26, 886, 2772, 2785, 2816, 777, 106–107, 2817, 117–118, 2818–2829, 2837, 2831–2835, 2838, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 2768, 26, 886, 2772, 2785, 2816, 777, 106–107, 2817, 117–118, 2818–2824, 2839–2842, 2826, 2828, 2843–2844, 2831–2833, 2845–2846, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 2768, 26, 886, 2772, 2785, 2816, 777, 106–107, 2817, 117–118, 2818–2824, 2839–2842, 2826, 2828, 2843, 2847, 2831–2833, 2845–2846, 2848, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 2768, 26, 2816, 777, 106–107, 649, 117–118, 2783, 1771, 2785, 2818, 2849–2850, 2821–2822, 2851–2856, 2833, 2857–2858, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 2768, 26, 886, 2772, 2816, 777, 106–107, 649, 117–118, 2783, 2818, 2849–2850, 2821–2822, 2851–2855, 2830, 2859, 2833, 2857, 2860, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 2768, 26, 886, 2784, 2816, 777, 106–107, 649, 117–118, 2783, 2818, 2849–2850, 2821–2822, 2851–2855, 2812, 2859, 2861, 2833, 2857, 2862, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 2768, 26, 886, 2816, 777, 106–107, 649, 117–118, 2818, 2849–2850, 2821–2822, 2851–2855, 2830, 2863, 2833, 2857, 2864–2865, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 2768, 26, 886, 2784, 2816, 777, 106–107, 649, 117–118, 2783, 2818, 2849–2850, 2821–2822, 2851–2852, 579, 2866–2868, 2854, 2844, 2859, 2833, 2857, 2869, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 2768, 26, 886, 2784, 2816, 777, 106–107, 649, 117–118, 2783, 2818, 2849–2850, 2821–2822, 2851–2852, 579, 2866–2868, 2854, 2870, 2859, 2861, 2833, 2857, 2869, 2836
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 2768, 26, 886, 2772, 2785, 2816, 777, 106–107, 2817, 117–118, 2818–2828, 2871, 2790, 2833, 2872, 2830–2832, 2873–2874, 2836
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2472, 2475, 2473, 2476, 2875–2876, 2354–2355, 2877–2881, 2482, 2882–2885, 2479, 2368, 2886–2889, 2484–2487, 2890–2891, 2490–2492, 2892–2894, 2496–2499, 2501, 2712, 2895, 2714, 2506–2507, 2896–2901
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 1372, 1296–1319, 1321–1324, 1374–1375, 1325, 2472, 2475, 2473, 2476, 2875, 2902, 2354–2355, 2877, 2903–2905, 2879–2880, 2906, 2376, 2907, 2883–2885, 2479, 2368, 2886–2889, 2484–2487, 2908, 2891, 2490–2492, 2909, 2893, 2910, 2496–2499, 2501, 2911–2913, 2506–2507, 2896, 2914–2918
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2919, 2484–2487, 2920–2921, 2490–2492, 2922–2924, 2496–2497, 2499, 2925–2927, 2507, 2928–2931
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2473, 2476, 2932, 2484–2487, 2933–2934, 2490–2492, 2935, 2923, 2936, 2496–2497, 2499, 2925, 2937–2938, 2507, 2928, 2939–2941
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 901, 887, 1373, 2434–2451, 2568–2569, 2454–2460, 2570–2571, 1337, 1340, 2572, 1338, 2573, 1341–1342, 116, 1343–1347, 2574–2575, 1351–1353, 1355–1356, 2576–2580, 2473, 2476, 2932, 2484–2487, 2933–2934, 2490–2492, 2935, 2923, 2936, 2496–2497, 2499, 2925, 2937–2938, 2507, 2928, 2939–2941
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2942–2944, 2363, 2876, 2354–2355, 2945, 2880, 2946, 2883–2885, 2479, 2368, 2886–2889, 2484–2487, 2890, 2947, 2490–2492, 2948–2950, 2496–2497, 2499, 2501, 2951–2952, 2507, 2896, 2953–2955
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2942, 2956, 2363, 2902, 2354–2355, 2957, 2880, 2958, 2883–2885, 2479, 2368, 2886–2889, 2484–2487, 2908, 2947, 2490–2492, 2959, 2949, 2960, 2496–2497, 2499, 2501, 2961–2962, 2507, 2896, 2963–2965
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2473, 2476, 2875–2876, 2354–2355, 2877–2881, 2482, 2882–2885, 2479, 2368, 2886–2889, 2484–2487, 2890, 2947, 2490–2492, 2948–2950, 2496–2497, 2499, 2501, 2594, 2593, 2507, 2896, 2966–2967, 2954, 2968
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 901, 887, 1373, 2434–2462, 1337–1338, 2463, 1340–1342, 116, 1343–1347, 2464–2465, 1350–1353, 1355–1358, 2466–2467, 1359, 2473, 2476, 2875, 2902, 2354–2355, 2877, 2903–2905, 2879–2880, 2906, 2376, 2907, 2883–2885, 2479, 2368, 2886–2889, 2484–2487, 2908, 2947, 2490–2492, 2959, 2949, 2960, 2496–2497, 2499, 2501, 2969–2970, 2507, 2896, 2971–2972, 2964, 2973
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 439, 418, 2277, 440, 2278, 112, 120, 2975
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 2262–2268, 112, 120, 2975
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 439, 418, 2277, 440, 2278, 2975
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 2262–2268, 2975
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 2262–2268, 112, 120, 2975–2976
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 439, 418, 2277, 440, 2278, 112, 120, 2977
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 2262–2268, 112, 120, 2977
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 439, 418, 2277, 440, 2278, 2977
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 2262–2268, 2977
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 2262–2268, 112, 120, 2977, 2976
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2262–2268, 112, 120, 2977, 2399, 134–140, 2381, 142, 2400, 144, 2401–2402, 2978, 2404–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 2691, 2979–2982, 2693, 2983–2994
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 1771, 2995–3010
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 439, 418, 2254, 440, 2255, 112, 120, 2396–2399, 134–140, 2381, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 439, 418, 2277, 440, 2278, 112, 120, 2396–2399, 134–140, 2381, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 452, 439, 418, 2276, 2396–2399, 159, 135–140, 2389, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2262–2268, 2396–2399, 159, 135–140, 2389, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 3011, 2397, 3012–3013, 2243, 137–140, 2244, 2251, 142, 3014, 144, 2401, 3015–3019, 2387, 3020, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 2396–2399, 2243, 137–140, 2244, 2251, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 3021–3022, 2398–2399, 2243, 137–140, 2244, 2251, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 3023–3024, 2398–2399, 2243, 137–140, 2244, 2251, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 3021, 3025, 2398–2399, 2243, 137–140, 2244, 2251, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 3023, 3026, 2398–2399, 2243, 137–140, 2244, 2251, 142, 2400, 144, 2401–2406, 2387, 2407, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2691, 3027, 2397, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 3028, 2994, 2243, 137–140, 2244, 2251, 142, 3029, 144, 2401, 3030–3034, 2387, 3035, 150–154, 151–153, 2246, 2236–2242, 151–153, 157, 157, 2247–2248, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 112, 120, 439, 418, 2254, 440, 2255, 2396–2397, 6, 2398–2399, 134–140, 2381, 142, 3036, 144, 3037, 2401, 3038–3041, 2404, 3042–3043, 2387, 3044, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 112, 120, 439, 418, 2277, 440, 2278, 2396–2397, 6, 2398–2399, 134–140, 2381, 142, 3036, 144, 3037, 2401, 3038–3041, 2404, 3042–3043, 2387, 3044, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 452, 439, 418, 2276, 2396–2397, 6, 2398–2399, 159, 135–140, 2389, 142, 3036, 144, 3037, 2401, 3038–3041, 2404, 3042–3043, 2387, 3044, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 2262–2268, 2396–2397, 6, 2398–2399, 159, 135–140, 2389, 142, 3036, 144, 3037, 2401, 3038–3041, 2404, 3042–3043, 2387, 3044, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 112, 120, 2262–2268, 2396–2397, 2976, 6, 2398–2399, 134–140, 2381, 142, 3036, 144, 3037, 2401, 3038–3041, 2404, 3042–3043, 2387, 3044, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 2243, 137–140, 2244, 3047, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–681, 2352, 683, 2353–2362, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 2213–2214, 1608, 108, 110, 113, 115, 124–126, 2215–2217, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 2243, 137–140, 2244, 3047, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–153, 157, 157, 2247–2248, 2256–2261, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680, 2624–2626, 2364, 2354–2355, 2378, 2357–2359, 2627–2631, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–683, 2363, 2353–2355, 2365–2372, 2664, 2358, 2665–2667, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 680–683, 2363, 2353–2355, 2365–2372, 2664, 2358, 2665–2667, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 2136, 2669, 594, 680–681, 2670, 683, 2363, 2353–2355, 2479, 2366–2372, 2664, 2358, 2671, 2666–2667, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 2401, 3049–3051, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 901, 887, 439, 418, 2254, 440, 2255, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2365–2375, 2358, 2376–2377, 112, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2222, 120, 2223–2225, 129, 127, 2226–2228, 3045–3046, 6, 134–140, 3055, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 901, 887, 2262–2268, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 1325, 1374–1375, 1328–1330, 594, 2363, 596–597, 2364, 2354–2355, 2479, 2366–2372, 2379, 2374–2375, 2358, 2376–2377, 108, 110, 113, 115, 124–126, 1373, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 3045–3046, 6, 159, 135–140, 3056, 142, 3048, 144, 3037, 3049–3050, 3041, 2384, 3052–3053, 2387, 3054, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok` — none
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
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 112, 120, 439, 418, 2254, 440, 2255, 3057
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 112, 120, 452, 439, 418, 2276, 3057
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 112, 120, 439, 418, 2277, 440, 2278, 3057
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 1372, 1296–1308, 2347, 1310, 2348–2350, 1314–1323, 2351, 2974, 1374–1375, 1328–1330, 6, 112, 120, 2262–2268, 3057
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 112, 120, 439, 418, 2254, 440, 2255, 3057, 2399, 134–140, 2381, 142, 2400, 144, 2401–2402, 2978, 2404–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 112, 120, 452, 439, 418, 2276, 3057, 2399, 134–140, 2381, 142, 2400, 144, 2401–2402, 2978, 2404–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 112, 120, 439, 418, 2277, 440, 2278, 3057, 2399, 134–140, 2381, 142, 2400, 144, 2401–2402, 2978, 2404–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 901, 887, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 2166–2167, 920–923, 1059–1060, 2168–2170, 1337–1338, 2218, 1340, 1332, 109, 111, 116, 2219–2225, 129, 127, 2226–2228, 2249–2250, 6, 112, 120, 2262–2268, 3057, 2399, 134–140, 2381, 142, 2400, 144, 2401–2402, 2978, 2404–2406, 2387, 2407, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 1372, 1306–1308, 3058, 2691, 3059, 112, 110, 113, 115, 111, 114, 116, 1332, 118, 3060–3062, 2994, 134–140, 3063, 142, 3064, 144, 3037, 2401, 3065–3067, 3041, 3032, 3068–3069, 2387, 3070–3074, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 2691, 3059, 112, 110, 113, 115, 111, 114, 116, 1332, 118, 3060, 3075–3076, 2994, 134–140, 3063, 142, 3029, 144, 2401, 3030, 3077, 3032–3034, 2387, 3035, 3071–3074, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 2691, 3059, 3078–3079, 2693, 2983–2984, 3080–3081, 3028, 3028, 2994
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 2600, 1284, 1388–1397, 6, 142, 604, 144, 612, 1291
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 901, 887, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1273, 1275, 1383, 473, 1384, 1276, 649, 620, 1277, 391, 1278–1280, 2599, 1387, 580, 685, 579, 2600, 1284, 1388–1390, 2601–2602, 6, 142, 604, 144, 612, 1291
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 901, 887, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1273, 1275, 1383, 473, 1384, 1276, 649, 620, 1277, 391, 1278–1280, 2599, 1387, 580, 685, 579, 650–651, 1284, 1388–1390, 2601–2602, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290–1293
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 901, 887, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1273, 1275, 1383, 473, 1384, 1276, 649, 620, 1277, 391, 1278–1280, 2599, 1387, 580, 685, 579, 650–651, 1284, 1388–1390, 2601–2602, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399, 1370–1371
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 901, 887, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1273, 1383, 473, 1384, 1275–1276, 649, 620, 1277, 391, 1278–1280, 1385–1387, 580, 685, 579, 650–651, 1284, 1388–1397, 654–656, 6, 142, 604, 144, 611–612, 1290, 1398–1399, 1370–1371
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 901, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 627, 2632, 629–630, 601–606, 151, 607–609, 130, 610, 142, 604, 144, 611–614, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157, 609, 130, 610, 142, 604, 144, 611–614, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384, 2635–2636, 2387–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 901, 594, 680–683, 2363, 2353–2355, 2365–2372, 2664, 2358, 2665–2667, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 901, 2136, 2669, 594, 680–681, 2670, 683, 2363, 2353–2355, 2479, 2366–2372, 2664, 2358, 2671, 2666–2667, 887, 112, 108, 110, 113, 115, 124–126, 118, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1337, 1340, 1383, 1338, 2270, 1332, 109, 111, 116, 2219–2222, 120, 2271–2272, 129, 127, 2226, 2273–2274, 2179–2180, 6, 134–140, 2275, 142, 2382, 144, 2401, 2383, 2634, 2384–2388, 150–154, 151–152, 155–156, 154, 151–152, 157
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 901, 2319, 1438, 1431, 108, 1439, 110–111, 115–116, 113–114, 1580–1583, 2303–2304, 1607, 1600, 1608, 1332, 1706–1707, 125–126, 2426, 118, 2320, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1338, 2178–2180, 2185, 2306, 2427, 2306, 3082, 2429–2432, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414–2415
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 901, 2319, 1438, 1431, 108, 1439, 110–111, 116, 114, 1607, 1600, 1608, 1332, 1706–1707, 118, 2320, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1338, 2178–2180, 2065–2067, 1599, 2075, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414–2415
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 901, 2319, 1438, 1431, 108, 1439, 110–111, 116, 114, 1607, 1600, 1608, 1332, 1706–1707, 3083, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1338, 2178, 3084–3085, 1393–1396, 3086, 2065–2067, 1599, 2075, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414, 3087
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 901, 2319, 1431, 110–111, 116, 114, 1332, 118, 2320, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1338, 2178–2180, 2421–2425
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 901, 2319, 1438, 1431, 108, 1439, 110–111, 116, 114, 1607, 1600, 1608, 1332, 1706–1707, 118, 2320, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1059–1060, 2168, 1382, 2177, 1338, 2178–2180, 2200, 2204, 2416, 1504, 2417–2419, 2065–2066, 1599, 2420, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414–2415
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 901, 2319, 1438, 1431, 108, 1439, 110–111, 116, 114, 1607, 1600, 1608, 1332, 1706–1707, 3083, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1338, 2178, 3084–3085, 1393–1396, 3086, 2200, 2204, 2416, 1504, 2417–2419, 2065–2066, 1599, 2420, 2069, 2076–2078, 1534, 2079, 2071, 2080, 2073–2074, 2081–2082, 2077–2078, 2414, 3087
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields16_of_checkLinked_pinned` — 901, 794, 902–904, 787, 905–909, 880, 910–911, 1378, 912, 1379, 913–914, 1380–1381, 920–923, 1382, 1338, 2178, 3084–3085, 1393–1396, 3086
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 595, 3088–3090
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 3091, 3088
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 3092–3093, 620–621, 3094–3108, 2211
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 3109–3112, 620, 3113, 684, 3114–3115, 3100, 3116–3125, 2211
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 3126–3128, 2611–2612, 3129–3133, 2211
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 3109–3110, 3134–3136, 2611–2612, 3129–3131, 3137–3138, 2211
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 3109–3110, 3134–3136, 2611–2612, 3129–3131, 3137–3142
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 3143–3145, 3122–3123, 3129–3131, 3146, 3133, 3108, 2211
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 3143–3145, 3122–3123, 3129–3131, 3146, 3133, 3139, 3147–3148, 3140–3141, 3149, 3108
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 3109–3110, 3134–3135, 3150, 3122–3123, 3129–3131, 3151, 3138, 2211
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 3109–3110, 3134–3135, 3150, 3122–3123, 3129–3131, 3151, 3138–3141, 3152
* `Refine.StarkVerifier.FixedSource.count` — 1438, 1432–1433, 1495, 1447, 3153–3155
* `Refine.StarkVerifier.FixedSource.pairs` — 1438, 1432–1433, 1495, 1447, 3156, 1568, 3154, 3157–3158
* `Refine.StarkVerifier.FixedSource.rows` — 1438, 1432–1433, 1495, 1447, 1431, 1439, 1621, 3159, 1903, 3160, 1555, 3100, 3154, 3161–3166
* `Refine.StarkVerifier.FixedSource.transfer` — 1438, 1432–1433, 1495, 1447, 3167–3168, 3154, 3169–3170
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 1431, 1504, 1509, 1505, 2433
* `WireBridge.FixedChild.pinned_of_domain` — 1431, 1504, 1509, 1621, 1505, 2433, 3171–3172
* `WireBridge.FixedChild.pinned_of_log23` — 1431, 1504, 1509, 1505, 2433, 3173
* `WireBridge.FixedChild.reject_claim_change` — 1439, 1431, 1504, 1509, 3174–3178
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 3179–3194, 1431, 1504, 1509, 1621, 3195–3197, 3171, 3198–3203
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 3204–3205, 1431, 1504, 1509, 1621, 3206–3215, 3171, 3198, 3216–3217, 3199, 3218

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
[43] open  {W_aux} : Type u_1
[44] open  evalPointArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[45] open  targetsArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[46] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[47] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[48] open  hNv : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv
[49] open  hN : Q + Nv ≤ 2 ^ 128
[50] open  proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux → ByteArray
[51] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[52] open (local)  s : Cryptix.CertiFRI.Qrom.COState (Cryptix.CertiFRI.Qrom.VerState Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY W_aux Nv) Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY
[53] open (local)  a : Forge s
[54] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[55] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[56] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[57] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[58] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[59] open (local)  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[60] open (local)  a : d.isWhir = true
[61] open  em : Cryptix.CertiWHIR.ExtraMaskOpening
[62] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[63] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[64] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[65] open  {RestView} : Type u_1
[66] open  [inst] : Fintype RestView
[67] open  {S} : ℕ
[68] open  {N_RO} : ℕ
[69] open  {Row} : Type
[70] open  {Digest} : Type
[71] open  [inst] : DecidableEq Row
[72] open  [inst] : DecidableEq Digest
[73] open  [inst] : Fintype Digest
[74] open  [inst] : Nonempty Digest
[75] open  hSb : S ≤ 2 ^ 11
[76] open  hN : N_RO ≤ 2 ^ 128
[77] open  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[78] open  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[79] open  hxs : Function.Injective xs
[80] open  hnz : ∀ (i : Fin 520), xs i ≠ 0
[81] open  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[82] open  hmsb : msbCoord ≠ 0
[83] open  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[84] open  γ : Cryptix.CertiFRI.P3.Fp5Model
[85] open  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[86] open  hρ : ρ ≠ 0
[87] open  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[88] open  depth : ℕ
[89] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[90] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[91] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[92] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[93] open (local)  evalPoint : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[94] open (local)  targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[95] open (local)  em : Cryptix.CertiWHIR.ExtraMaskOpening
[96] open (local)  proof : ByteArray
[97] open (local)  root0 : Cryptix.CertiFRI.P3.Digest64
[98] open (local)  maskTarget : Cryptix.CertiFRI.P3.GoldilocksExt5
[99] open (local)  a : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith Cryptix.CertiWHIR.blake2bWhirOracle p evalPoint targets (some em) proof = some (root0, maskTarget)
[100] open (local)  evalPoint : Fin 23 → Cryptix.CertiFRI.P3.Fp5Model
[101] open (local)  a : Cryptix.CertiWHIR.WhirZkWithWeight.SuffixKerSurj Cryptix.CertiFRI.P3.Fp5Model.embedHom hSN xs (Cryptix.CertiWHIR.WhirZkWithWeight.eqWeights evalPoint)
[102] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[103] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[104] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[105] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[106] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[107] open  {entry} : String
[108] open  {vkA} : ByteArray
[109] open  {vkV} : ByteArray
[110] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[111] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[112] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[113] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[114] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[115] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[116] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[117] open  {idx} : ℕ
[118] open  {rowCap} : ℕ
[119] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[120] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[121] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[122] open  {Qsem} : Ix.Cert.IxVMBridge.Digest16 → Ix.Cert.IxVMBridge.Digest16 → Prop
[123] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest16), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[124] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[125] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[126] open  hsA : kA.toPinnedSystem = some sysA
[127] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[128] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[129] open  hsV : kV.toPinnedSystem = some sysV
[130] open (local)  claimsBytes : ByteArray
[131] open (local)  proofBytes : ByteArray
[132] open (local)  maxLogDeg? : Option ℕ
[133] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[134] open (local)  preparedA : Aiur.Modules.Prepared progA
[135] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[136] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[137] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[138] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[139] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[140] open (local)  κ : ℕ → ℕ → ℝ
[141] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[142] open (local)  A : Type
[143] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[144] open (local)  Q : ℕ
[145] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[146] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[147] open (local)  a : Class A adv root
[148] open (local)  W : Bool → ℕ
[149] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[150] open (local)  d : ℕ
[151] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[152] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[153] open (local)  a : Valid l n
[154] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[155] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[156] open (local)  a : R.Good l n
[157] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[158] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[159] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[160] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[161] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[162] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[163] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[164] open  h : Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk = true
[165] open  {Msg} : Type u_1
[166] open  {Chal} : ℕ → Type u_2
[167] open  [inst] : (i : ℕ) → Fintype (Chal i)
[168] open  {X} : Type u_3
[169] open  {W} : Type u_4
[170] open  {Y} : Type u_5
[171] open  [inst] : Fintype X
[172] open  [inst] : DecidableEq X
[173] open  [inst] : Fintype W
[174] open  [inst] : Fintype Y
[175] open  [inst] : Nonempty Y
[176] open  {Node} : Type
[177] open  {Witness} : Type
[178] open  {r} : ℕ
[179] open  {doomed} : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
[180] open  {ε} : ℕ → ℝ
[181] open  {ε_rbr} : ℝ
[182] open  hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε
[183] open  hε : ∀ i < r, ε i ≤ ε_rbr
[184] open  hε0 : 0 ≤ ε_rbr
[185] open  hε_v7 : ε_rbr ≤ 3 / 4 / 2 ^ 261
[186] open  hnil : doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil
[187] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)
[188] open  extractChal : (i : ℕ) → Y → Chal i
[189] open  hExtract : ∀ (i : ℕ) (p : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[190] open  {V} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[191] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x u)
[192] open  alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y
[193] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V
[194] open  bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[195] open  hN : Q + bq.total ≤ 2 ^ 128
[196] open  extractNode : (X → Option Y) → Node → Option Witness
[197] open  childrenOf : (X → Option Y) → Node → List Node
[198] open  queriesOf : Node → List (X × Y)
[199] open  ValidW : Witness → Prop
[200] open  rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node
[201] open  d : ℕ
[202] open  Accepts : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[203] open  hTreeAcc : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d
[204] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true
[205] open  hval : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → ∀ (n : Node) (w : Witness), extractNode s.2 n = some w → ¬ValidW w → ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬doomed i t
[206] open  [inst] : DecidablePred fun s => Accepts s ∧ ¬∃ t, Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid ValidW t
[207] open  {expectedInnerVkDigest64} : ByteArray
[208] open  {claimsBytes} : ByteArray
[209] open  {envelope} : ByteArray
[210] open  {hdr} : Ix.Cert.Whir.WhirEnvelopeHeaderV2
[211] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = Except.ok hdr
[212] open  hzkF : hdr.zk = false
[213] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[214] open (local)  i : ℕ
[215] open (local)  hi : i < cfg.phaseTable.size
[216] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[217] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[218] open (local)  D : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[219] open (local)  res : Ix.Cert.Whir.BoundVerifier.VerifiedWhirV2Envelope
[220] open (local)  a : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With (Ix.Cert.Whir.BoundVerifierSound.qromWhirVerHop4Backend D) expectedInnerVkDigest64 claimsBytes envelope = Except.ok res
[221] open (local)  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[222] open (local)  hop3Cfg : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[223] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag
[224] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag 16 349
[225] open (local)  a : cfg.dagLen = dag.size
[226] open (local)  a : cfg.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag
[227] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 2 (Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatchInitialClaimM (Cryptix.CertiWHIR.Exec.TraceExtract.macroRowToModel wit.wCur) (Cryptix.CertiWHIR.Exec.TraceExtract.shiftInToModel wit.wShift) wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel wit.gammaSh.toModel) t_i
[228] open (local)  c : Fin 20
[229] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 5 (wit.lamNum.toModel * wit.vNum.toModel + wit.lamDen.toModel * wit.vDen.toModel) t_i
[230] open (local)  hi : i < dag.size
[231] open (local)  a : hop3Cfg.isValid = true
[232] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs
[233] open (local)  a : i < 8
[234] open (local)  j : ℕ
[235] open (local)  a : j < 7
[236] open (local)  viaBridge : Bool
[237] open (local)  t : Ix.Cert.Whir.Hop3Tier
[238] open (local)  p : Ix.Cert.Whir.Hop4Preset
[239] open (local)  hi : i < c.phaseTable.size
[240] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[241] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[242] open  hzkT : hdr.zk = true
[243] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[244] open (local)  a : hdr.viaM24Bridge = false
[245] open (local)  a : hdr.viaM24Bridge = true
[246] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec cfg4a p4a vkC clC h3C tape.dagRegs
[247] open (local)  hi : i < cfg4a.phaseTable.size
[248] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[249] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[250] open (local)  D4a : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[251] open (local)  dag4a : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[252] open (local)  hop4aEnv : ByteArray
[253] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag4a
[254] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag4a 16 349
[255] open (local)  a : cfg4a.dagLen = dag4a.size
[256] open (local)  a : cfg4a.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag4a
[257] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D4a) cfg4a p4a vkC clC h3C hop4aEnv = true
[258] open (local)  hi : i < dag4a.size
[259] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape4a.dagRegs
[260] open (local)  {W_aux4a} : Type
[261] open (local)  [inst] : Fintype W_aux4a
[262] open (local)  eval4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[263] open (local)  targets4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[264] open (local)  {advU4a} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[265] open (local)  _hAdvU4a : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU4a k)
[266] open (local)  {ψ04a} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[267] open (local)  _hψ04a : Cryptix.CertiFRI.Qrom.IsUnitState ψ04a
[268] open (local)  {Q4a} : ℕ
[269] open (local)  {Nv4a} : ℕ
[270] open (local)  _hNv4a : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv4a
[271] open (local)  _hN4a : Q4a + Nv4a ≤ 2 ^ 128
[272] open (local)  proofOf4a : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a → ByteArray
[273] open (local)  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Aggr.RelativizedQrom.hop4aM24QromCtxForPreset hdr.preset eval4a targets4a) fun s => proofOf4a (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[274] open (local)  {RestView} : Type
[275] open (local)  [inst] : Fintype RestView
[276] open (local)  {S} : ℕ
[277] open (local)  {N_RO} : ℕ
[278] open (local)  {Row} : Type
[279] open (local)  {Digest} : Type
[280] open (local)  [inst] : DecidableEq Row
[281] open (local)  [inst] : DecidableEq Digest
[282] open (local)  [inst] : Fintype Digest
[283] open (local)  [inst] : Nonempty Digest
[284] open (local)  hSb : S ≤ 2 ^ 11
[285] open (local)  _hN_RO : N_RO ≤ 2 ^ 128
[286] open (local)  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[287] open (local)  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[288] open (local)  _hxs : Function.Injective xs
[289] open (local)  _hnz : ∀ (i : Fin 520), xs i ≠ 0
[290] open (local)  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[291] open (local)  _hmsb : msbCoord ≠ 0
[292] open (local)  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[293] open (local)  γ : Cryptix.CertiFRI.P3.Fp5Model
[294] open (local)  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[295] open (local)  _hρ : ρ ≠ 0
[296] open (local)  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[297] open (local)  depth : ℕ
[298] open (local)  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[299] open (local)  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[300] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[301] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[302] open (local)  wEval : Fin (2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model
[303] open (local)  targets : Fin 20 → Cryptix.CertiFRI.P3.Fp5Model
[304] open (local)  _htargets : ∀ (c : Fin 20), targets c = ∑ a, wEval a * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[305] open (local)  d1 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[306] open (local)  d2 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[307] open (local)  a : d1.isV7 = true
[308] open (local)  a : d2.isV7Zk = true
[309] open (local)  {nRo} : ℕ
[310] open (local)  {unopened} : ℕ
[311] open (local)  a : nRo ≤ 2 ^ 128
[312] open (local)  a : unopened ≤ 2 ^ 64
[313] open (local)  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[314] open (local)  {L_total} : ℕ
[315] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[316] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[317] open (local)  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[318] open (local)  _hch : ch.Ok
[319] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[320] open (local)  opened : Finset (Fin L_total)
[321] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[322] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[323] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[324] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[325] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[326] open (local)  logTraceHeight : ℕ
[327] open (local)  _hlogN : 13 ≤ logTraceHeight
[328] open (local)  arities : List ℕ
[329] open (local)  numMainCols : ℕ
[330] open (local)  numLogupCols : ℕ
[331] open (local)  numCircuits : ℕ
[332] open (local)  halfQuotientSlices : ℕ
[333] open (local)  randomizerWidth : ℕ
[334] open (local)  hq1 : 1 ≤ halfQuotientSlices
[335] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[336] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[337] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[338] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[339] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[340] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[341] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[342] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[343] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[344] open (local)  a : N_RO ≤ 2 ^ 128
[345] open (local)  a : L_total ≤ 2 ^ 29
[346] open (local)  _hlogN : 12 ≤ logTraceHeight
[347] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[348] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[349] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[350] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[351] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[352] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[353] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[354] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[355] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[356] open (local)  _hN : N_RO ≤ 2 ^ 128
[357] open (local)  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[358] open (local)  {xs} : Fin 504 → Cryptix.CertiFRI.P3.GoldilocksField
[359] open (local)  _hnz : ∀ (i : Fin 504), xs i ≠ 0
[360] open (local)  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[361] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[362] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[363] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[364] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[365] open (local)  evalPoint : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[366] open (local)  wEval : Fin (2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[367] open (local)  {xs} : Fin 512 → Cryptix.CertiFRI.P3.GoldilocksField
[368] open (local)  _hnz : ∀ (i : Fin 512), xs i ≠ 0
[369] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[370] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[371] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[372] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[373] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[374] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[375] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[376] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[377] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[378] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[379] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[380] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[381] open  {Msg} : Type
[382] open  {Chal} : ℕ → Type
[383] open  {X} : Type
[384] open  {W} : Type
[385] open  {Y} : Type
[386] open  hExtract : ∀ (i : ℕ) (P : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE P e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => P (extractChal i y)) e
[387] open  {VU} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[388] open  hVU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (VU x u)
[389] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU
[390] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true
[391] open  {vkBytes} : ByteArray
[392] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = Except.ok ()
[393] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7Key
[394] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes = some k
[395] open  {pb} : Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof
[396] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb
[397] open  V : Cryptix.CertiFRI.Exec.Stark.Variant Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64
[398] open  hslots : k.sys.fri.numQueries + 1 ≤ slots
[399] open  r : ℕ
[400] open  {X} : Type u_1
[401] open  {W} : Type u_2
[402] open  {Y} : Type u_3
[403] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[404] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width
[405] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[406] open  obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64
[407] open  hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiFRI.Oracle.FractionLE (fun y => obs x y = some z) (1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64))
[408] open  {V_u} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[409] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V_u x u)
[410] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[411] open  Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[412] open  [inst] : DecidablePred Forge
[413] open  hForge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Forge s → Cryptix.CertiFRI.Qrom.DbHasFlip r (Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨ Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2
[414] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = Except.ok ()
[415] open  {ChildVerify} : ByteArray → ByteArray → Prop
[416] open  {bind} : Ix.Cert.Aggr.ClaimsBindingV7
[417] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[418] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[419] open  {Valid} : Address → (Address → Prop) → Address → Prop
[420] open  hLeafStep : ∀ (b : Address) (Ax : Address → Prop) (leaf : Ix.Cert.Aggr.HashAcyclicity.OrderedLeaf Address), (∀ (x : Address), leaf.S x → sem.Checked b Ax (fun x => False) (fun x => False) x) → (∀ (x y : Address), leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) → (∀ (a : Address), leaf.A a → Valid b Ax a) → ∀ (s : Address), leaf.S s → Valid b Ax s
[421] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[422] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[423] open (local)  b : Address
[424] open (local)  S : Address → Prop
[425] open (local)  Ax : Address → Prop
[426] open (local)  a : members (b, S, Ax)
[427] open (local)  x : Address
[428] open (local)  a : S x
[429] open  {mode} : Aggr.ValidatorMode Address
[430] open  {S} : Address → Prop
[431] open  {Ax} : Address → Prop
[432] open  hDis : mode.isBindingDischarged = true
[433] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[434] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[435] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim rootStmt
[436] open (local)  a : Ix.Cert.Aggr.stmtIsUnlinkedV7 rootStmt
[437] open (local)  vp : Ix.Cert.Aggr.VerifiedChildProofV7 ChildVerify
[438] open (local)  a : vp ∈ t.childProofs
[439] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[440] open  hWf : WellFounded fun y x => sem.Dep x y
[441] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[442] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[443] open  b : Address
[444] open  S : Address → Prop
[445] open  Ax : Address → Prop
[446] open  a : members (b, S, Ax)
[447] open  x : Address
[448] open  a : S x
[449] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[450] open  {α} : Type
[451] open  {β} : Type
[452] open  {accepts} : Ix.DynamicLink.TraceRelation
[453] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[454] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[455] open  {encode} : α → β → Array UInt64
[456] open  {R} : α → β → Prop
[457] open  {x} : α
[458] open  {y} : β
[459] open  hEnc : encode x y = s.expectedMultiStarkClaim
[460] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[461] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[462] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[463] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[464] open  {b} : Address
[465] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[466] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[467] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[468] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[469] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[470] open  {cfg} : Aiur.Optimized.Depth.Config
[471] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[472] open  bits : cfg.bits ≤ 24
[473] open  {id} : String → Except String ℕ
[474] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[475] open  activated : plan.WellFormedActivation
[476] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[477] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[478] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[479] open  ivlsOf : ℕ → List (ℕ × ℕ)
[480] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[481] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[482] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[483] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[484] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[485] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[486] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[487] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[488] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[489] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[490] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[491] open  outside : root.channel ∉ cfg.names
[492] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[493] open  hrows_len : rows.length ≤ 2 ^ 39
[494] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[495] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[496] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[497] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[498] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[499] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[500] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[501] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[502] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[503] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[504] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[505] open (local)  a : c ∈ calls
[506] open (local)  v : Aiur.SourceValue MultiStark.F
[507] open (local)  a : v ∈ c.args
[508] open (local)  n : ℕ
[509] open (local)  a : 21 ≤ n
[510] open  {γ} : Type
[511] open  {δ} : Type
[512] open  {ε} : Type
[513] open  {κ} : Type
[514] open  {ι} : Type
[515] open  {sem} : Aggr.AggrSemantics α β γ δ ε κ ι
[516] open  {batchClaim} : ℕ → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop
[517] open  {mode} : Aggr.ValidatorMode δ
[518] open  {S0} : α → Prop
[519] open  {A0} : α → Prop
[520] open  {Ax0} : β → Prop
[521] open  {S1} : α → Prop
[522] open  {A1} : α → Prop
[523] open  {Ax1} : β → Prop
[524] open  {S2} : α → Prop
[525] open  {A2} : α → Prop
[526] open  {Ax2} : β → Prop
[527] open  {S3} : α → Prop
[528] open  {A3} : α → Prop
[529] open  {Ax3} : β → Prop
[530] open  {Sout} : α → Prop
[531] open  {Aout} : α → Prop
[532] open  {AxOut} : β → Prop
[533] open  hUnl : mode.isLinked = false
[534] open  d0 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S0 A0 Ax0 (fun x => False) fun x => False)
[535] open  d1 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S1 A1 Ax1 (fun x => False) fun x => False)
[536] open  d2 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S2 A2 Ax2 (fun x => False) fun x => False)
[537] open  d3 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S3 A3 Ax3 (fun x => False) fun x => False)
[538] open  hFlat : Ix.Cert.Aggr.QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[539] open  hAx4 : Ix.Cert.Aggr.AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut
[540] open (local)  a : β
[541] open (local)  x : α
[542] open (local)  a : A0 x ∨ A1 x ∨ A2 x ∨ A3 x
[543] open (local)  a : ¬Aout x
[544] open (local)  a : Aggr.ValidatorMode.bindingCond sem.BindingValid mode
[545] open  hStruct : Ix.Cert.Aggr.QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[546] open  {elabClaimBytes} : ByteArray
[547] open  {targetClaimBytes} : ByteArray
[548] open  {srcBytes} : ByteArray
[549] open  {importBundle?} : Option Ix.Frontend.VerifyElabV1.ImportBundleV1
[550] open  {targetConstName?} : Option Ix.Name
[551] open  {surfaceMatches} : Array (Ix.Name × Array Ix.Frontend.ImportManifest.SurfaceMatchArm)
[552] open  {adviceMap} : List (Ixon.Univ × Ixon.Univ)
[553] open  {maxMinor?} : Option UInt8
[554] open  {expectedBinding?} : Option AddressV1
[555] open  {expectedSpec?} : Option AddressV1
[556] open  {allowedAxiomSets} : Array AddressV1
[557] open  {link} : Ix.Frontend.VerifyElabV1.PairedElabLinkV1
[558] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? expectedBinding? expectedSpec? allowedAxiomSets = Except.ok link
[559] open (local)  ax : AddressV1
[560] open (local)  a : ctx.axioms = some ax
[561] open (local)  rtDig : AddressV1
[562] open (local)  a : link.elabResult.roleTableDigest? = some rtDig
[563] open  {expectedSpec} : AddressV1
[564] open  {expectedBinding} : AddressV1
[565] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1Pinned elabClaimBytes targetClaimBytes srcBytes expectedSpec expectedBinding importBundle? targetConstName? surfaceMatches adviceMap maxMinor? allowedAxiomSets = Except.ok link
[566] open  {claimBytes} : ByteArray
[567] open  {res} : Ix.Frontend.VerifyElabV1.VerifiedElabV1
[568] open  h : Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1 claimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? = Except.ok res
[569] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[570] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[571] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[572] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[573] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[574] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[575] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[576] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[577] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[578] open  key : Cryptix.CertiFRI.P3.Wire.Key
[579] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[580] open  hsys : key.toPinnedSystem = some sys
[581] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[582] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[583] open  {proofBytes} : ByteArray
[584] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[585] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[586] open (local)  a : hdr ∈ pb.batch.preamble.headers
[587] open (local)  pos : ℕ
[588] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[589] open (local)  k : ℕ
[590] open (local)  a : k ∈ hdr.logDegrees
[591] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[592] open (local)  a : p ∈ pb.batch.proofs
[593] open (local)  a : k ∈ p.logDegrees
[594] open  {profile} : String
[595] open  {key} : ByteArray
[596] open  {claims} : ByteArray
[597] open  {proof} : ByteArray
[598] open  {fixed} : ByteArray
[599] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[600] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[601] open (local)  {A} : Type
[602] open (local)  {Att} : Type
[603] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[604] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[605] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[606] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[607] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[608] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[609] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[610] open (local)  compactBytes : ByteArray
[611] open (local)  W : ℕ
[612] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[613] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[614] open (local)  output : A → ByteArray × ByteArray
[615] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[616] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[617] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[618] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[619] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[620] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[621] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[622] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[623] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[624] open  hsys : k.toSystem = some sys
[625] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[626] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[627] open  bs : ByteArray
[628] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[629] open (local)  fixed : ByteArray
[630] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[631] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[632] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[633] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[634] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[635] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[636] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[637] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[638] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[639] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[640] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[641] open (local)  a : k.toSystem = some sys
[642] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[643] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[644] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[645] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[646] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[647] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[648] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[649] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[650] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[651] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[652] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[653] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[654] open  hbl : key.params.logBlowup = 2
[655] open  hqn : 128 ≤ key.params.numQueries
[656] open  hqpow : key.params.queryPowBits = 20
[657] open (local)  d : Cryptix.CertiFRI.P3.Digest
[658] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[659] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[660] open (local)  output : A → ByteArray × ByteArray × ByteArray
[661] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true
[662] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes proofBytes = some pb
[663] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[664] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true
[665] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7ZkKey
[666] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey vkBytes = some k
[667] open  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[668] open  {L_total} : ℕ
[669] open  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[670] open  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[671] open  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[672] open  hch : ch.Ok
[673] open  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[674] open  opened : Finset (Fin L_total)
[675] open  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[676] open  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[677] open  hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[678] open  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[679] open  hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[680] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[681] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[682] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[683] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[684] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[685] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[686] open  hsys : key.toSystem = some sys
[687] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[688] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[689] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[690] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[691] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[692] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[693] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[694] open  env : Ix.Environment
[695] open  roots : List Ix.Name
[696] open  sub : Ix.Environment
[697] open  ixe : Ixon.Env
[698] open  failures : Ix.Cert.Failures
[699] open  t : Ix.Kernel.RoleTable
[700] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[701] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[702] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[703] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[704] open  a : Ix.Cert.NoFailure failures sub
[705] open  a : Ix.Cert.PublishedRolesBound t ixe
[706] open  a : Ix.Cert.PublishedAgree ixe
[707] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[708] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[709] open (local)  n : Ix.Name
[710] open (local)  ci : Ix.ConstantInfo
[711] open (local)  a : sub.consts.get? n = some ci
[712] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[713] open (local)  a : c ∈ envQ.consts
[714] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[715] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[716] open (local)  V : Type w
[717] open (local)  [inst] : Ix.Kernel.SetTheory V
[718] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[719] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[720] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[721] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[722] open (local)  ρ : Ix.Kernel.BVarIdx → V
[723] open (local)  a : (n, ci) ∈ sub.consts.toList
[724] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[725] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[726] open  {vk} : ByteArray
[727] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[728] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[729] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[730] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[731] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[732] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[733] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[734] open  {Pub} : Type
[735] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[736] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[737] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[738] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[739] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[740] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[741] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[742] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[743] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[744] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[745] open  viaBridge : Bool
[746] open  t : Ix.Cert.Whir.Hop3Tier
[747] open  p : Ix.Cert.Whir.Hop4Preset
[748] open (local)  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[749] open (local)  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[750] open (local)  {claim} : Cryptix.CertiFRI.P3.Digest64
[751] open (local)  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[752] open (local)  {tape} : Cryptix.CertiWHIR.Hop4Air.FsmTape
[753] open (local)  {maxSteps} : ℕ
[754] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t)) innerVk claim tape.dagRegs
[755] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[756] open (local)  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[757] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) innerVk claim hop3Vk tape.dagRegs
[758] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[759] open  {busCode} : UInt64
[760] open  {innerClaimsBytes} : ByteArray
[761] open  {narrowClaimsBytes} : ByteArray
[762] open  hHop25 : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode innerClaimsBytes = Except.ok narrowClaimsBytes
[763] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = Except.ok hdr
[764] open (local)  a : prog.isHop25 = true
[765] open (local)  i : Fin 16
[766] open (local)  c2 : ByteArray
[767] open (local)  a : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode c2 = Except.ok narrowClaimsBytes
[768] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody = true
[769] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs
[770] open  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[771] open  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[772] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[773] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[774] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody h4aC? = true
[775] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs
[776] open  V : Type w
[777] open  [inst] : Ix.Kernel.SetTheory V
[778] open  {source} : Environment
[779] open  {constants} : List (Name × ConstantInfo)
[780] open  {workers} : ℕ
[781] open  {log} : String → IO Unit
[782] open  {certSource} : IO Environment
[783] open  {strip} : Ixon.Env → Ixon.Env
[784] open  {prefetch} : Bool
[785] open  {onBinders} : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit
[786] open  {modeCheck} : Ix.CompileM.ModeChecker
[787] open  {limits} : Ix.Kernel.Admission.Limits
[788] open  {circuitMeta} : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)
[789] open  {allowedAliases} : Option (List (Ix.Name × Ix.Name))
[790] open  {rw} : ST.Internal.Void IO.RealWorld
[791] open  {rw'} : ST.Internal.Void IO.RealWorld
[792] open  {out} : Ix.CompileM.CertifiedOut
[793] open  {artifact} : Ixon.Env
[794] open  {bytes} : ByteArray
[795] open  hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource strip true prefetch Ix.CompileM.BinderDataMode.inline onBinders modeCheck limits circuitMeta allowedAliases rw = EST.Out.ok (Except.ok (out, Ix.CompileM.Finalization.done artifact bytes)) rw'
[796] open (local)  allowed : List (Ix.Name × Ix.Name)
[797] open (local)  a : allowedAliases = some allowed
[798] open (local)  n₁ : Ix.Name
[799] open (local)  n₂ : Ix.Name
[800] open (local)  a : Ix.Cert.AliasFiberCollapsed preStrip sub n₁ n₂
[801] open (local)  p : Ix.Name × Ix.Name
[802] open (local)  a : p ∈ allowed
[803] open (local)  a : Ix.Cert.readingAt preStrip t cx c = some e
[804] open (local)  a : Ix.Cert.readingAt preStrip t✝ cx c = some t
[805] open (local)  a : Ix.Cert.quotientKey preStrip t n ≠ Ix.Kernel.sorryAxName
[806] open (local)  a : (Ix.Cert.quotientKey preStrip t n).isCompilerTrust = false
[807] open (local)  a : Address
[808] open (local)  a : a ∈ order
[809] open (local)  b : ByteArray
[810] open (local)  a : (a, b) ∈ Ix.Cert.blobsOf out.env order
[811] open (local)  a : Ix.Cert.readingAt out.env t cx c = some e
[812] open (local)  a : Ix.Cert.readingAt out.env t✝ cx c = some t
[813] open (local)  a : Ix.Cert.quotientKey out.env t n ≠ Ix.Kernel.sorryAxName
[814] open (local)  a : (Ix.Cert.quotientKey out.env t n).isCompilerTrust = false
[815] open (local)  members : List (Ix.Name × Ix.ConstantInfo)
[816] open (local)  p : Ix.Name × Ix.ConstantInfo
[817] open (local)  a : p ∈ members
[818] open (local)  a : p ∈ sub.consts.toList
[819] open (local)  a : Ix.Cert.quotientKey preStrip t p.1 ≠ Ix.Kernel.sorryAxName
[820] open (local)  a : (Ix.Cert.quotientKey preStrip t p.1).isCompilerTrust = false
[821] open (local)  a : out.annotated = true
[822] open  V : Type u
[823] open  {statement} : Ix.HostAdmission.Statement
[824] open  checked : Ix.HostAdmission.Checked statement artifact limits
[825] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[826] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[827] open (local)  T : V
[828] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[829] open  checker : Address
[830] open  expected : Address
[831] open  raw : ByteArray
[832] open  artifact : Ixon.Env
[833] open  limits : Ix.Kernel.Admission.Limits
[834] open  statement : Ix.HostAdmission.Statement
[835] open  h : Ix.HostAdmission.V2.verifyAddressed checker expected raw artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[836] open (local)  entry : Address × ByteArray
[837] open (local)  a : entry ∈ checked.run.prepared.records
[838] open (local)  a : entry ∈ checked.run.prepared.blobs
[839] open (local)  r : Ix.Kernel.Role
[840] open (local)  a : r ∈ Ix.Kernel.Role.trustAnchorsPinned
[841] open (local)  a : r ∈ Ix.Kernel.preludeShape.flatten
[842] open  address : Address
[843] open  bytes : ByteArray
[844] open  settings : Ix.Kernel.Host.Resolved
[845] open  allowCustom : Bool
[846] open  checker? : Option Address
[847] open  h : (Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0
[848] open  {checked} : Ix.HostAdmission.Checked statement artifact limits
[849] open  h : Ix.HostAdmission.certify artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[850] open  V : Type v
[851] open  {pins} : Ix.Kernel.Admission.RolePins
[852] open  {hash} : ByteArray → Address
[853] open  {binding} : Ix.Kernel.Admission.Binding
[854] open  {records} : Ix.Kernel.Admission.Records
[855] open  {blobs} : Ix.Kernel.Ingress.Blobs
[856] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[857] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[858] open  h : Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env
[859] open (local)  a : ci ∈ env.consts
[860] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[861] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[862] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[863] open  {md} : Ix.Kernel.Mode
[864] open  ev : Ix.Kernel.Evidences md
[865] open  ds : Array (Ix.Kernel.Declaration md)
[866] open  env : Ix.Kernel.Env md
[867] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[868] open  cfg : Ix.Kernel.Cached.FoldConfig
[869] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[870] open  {cfg} : IxCC.Recheck.Config
[871] open  {c} : IxCC.Recheck.Cert
[872] open  {f} : IxCC.Recheck.FrontFir
[873] open  {g} : IxCC.Fir.FunId
[874] open  {view} : IxCC.Correct.View
[875] open  {target} : IxCC.Ixon.Address
[876] open  {rootC} : IxCC.Src.CId
[877] open  {abi} : IxCC.Correct.Abi
[878] open  {shapes} : IxCC.SrcShape.Cert
[879] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[880] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[881] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[882] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[883] open  {prepared} : Aiur.Modules.Prepared modProg
[884] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[885] open  {ns} : List ℕ
[886] open  {n} : ℕ
[887] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[888] open  {env} : IxCC.Ixon.V3.Env
[889] open  {inp} : IxCC.Recheck.Input
[890] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[891] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[892] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[893] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[894] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[895] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[896] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[897] open  hlen : ns.length = abi.arity
[898] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[899] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[900] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[901] open  {profileRows} : Std.HashMap String ℕ
[902] open  {equations} : Json
[903] open  {roots} : List String
[904] open  {noInlineAddrs} : List IxCC.Ixon.Address
[905] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[906] open  {fr} : IxCC.AiurBackend.Driver.Front
[907] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[908] open  {env?} : Option IxCC.Ixon.V3.Env
[909] open  {rootIdx} : ℕ
[910] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[911] open  {fuelErase} : Bool
[912] open  {deadFieldErase} : Bool
[913] open  {partialEvalTargeted} : Bool
[914] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[915] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[916] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[917] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[918] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[919] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[920] open  {manifestRoot} : IxCC.Src.CId
[921] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[922] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[923] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[924] open  {compCfg} : Aiur.Optimized.Config
[925] open  {perChipDegreeBudget} : Bool
[926] open  {logBlowup} : ℕ
[927] open  {extDegree} : ℕ
[928] open  {isZk} : Bool
[929] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[930] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 1706
[931] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[932] open  {finalGroups} : List (String × List String)
[933] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[934] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[935] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[936] open  {trace} : ByteArray
[937] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[938] open  {bindings} : List (IxCC.Fir.FunId × String)
[939] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[940] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[941] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[942] open  valid : rom.Valid
[943] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 29279994647674880
[944] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[945] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[946] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[947] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[948] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[949] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[950] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[951] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[952] open  {d8} : IxCC.AiurBackend.BoundHookBelow.GF
[953] open  {d9} : IxCC.AiurBackend.BoundHookBelow.GF
[954] open  {d10} : IxCC.AiurBackend.BoundHookBelow.GF
[955] open  {d11} : IxCC.AiurBackend.BoundHookBelow.GF
[956] open  {d12} : IxCC.AiurBackend.BoundHookBelow.GF
[957] open  {d13} : IxCC.AiurBackend.BoundHookBelow.GF
[958] open  {d14} : IxCC.AiurBackend.BoundHookBelow.GF
[959] open  {d15} : IxCC.AiurBackend.BoundHookBelow.GF
[960] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[961] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[962] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[963] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[964] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[965] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[966] open  {refClaim} : ByteArray
[967] open  {refRoleBytes} : ByteArray
[968] open  {refConstBytes} : ByteArray
[969] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[970] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[971] open  hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
[972] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[973] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[974] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[975] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[976] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[977] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[978] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[979] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[980] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[981] open  {K} : Type
[982] open  [inst] : Field K
[983] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[984] open  β : K
[985] open  γ : K
[986] open  {P0} : IxCC.Fir.Program
[987] open  {P1} : IxCC.Fir.Program
[988] open  {P2} : IxCC.Fir.Program
[989] open  {P3} : IxCC.Fir.Program
[990] open  {P4} : IxCC.Fir.Program
[991] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[992] open  {minFuel} : ℕ
[993] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[994] open  {origOf} : Array IxCC.Fir.FunId
[995] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[996] open  {cert} : IxCC.Fir.Shape.ShapeCert
[997] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[998] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[999] open  prepared : Aiur.Modules.Prepared moduleProg
[1000] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[1001] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[1002] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[1003] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[1004] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[1005] open  {external} : String
[1006] open  {entryNm} : String
[1007] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[1008] open  selected : prepared.find? external = some entry
[1009] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[1010] open  {root} : IxCC.Fir.FunId
[1011] open  {fd} : IxCC.Fir.Fun
[1012] open  hfun : P4.fun? root = some fd
[1013] open  hsz : root < P4.size
[1014] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[1015] open  hexp0 : root ∈ P0.exports
[1016] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1017] open  hdesc : desc.matches P4 cert root = true
[1018] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[1019] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[1020] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[1021] open  {recheckCfg} : IxCC.Recheck.Config
[1022] open  {Psrc} : IxCC.Src.Program
[1023] open  {recheckCert} : IxCC.Recheck.Cert
[1024] open  {front} : IxCC.Recheck.FrontFir
[1025] open  {rootAddr} : IxCC.Ixon.Address
[1026] open  {srcRoot} : IxCC.Src.CId
[1027] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[1028] open  hP0 : front.fir = P0
[1029] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[1030] open  hexpFront : front.fir.exports[rootIdx]? = some root
[1031] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[1032] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[1033] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1034] open  outside : rootMsg.channel ∉ cfg.names
[1035] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[1036] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[1037] open  callableId : String → ℕ
[1038] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[1039] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[1040] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[1041] open  romWidths : List ℕ
[1042] open  hndRom : romWidths.Nodup
[1043] open  logBlowup : ℕ
[1044] open  extDegree : ℕ
[1045] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[1046] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[1047] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[1048] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[1049] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[1050] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[1051] open  acc : ℕ → ℕ → ℕ → K
[1052] open  accInitial : ℕ → K
[1053] open  accFinal : ℕ → K
[1054] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[1055] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[1056] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[1057] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[1058] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[1059] open  {bindSlope} : ℕ
[1060] open  {bindSlack} : ℕ
[1061] open  {ptrSlope} : ℕ
[1062] open  {ptrSlack} : ℕ
[1063] open  {romDepth} : ℕ
[1064] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[1065] open  hRowCap : rowCap ≤ 2 ^ 39
[1066] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[1067] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[1068] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[1069] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[1070] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[1071] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[1072] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[1073] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[1074] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[1075] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[1076] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[1077] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[1078] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[1079] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1080] open (local)  a : a ∈ rom.entries
[1081] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[1082] open (local)  a : b ∈ rom.entries
[1083] open (local)  a : a.1 = b.1
[1084] open (local)  a : a.2.length = b.2.length
[1085] open  {pB} : IxCCAiur.IxVM.VerifyParams
[1086] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[1087] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[1088] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[1089] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[1090] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[1091] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[1092] open  preB : Bool
[1093] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[1094] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[1095] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[1096] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[1097] open  {F} : Type
[1098] open  [inst] : Field F
[1099] open  [inst] : DecidableEq F
[1100] open  {encoder} : IxCC.Fir.FunId
[1101] open  {P} : IxCC.Fir.Program
[1102] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[1103] open  {s} : Aiur.Generic.Source F
[1104] open  {skip} : List String
[1105] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[1106] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[1107] open  {ids} : List IxCC.Fir.FunId
[1108] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[1109] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1110] open  {closed} : List String
[1111] open  {extSet} : List String
[1112] open  {sub} : List String
[1113] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[1114] open  {slope} : ℕ
[1115] open  {slack} : ℕ
[1116] open  {cap} : ℕ
[1117] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[1118] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[1119] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[1120] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[1121] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[1122] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[1123] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[1124] open  hs : 63 ≤ slope
[1125] open  ht : 139 ≤ slack
[1126] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[1127] open  g : IxCC.Fir.FunId
[1128] open  a : g ∈ ids
[1129] open  fd : IxCC.Fir.Fun
[1130] open  a : P.fun? g = some fd
[1131] open  a : g < P.size
[1132] open  n : ℕ
[1133] open  a : n < cap
[1134] open  vs : List IxCC.Fir.Val
[1135] open  ws : List (Aiur.SourceValue F)
[1136] open  h : Aiur.Heap F
[1137] open  r : Aiur.SourceValue F
[1138] open  h' : Aiur.Heap F
[1139] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[1140] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[1141] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[1142] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[1143] open  {fuel} : ℕ
[1144] open  {front} : Option IxCC.AiurBackend.Driver.Front
[1145] open  {fold} : Bool
[1146] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[1147] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[1148] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[1149] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[1150] open  a : l.loweredRaw? = some lp
[1151] open  a : l.loweredPreFuse? = some run
[1152] open  a : l.paramsDesc? = some desc
[1153] open  a : l.bigNatPlan.isEmpty = false
[1154] open (local)  f : IxCC.Fir.FunId
[1155] open (local)  a : f ∉ l.boundFunIds
[1156] open (local)  vs : List IxCC.Fir.Val
[1157] open (local)  a : f ∈ l.boundFunIds
[1158] open (local)  fd : IxCC.Fir.Fun
[1159] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[1160] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[1161] open (local)  d' : ℕ
[1162] open (local)  a : d' < cap
[1163] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[1164] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[1165] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[1166] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[1167] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[1168] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[1169] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1170] open (local)  a : guard.allowed f vs
[1171] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[1172] open  f : IxCC.Fir.FunId
[1173] open  a : f ∈ ids
[1174] open  a : P.fun? f = some fd
[1175] open  a : f < P.size
[1176] open  d' : ℕ
[1177] open  a : d' < cap
[1178] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[1179] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[1180] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1181] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[1182] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[1183] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[1184] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[1185] open (local)  a : l.loweredRaw? = some lp
[1186] open (local)  a : l.loweredPreFuse? = some run
[1187] open (local)  a : l.paramsDesc? = some desc
[1188] open (local)  a : l.bigNatPlan.isEmpty = false
[1189] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[1190] open (local)  a : sp ∈ w.2.2.2.2.2
[1191] open (local)  g : IxCC.Fir.FunId
[1192] open (local)  a : g ∈ l.boundFunIds
[1193] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[1194] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[1195] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[1196] open  a : f ∈ l.boundFunIds
[1197] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[1198] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[1199] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[1200] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[1201] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[1202] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[1203] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[1204] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[1205] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[1206] open  {w} : Aiur.Generic.SourceSemantics.World F
[1207] open  {vs} : List IxCC.Fir.Val
[1208] open  {ws} : List (Aiur.SourceValue F)
[1209] open  {h} : Aiur.Heap F
[1210] open  {h'} : Aiur.Heap F
[1211] open  {r} : Aiur.SourceValue F
[1212] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[1213] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[1214] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[1215] open  hf : P.fun? g = some fd
[1216] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[1217] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[1218] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[1219] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[1220] open  V₀ : Type w
[1221] open  [inst] : Ix.Kernel.SetTheory V₀
[1222] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[1223] open  {exe} : ByteArray
[1224] open  {bin} : ByteArray
[1225] open  {thm} : ByteArray
[1226] open  {eqs} : Option ByteArray
[1227] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[1228] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[1229] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[1230] open (local)  args : List (List ℕ)
[1231] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[1232] open (local)  s₀ : IxCC.X86.ByteEval.State
[1233] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[1234] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[1235] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[1236] open (local)  e : IxCC.X86.Exe.Process.Sys
[1237] open (local)  a : e ∈ σ
[1238] open (local)  s : IxCC.X86.ByteEval.State
[1239] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[1240] open (local)  a : IxCC.X86.Word
[1241] open (local)  a : ¬IxCC.Correct.Writable exe a
[1242] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[1243] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[1244] open (local)  fd : IxCC.X86.Word
[1245] open (local)  b : List UInt8
[1246] open (local)  r : IxCC.X86.Word
[1247] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[1248] open (local)  N : Ix.Kernel.Model V out.t.kenv
[1249] open  {externTable} : IxCC.X86.ExternTable
[1250] open  {extractAddrNames} : IxCC.Ixon.V3.Env → Std.HashMap IxCC.Ixon.Address (List String)
[1251] open  {extEnv?} : Option ByteArray
[1252] open  {extEq?} : Option ByteArray
[1253] open  {ll} : IxCC.Rt.Rc.Array.ListLayout
[1254] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedV4
[1255] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames exe extEnv? extEq? limits ll = Except.ok vg
[1256] open (local)  a : extEnv? = some b
[1257] open (local)  V : Type u
[1258] open (local)  a : 64 ≤ i
[1259] open (local)  a : i < ce.checked.bytes.size
[1260] open (local)  a : IxCC.Ixon.Address.blake3Pure ce.checked.bytes = claim.exeCore
[1261] open (local)  M : Ix.Kernel.Model V (IxCC.Correct.EnvReading.ofAccepted acc).kenv
[1262] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = Except.ok vg
[1263] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGrounded
[1264] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = Except.ok vg
[1265] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4
[1266] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = Except.ok vg
[1267] open (local)  M : Ix.Kernel.Model V r.kenv
[1268] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes
[1269] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = Except.ok vg
[1270] open  {front} : IxCC.AiurBackend.Driver.Front
[1271] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[1272] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[1273] open  {groups} : List (String × List String)
[1274] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[1275] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[1276] open  {entryIdx} : ℕ
[1277] open  {packageBytes} : ByteArray
[1278] open  {sourceBytes} : ByteArray
[1279] open  {pinnedPkgDigest} : ByteArray
[1280] open  {pinnedVkDigest} : ByteArray
[1281] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[1282] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[1283] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[1284] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[1285] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[1286] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[1287] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[1288] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[1289] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[1290] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[1291] open (local)  out : A → ByteArray × ByteArray × ByteArray
[1292] open (local)  a : work ≤ 2 ^ 60
[1293] open (local)  a : work ≤ 2 ^ 80
[1294] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[1295] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[1296] open  {frontF} : IxCC.AiurBackend.Driver.Front
[1297] open  {idxF} : ℕ
[1298] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[1299] open  {ptrSlopeF} : ℕ
[1300] open  {ptrSlackF} : ℕ
[1301] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[1302] open  {groupsF} : List (String × List String)
[1303] open  {idF} : String → Except String ℕ
[1304] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[1305] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[1306] open  {entryIdxF} : ℕ
[1307] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[1308] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1309] open  {packageBytesF} : ByteArray
[1310] open  {vkBytesF} : ByteArray
[1311] open  {sourceBytesF} : ByteArray
[1312] open  {pinnedPkgDigestF} : ByteArray
[1313] open  {pinnedVkDigestF} : ByteArray
[1314] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[1315] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[1316] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[1317] open  hsysF : keyF.toPinnedSystem = some sysF
[1318] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[1319] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[1320] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[1321] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[1322] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[1323] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[1324] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[1325] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[1326] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[1327] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[1328] open  hblF : keyF.params.logBlowup = 2
[1329] open  hqnF : 128 ≤ keyF.params.numQueries
[1330] open  hqpowF : keyF.params.queryPowBits = 20
[1331] open  {frontV} : IxCC.AiurBackend.Driver.Front
[1332] open  {idxV} : ℕ
[1333] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[1334] open  {ptrSlopeV} : ℕ
[1335] open  {ptrSlackV} : ℕ
[1336] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[1337] open  {groupsV} : List (String × List String)
[1338] open  {idV} : String → Except String ℕ
[1339] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[1340] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[1341] open  {entryIdxV} : ℕ
[1342] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[1343] open  {packageBytesV} : ByteArray
[1344] open  {vkBytesV} : ByteArray
[1345] open  {sourceBytesV} : ByteArray
[1346] open  {pinnedPkgDigestV} : ByteArray
[1347] open  {pinnedVkDigestV} : ByteArray
[1348] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[1349] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[1350] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[1351] open  hsysV : keyV.toPinnedSystem = some sysV
[1352] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[1353] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[1354] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[1355] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[1356] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[1357] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[1358] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[1359] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[1360] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[1361] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[1362] open  hblV : keyV.params.logBlowup = 2
[1363] open  hqnV : 128 ≤ keyV.params.numQueries
[1364] open  hqpowV : keyV.params.queryPowBits = 20
[1365] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1366] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[1367] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[1368] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[1369] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[1370] open (local)  a : work2 ≤ 2 ^ 60
[1371] open (local)  a : work2 ≤ 2 ^ 80
[1372] open  {rowCapF} : ℕ
[1373] open  {rowCapV} : ℕ
[1374] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[1375] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[1376] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[1377] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[1378] open  {fuelEraseMin} : ℕ
[1379] open  {constFold} : Bool
[1380] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[1381] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[1382] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[1383] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[1384] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[1385] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[1386] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[1387] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[1388] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[1389] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[1390] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[1391] open  hCount : pc.cert.compiled.inlined.program.functions.length = 1706
[1392] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[1393] open  hFuel : fuelEraseMin = 4611686018427387903
[1394] open  hFold : constFold = true
[1395] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[1396] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[1397] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[1398] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[1399] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[1400] open  {u32D} : ℕ
[1401] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[1402] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[1403] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[1404] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[1405] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[1406] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[1407] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[1408] open  compiled : Aiur.Optimized.GenericArtifact specialized
[1409] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[1410] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[1411] open  a : cfg.bits ≤ 24
[1412] open  a : plan.WellFormedActivation
[1413] open  {rom} : Aiur.WidthROM IxVM_A.F
[1414] open  a : rom.Valid
[1415] open  a : rom.entries.length ≤ 2 ^ 39
[1416] open  d : IxVM.Refinement.Digest
[1417] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[1418] open  {output} : Aiur.WireValue IxVM_A.F
[1419] open  {result} : Aiur.Value IxVM_A.F
[1420] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[1421] open  {root} : Aiur.Circuit.Message IxVM_A.F
[1422] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[1423] open  a : root.channel ∉ cfg.names
[1424] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[1425] open  a : rows.length ≤ 2 ^ 39
[1426] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[1427] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[1428] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[1429] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[1430] open (local)  v : Aiur.SourceValue IxVM_A.F
[1431] open  {kb} : ByteArray
[1432] open  {r} : Aiur.SourceValue MultiStark.F
[1433] open  {h} : Aiur.Heap MultiStark.F
[1434] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[1435] open (local)  c : StarkWire.U64List
[1436] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[1437] open (local)  a : StarkWire.u64ListLen c ≤ 18
[1438] open  {s} : Aiur.Generic.Source MultiStark.F
[1439] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[1440] open  {C} : StarkWire.SysCircuitList
[1441] open  {I} : StarkWire.OptIdxList
[1442] open  {A} : StarkWire.NatList
[1443] open  {av} : Aiur.SourceValue MultiStark.F
[1444] open  {idv} : Aiur.SourceValue MultiStark.F
[1445] open  {prv} : Aiur.SourceValue MultiStark.F
[1446] open  {t} : Aiur.Heap MultiStark.F
[1447] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1448] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[1449] open  ha : Refine.RepNatList h A av
[1450] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[1451] open  {vi} : Aiur.SourceValue MultiStark.F
[1452] open  {ai} : Aiur.SourceValue MultiStark.F
[1453] open  {aidx} : Aiur.SourceValue MultiStark.F
[1454] open  {vb} : Aiur.SourceValue MultiStark.F
[1455] open  {dh} : Aiur.SourceValue MultiStark.F
[1456] open  {vpd} : Aiur.SourceValue MultiStark.F
[1457] open  {addr1} : Aiur.SourceValue MultiStark.F
[1458] open  {as1} : Aiur.SourceValue MultiStark.F
[1459] open  {w1} : Aiur.SourceValue MultiStark.F
[1460] open  {as2} : Aiur.SourceValue MultiStark.F
[1461] open  {addr2} : Aiur.SourceValue MultiStark.F
[1462] open  {as3} : Aiur.SourceValue MultiStark.F
[1463] open  {w2} : Aiur.SourceValue MultiStark.F
[1464] open  {astop} : Aiur.SourceValue MultiStark.F
[1465] open  {mV} : Aiur.Heap MultiStark.F
[1466] open  {mA} : Aiur.Heap MultiStark.F
[1467] open  {m1} : Aiur.Heap MultiStark.F
[1468] open  {mh} : Aiur.Heap MultiStark.F
[1469] open  {mpd} : Aiur.Heap MultiStark.F
[1470] open  {m2} : Aiur.Heap MultiStark.F
[1471] open  {m3} : Aiur.Heap MultiStark.F
[1472] open  {m4} : Aiur.Heap MultiStark.F
[1473] open  {m5} : Aiur.Heap MultiStark.F
[1474] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1475] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1476] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1477] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1478] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1479] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1480] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1481] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1482] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1483] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[1484] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[1485] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[1486] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[1487] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[1488] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[1489] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[1490] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[1491] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[1492] open  {B} : StarkWire.BatchProof
[1493] open  {bv} : Aiur.SourceValue MultiStark.F
[1494] open  {found} : Aiur.SourceValue MultiStark.F
[1495] open  {h'} : Aiur.Heap MultiStark.F
[1496] open  checked : Refine.Aggr.FixedBatch.check s = true
[1497] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[1498] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[1499] open  rep : Refine.RepBatch h B bv
[1500] open  ok : Refine.ProofDes.BatchProofOk 1 B
[1501] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[1502] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[1503] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[1504] open  {cb} : ByteArray
[1505] open  key : WireBridge.FixedChild.checkKey kb = true
[1506] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1507] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[1508] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[1509] open  {pb} : ByteArray
[1510] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[1511] open  {dv} : Aiur.SourceValue MultiStark.F
[1512] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[1513] open (local)  name : String
[1514] open (local)  a : name ∈ Refine.retainedNames
[1515] open (local)  X : StarkWire.U64ListList
[1516] open (local)  a : Refine.RepU64ListList t X found
[1517] open  {d} : Refine.Aggr.B2M16.Addr64
[1518] open  {key} : Aiur.SourceValue MultiStark.F
[1519] open  {da} : Aiur.SourceValue MultiStark.F
[1520] open  {ad} : Aiur.SourceValue MultiStark.F
[1521] open  {out} : Aiur.SourceValue MultiStark.F
[1522] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[1523] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[1524] open  index : Refine.Canon idx
[1525] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[1526] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[1527] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[1528] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1529] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[1530] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[1531] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[1532] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[1533] open (local)  a : kb.size < 2 ^ 40
[1534] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[1535] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[1536] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[1537] open  klen : kb.size < 2 ^ 40
[1538] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[1539] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[1540] open  {spec} : Aiur.SourceValue MultiStark.F
[1541] open  {binding} : Aiur.SourceValue MultiStark.F
[1542] open  {cert} : Aiur.SourceValue MultiStark.F
[1543] open  ok : Refine.Aggr.FixedBinding.check s = true
[1544] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[1545] open  {od} : Aiur.SourceValue MultiStark.F
[1546] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[1547] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[1548] open  {kind} : Aiur.SourceValue MultiStark.F
[1549] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[1550] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[1551] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[1552] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[1553] open  valid : WireBridge.FixedChild.checkKey kb = true
[1554] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[1555] open  {hv} : Aiur.SourceValue MultiStark.F
[1556] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[1557] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[1558] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[1559] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[1560] open  hh : Refine.RepShardHeaderList h B.headers hv
[1561] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[1562] open  ok : Refine.Aggr.FixedChallenge.check s = true
[1563] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[1564] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[1565] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[1566] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[1567] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[1568] open  {mv} : Aiur.SourceValue MultiStark.F
[1569] open  {nv} : Aiur.SourceValue MultiStark.F
[1570] open  {z} : Aiur.SourceValue MultiStark.F
[1571] open  {l} : Aiur.SourceValue MultiStark.F
[1572] open  {f} : Aiur.SourceValue MultiStark.F
[1573] open  {input} : Aiur.SourceValue MultiStark.F
[1574] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1575] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[1576] open  sample : Refine.Lenient.SampleBound 64 calls
[1577] open  hm : Refine.RepBatchMessageList h B.messages mv
[1578] open  hn : Refine.RepOpenedRound h B.pinned nv
[1579] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[1580] open  {NA} : ℕ
[1581] open  {NV} : ℕ
[1582] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1583] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1584] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[1585] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[1586] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[1587] open  {dA} : Cryptix.CertiFRI.P3.Digest
[1588] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[1589] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[1590] open  hrA : kA.preprocessedCommit = some #[d₀]
[1591] open  hwA : kA.wireOk = true
[1592] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[1593] open  hkey : node.1 = vkA
[1594] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[1595] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[1596] open  hne : dA ≠ d₀
[1597] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[1598] open  {ad} : StarkWire.Digest32Words
[1599] open  {od} : StarkWire.Digest32Words
[1600] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[1601] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[1602] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[1603] open  hrV : kV.preprocessedCommit = some #[rootV]
[1604] open  hidxV : ap.verifyIdx = idxV
[1605] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[1606] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1607] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[1608] open  {idxA} : ℕ
[1609] open  hrA : kA.preprocessedCommit = some #[rootA]
[1610] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[1611] open  hidxA : ap.aggrIdx = idxA
[1612] open  hkSize : vkA.size < 2 ^ 40
[1613] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[1614] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[1615] open (local)  a : node.2.2.size < 2 ^ 40
[1616] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[1617] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[1618] open  hsize : node.2.2.size < 2 ^ 40
[1619] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[1620] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[1621] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[1622] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[1623] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[1624] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[1625] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[1626] open  {m} : Aiur.Heap MultiStark.F
[1627] open  {n} : Aiur.Heap MultiStark.F
[1628] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1629] open  {v} : Aiur.SourceValue MultiStark.F
[1630] open  {a} : Aiur.Heap MultiStark.F
[1631] open  {b} : Aiur.Heap MultiStark.F
[1632] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1633] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1634] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1635] open  claims : Refine.Aggr.FixedClaims.check s = true
[1636] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[1637] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[1638] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[1639] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[1640] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[1641] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[1642] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[1643] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[1644] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[1645] open  {sys} : Aiur.SourceValue MultiStark.F
[1646] open  {allowed} : Aiur.SourceValue MultiStark.F
[1647] open  {unit} : Aiur.SourceValue MultiStark.F
[1648] open  {mid} : Aiur.Heap MultiStark.F
[1649] open  {child} : Aiur.Heap MultiStark.F
[1650] open  {d} : Aiur.Heap MultiStark.F
[1651] open  {e} : Aiur.Heap MultiStark.F
[1652] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1653] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1654] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1655] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[1656] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[1657] open  idx : Refine.Canon ap.aggrIdx
[1658] open  adOk : Refine.Aggr.WordsCanon ad
[1659] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[1660] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[1661] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[1662] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[1663] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[1664] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[1665] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[1666] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[1667] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[1668] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[1669] open  sample : Refine.Lenient.SampleBound 64 childCalls
[1670] open (local)  a : pb.size < 2 ^ 40
[1671] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[1672] open  ok : Refine.Aggr.FixedComp.check s = true
[1673] open  steps : Refine.Aggr.FixedComp.Steps s
[1674] open  {c} : StarkWire.SysCircuit
[1675] open  {row} : Array ℕ
[1676] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[1677] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[1678] open  hw : Refine.StarkVerifier.CircuitWf c
[1679] open  {ctx} : CompressWrapPure.EvalCtx
[1680] open  {lch} : StarkWire.ExtGl
[1681] open  {fch} : StarkWire.ExtGl
[1682] open  {accp} : StarkWire.ExtGl
[1683] open  {naccp} : StarkWire.ExtGl
[1684] open  {alpha} : StarkWire.ExtGl
[1685] open  {inorm} : ℕ
[1686] open  {vm} : Aiur.SourceValue MultiStark.F
[1687] open  {vmn} : Aiur.SourceValue MultiStark.F
[1688] open  {vp} : Aiur.SourceValue MultiStark.F
[1689] open  {vpn} : Aiur.SourceValue MultiStark.F
[1690] open  {vs2} : Aiur.SourceValue MultiStark.F
[1691] open  {vs2n} : Aiur.SourceValue MultiStark.F
[1692] open  {vpub} : Aiur.SourceValue MultiStark.F
[1693] open  {vf} : Aiur.SourceValue MultiStark.F
[1694] open  {vl} : Aiur.SourceValue MultiStark.F
[1695] open  {vt} : Aiur.SourceValue MultiStark.F
[1696] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[1697] open  hfch : Refine.ExtOk fch
[1698] open  halpha : Refine.ExtOk alpha
[1699] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[1700] open  code : Refine.Aggr.FixedDispatch.check s = true
[1701] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[1702] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[1703] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[1704] open  args : Refine.FieldArgsBounded cs Refine.callBound
[1705] open  sample : Refine.Lenient.SampleBound 64 cs
[1706] open  {blob} : List UInt8
[1707] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[1708] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[1709] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[1710] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1711] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[1712] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[1713] open  hfalse : ¬ExtStmt od
[1714] open (local)  kind : Bool
[1715] open (local)  d : StarkWire.Digest32Words
[1716] open  {shape} : ℕ
[1717] open  hlo : 2 ≤ shape
[1718] open  hhi : shape ≤ 9
[1719] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[1720] open  ok : Refine.Aggr.FixedEntry.check s = true
[1721] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[1722] open  {base} : ℕ
[1723] open  {ns} : StarkWire.SysNodeList
[1724] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[1725] open  ok : Refine.Aggr.FixedEval.check s = true
[1726] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[1727] open  i : ℕ
[1728] open  {f} : ℕ
[1729] open  hi : i < StarkWire.sysNodeListLen ns
[1730] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[1731] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[1732] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[1733] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[1734] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[1735] open  samples : Refine.Lenient.SampleBound 64 cs
[1736] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[1737] open (local)  a : Refine.Lenient.SampleBound 64 vc
[1738] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[1739] open  {start} : ℕ
[1740] open  {args} : StarkWire.NatList
[1741] open  {gv} : CompressWrapPure.ExtTriple
[1742] open  {vg0} : Aiur.SourceValue MultiStark.F
[1743] open  {vg1} : Aiur.SourceValue MultiStark.F
[1744] open  {vg2} : Aiur.SourceValue MultiStark.F
[1745] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[1746] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[1747] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[1748] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[1749] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[1750] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[1751] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[1752] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[1753] open  {i} : ℕ
[1754] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[1755] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[1756] open  hb : base < 2 ^ 32
[1757] open  hi : Refine.Canon i
[1758] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1759] open  {a} : Refine.Aggr.B2M16.Addr64
[1760] open  {expected} : Refine.Aggr.B2M16.Addr64
[1761] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[1762] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[1763] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[1764] open  {tl} : StarkWire.U64List
[1765] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[1766] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[1767] open  {aA} : Refine.Aggr.B2M16.Addr64
[1768] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[1769] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[1770] open  {lcount} : ℕ
[1771] open  {k} : ℕ
[1772] open  {inj} : CompressWrapPure.ExtTriple
[1773] open  {bv} : CompressWrapPure.ExtTriple
[1774] open  ok : Refine.Aggr.FixedLogup.check s = true
[1775] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[1776] open  hlc : lcount < 2 ^ 16
[1777] open  hk1 : 1 ≤ k
[1778] open  hk : k ≤ 8
[1779] open  hgv : Refine.StarkVerifier.TripOk gv
[1780] open  lks : StarkWire.SysLookupList
[1781] open  {acc} : StarkWire.ExtGl
[1782] open  {j} : ℕ
[1783] open  {g} : ℕ
[1784] open  {rem} : ℕ
[1785] open  {p0} : StarkWire.ExtGl
[1786] open  {p1} : StarkWire.ExtGl
[1787] open  {p2} : StarkWire.ExtGl
[1788] open  {r0} : StarkWire.ExtGl
[1789] open  {r1} : StarkWire.ExtGl
[1790] open  {r2} : StarkWire.ExtGl
[1791] open  hacc : Refine.ExtOk acc
[1792] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[1793] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[1794] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[1795] open  hg : g ≤ j
[1796] open  hr1 : 1 ≤ rem
[1797] open  hrk : rem ≤ k
[1798] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[1799] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[1800] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1801] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[1802] open  hi : i < tbl.circuits.size
[1803] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[1804] open  {base} : Aiur.SourceValue MultiStark.F
[1805] open  {zeros} : Aiur.SourceValue MultiStark.F
[1806] open  {nzeros} : Aiur.SourceValue MultiStark.F
[1807] open  {md} : Aiur.SourceValue MultiStark.F
[1808] open  {lookup} : Aiur.SourceValue MultiStark.F
[1809] open  {nlk} : Aiur.SourceValue MultiStark.F
[1810] open  {k} : Aiur.SourceValue MultiStark.F
[1811] open  {mw} : Aiur.SourceValue MultiStark.F
[1812] open  {pw} : Aiur.SourceValue MultiStark.F
[1813] open  {ph} : Aiur.SourceValue MultiStark.F
[1814] open  {s2w} : Aiur.SourceValue MultiStark.F
[1815] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[1816] open  atCircuit : C.toL[i]? = some c
[1817] open  p0 : Aiur.projectValue out 0 = Except.ok base
[1818] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[1819] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[1820] open  p4 : Aiur.projectValue out 4 = Except.ok md
[1821] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[1822] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[1823] open  p7 : Aiur.projectValue out 7 = Except.ok k
[1824] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[1825] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[1826] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[1827] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[1828] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[1829] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[1830] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[1831] open  a : i < StarkWire.sysNodeListLen ns
[1832] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[1833] open  {S} : StarkWire.SysKey
[1834] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[1835] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[1836] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[1837] open  {ids} : StarkWire.NatList
[1838] open  {circs} : StarkWire.SysCircuitList
[1839] open  {pis} : StarkWire.OptIdxList
[1840] open  {lds} : StarkWire.NatList
[1841] open  {accs} : StarkWire.ExtGlList
[1842] open  {s1} : StarkWire.OpenedRound
[1843] open  {s2} : StarkWire.OpenedRound
[1844] open  {q} : StarkWire.OpenedRound
[1845] open  {po} : StarkWire.PreprocessedOpt
[1846] open  {zeta} : StarkWire.ExtGl
[1847] open  {vc} : Aiur.SourceValue MultiStark.F
[1848] open  {va} : Aiur.SourceValue MultiStark.F
[1849] open  {v1} : Aiur.SourceValue MultiStark.F
[1850] open  {v2} : Aiur.SourceValue MultiStark.F
[1851] open  {vpo} : Aiur.SourceValue MultiStark.F
[1852] open  {vq} : Aiur.SourceValue MultiStark.F
[1853] open  {vaccp} : Aiur.SourceValue MultiStark.F
[1854] open  {vlch} : Aiur.SourceValue MultiStark.F
[1855] open  {vfch} : Aiur.SourceValue MultiStark.F
[1856] open  {valpha} : Aiur.SourceValue MultiStark.F
[1857] open  {vzeta} : Aiur.SourceValue MultiStark.F
[1858] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[1859] open  _hc : Refine.RepNatList h ids vc
[1860] open  _hp : Refine.RepOptIdxList h pis vp
[1861] open  _hl : Refine.RepNatList h lds vl
[1862] open  _ha : Refine.RepExtList h accs va
[1863] open  _h1 : Refine.RepOpenedRound h s1 v1
[1864] open  _h2 : Refine.RepOpenedRound h s2 v2
[1865] open  _hpo : Refine.RepPrepOpt h po vpo
[1866] open  _hq : Refine.RepOpenedRound h q vq
[1867] open  _haccp : Refine.RepExt h accp vaccp
[1868] open  _hlch : Refine.RepExt h lch vlch
[1869] open  _hfch : Refine.RepExt h fch vfch
[1870] open  _halpha : Refine.RepExt h alpha valpha
[1871] open  _hzeta : Refine.RepExt h zeta vzeta
[1872] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[1873] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[1874] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[1875] open  {lk} : Aiur.SourceValue MultiStark.F
[1876] open  {rk} : Aiur.SourceValue MultiStark.F
[1877] open  ok : Refine.Aggr.FixedPair.check s = true
[1878] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1879] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[1880] open  {out} : StarkWire.Digest32Words
[1881] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[1882] open (local)  a : child = Refine.Aggr.wordsV d
[1883] open (local)  a : Refine.Aggr.WordsCanon d
[1884] open (local)  a : Refine.Aggr.WordsCanon out
[1885] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1886] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[1887] open  vi : Refine.Canon ap.verifyIdx
[1888] open  ai : Refine.Canon ap.aggrIdx
[1889] open  auth : Refine.Aggr.WordsCanon ad
[1890] open  recursive : Bool
[1891] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[1892] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[1893] open  hc : c.QueryBound Q
[1894] open  code : Refine.Aggr.FixedParent.check s = true
[1895] open  output : Refine.Aggr.WordsCanon od
[1896] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[1897] open (local)  a : shape < 10
[1898] open (local)  a : 10 ≤ shape
[1899] open (local)  a : shape ≤ 12
[1900] open (local)  a : 13 ≤ shape
[1901] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[1902] open  samples : Refine.Aggr.FixedSamples.check cs = true
[1903] open  {H} : StarkWire.ShardHeaderList
[1904] open  {P} : StarkWire.OpenedRound
[1905] open  {pv} : Aiur.SourceValue MultiStark.F
[1906] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[1907] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[1908] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[1909] open  hP : Refine.StarkVerifier.RepRound h P pv
[1910] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[1911] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[1912] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[1913] open  {pins} : StarkWire.ExtGlListList
[1914] open  a : Refine.RepNatList h A av
[1915] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[1916] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[1917] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[1918] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[1919] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[1920] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[1921] open  valid : Refine.ProofDes.BatchProofOk 1 B
[1922] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[1923] open  {c} : StarkWire.DigestBytesList
[1924] open  ok : Refine.Aggr.FixedPrep.check s c = true
[1925] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[1926] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[1927] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[1928] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1929] open  {vk} : Refine.Aggr.B2M16.Addr64
[1930] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[1931] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[1932] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[1933] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[1934] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[1935] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[1936] open  {out} : StarkWire.ByteList
[1937] open  {pb} : StarkWire.ByteList
[1938] open  {pre} : Refine.Range.Preamble
[1939] open  {c} : Aiur.Heap MultiStark.F
[1940] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[1941] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[1942] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[1943] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1944] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[1945] open  hh : Refine.RepShardHeaderList b pre.headers hv
[1946] open  hm : Refine.RepBatchMessageList b pre.messages mv
[1947] open  hp : Refine.RepOpenedRound b pre.pinned pv
[1948] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[1949] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[1950] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[1951] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[1952] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[1953] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[1954] open (local)  {l} : StarkWire.ByteList
[1955] open (local)  {r} : StarkWire.ByteList
[1956] open (local)  {ls} : List StarkWire.ByteList
[1957] open (local)  {rs} : List StarkWire.ByteList
[1958] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[1959] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[1960] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[1961] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[1962] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[1963] open  {bytes} : List StarkWire.ByteList
[1964] open  {xs} : List StarkWire.ByteList
[1965] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1966] open  nc : ¬Refine.Range.Collision64 xs
[1967] open  sub : bytes ⊆ xs
[1968] open (local)  {pb} : StarkWire.ByteList
[1969] open (local)  {pre} : Refine.Range.Preamble
[1970] open (local)  a : pb ∈ xs
[1971] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[1972] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[1973] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[1974] open (local)  {out} : StarkWire.ByteList
[1975] open (local)  {bytes} : List StarkWire.ByteList
[1976] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[1977] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[1978] open  {c} : StarkWire.U64List
[1979] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[1980] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[1981] open  width : StarkWire.u64ListLen c = 18
[1982] open  channel : AggregatePure.aggrClaimField c 0 = 1
[1983] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[1984] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[1985] open  ok : Refine.Aggr.FixedRomPull.check s = true
[1986] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[1987] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[1988] open  baseOk : base < 2 ^ 32
[1989] open  canon : Refine.Canon i
[1990] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[1991] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[1992] open  hit : tbl.circuits[i]? = some row
[1993] open  {zs} : StarkWire.NatList
[1994] open  ok : Refine.Aggr.FixedRoots.check s = true
[1995] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[1996] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[1997] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[1998] open  hacc : Refine.RepExt h acc va
[1999] open  halpha : Refine.RepExt h alpha valpha
[2000] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[2001] open  ok : Refine.Aggr.FixedSamples.check cs = true
[2002] open  {st} : CompressWrapPure.ChallengerState
[2003] open  {ip} : Aiur.SourceValue MultiStark.F
[2004] open  {op} : Aiur.SourceValue MultiStark.F
[2005] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2006] open  a : ∀ c ∈ cs', c ∈ cs
[2007] open  a : Refine.Transcript.ChRep h st ip op
[2008] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[2009] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[2010] open (local)  a : j < k
[2011] open (local)  a : j ≤ k
[2012] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[2013] open  {hd} : StarkWire.ShardHeader
[2014] open  {shard} : ℕ
[2015] open  {q} : StarkWire.ShardProof
[2016] open  {inp} : StarkWire.ByteList
[2017] open  {z0} : StarkWire.ExtGl
[2018] open  {qv} : Aiur.SourceValue MultiStark.F
[2019] open  {iv} : Aiur.SourceValue MultiStark.F
[2020] open  {lv} : Aiur.SourceValue MultiStark.F
[2021] open  {fv} : Aiur.SourceValue MultiStark.F
[2022] open  {zv} : Aiur.SourceValue MultiStark.F
[2023] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[2024] open  ood : Refine.Aggr.FixedShard.Ood s S
[2025] open  hSok : Refine.StarkVerifier.SysOk S
[2026] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[2027] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[2028] open  hHd : Refine.RepShardHeader h hd hv
[2029] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[2030] open  hShard : shard < 2 ^ 32
[2031] open  hQ : Refine.RepProof h q qv
[2032] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[2033] open  hInp : Refine.RepBytes h inp iv
[2034] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[2035] open  hLch : Refine.RepExt h lch lv
[2036] open  hFch : Refine.RepExt h fch fv
[2037] open  hZ0 : Refine.RepExt h z0 zv
[2038] open  hPins : Refine.RepExtListList h pins nv
[2039] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2040] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[2041] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[2042] open  hb : Refine.StarkVerifier.Bounded cs
[2043] open  hsamp : Refine.Lenient.SampleBound fuel cs
[2044] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[2045] open  {acc} : Aiur.SourceValue MultiStark.F
[2046] open  a : calls ⊆ cs
[2047] open  a : Refine.RepShardHeaderList h B.headers hv
[2048] open  a : Refine.RepProofList h B.proofs pv
[2049] open  a : Refine.RepOpenedRound h B.pinned nv
[2050] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[2051] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[2052] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[2053] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[2054] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[2055] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[2056] open  {active} : StarkWire.SysCircuitList
[2057] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[2058] open  ha : Refine.RepNatList h ids idv
[2059] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[2060] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[2061] open  hp : Refine.RepExtListList h pins pv
[2062] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[2063] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[2064] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[2065] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[2066] open  {d} : ℕ
[2067] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2068] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[2069] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2070] open (local)  a : cs ∈ traces
[2071] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[2072] open (local)  a : rn ∈ recNodes
[2073] open (local)  a : rn.2.2.size < 2 ^ 40
[2074] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[2075] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2076] open (local)  a : cs ∈ sum.traces
[2077] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[2078] open (local)  a : lf ∈ sum.leaves
[2079] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[2080] open (local)  a : rn ∈ sum.recNodes
[2081] open (local)  ex : StarkWire.Digest32Words
[2082] open (local)  a : ex ∈ sum.externals
[2083] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[2084] open  hsome : read n = some step
[2085] open  hne : step.od ≠ od
[2086] open  hnone : read n = none
[2087] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[2088] open  vkA : ByteArray
[2089] open  blob : List UInt8
[2090] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[2091] open  od : StarkWire.Digest32Words
[2092] open  hread : read n = some step
[2093] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[2094] open  hod : step.od = od
[2095] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[2096] open (local)  a : blob' = blob
[2097] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[2098] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[2099] open (local)  a : nL.1 = vkA
[2100] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[2101] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[2102] open (local)  a : nR.1 = vkA
[2103] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[2104] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[2105] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[2106] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[2107] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[2108] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[2109] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[2110] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[2111] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[2112] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[2113] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[2114] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[2115] open  {d} : Ix.Cert.IxVMBridge.Digest8
[2116] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor8 idxV d node.2.1
[2117] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[2118] open  {cd} : StarkWire.Digest32Words
[2119] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[2120] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[2121] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[2122] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[2123] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[2124] open  hs : kA.toPinnedSystem = some sysA
[2125] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[2126] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[2127] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2128] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2129] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[2130] open (local)  a : c ∈ cs
[2131] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[2132] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[2133] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[2134] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[2135] open  {P} : Cryptix.CertiFRI.Stark.Profile
[2136] open  {balance} : Bool
[2137] open  {plain} : Bool
[2138] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[2139] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2140] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[2141] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[2142] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[2143] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[2144] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[2145] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[2146] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[2147] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[2148] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[2149] open  a : i < 65536
[2150] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[2151] open  a : Refine.RepShardHeader h hd hv
[2152] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[2153] open  a : Refine.RepProof h q pv
[2154] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[2155] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[2156] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[2157] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[2158] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[2159] open  a : Refine.RepExtListList h pins nv
[2160] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[2161] open  ok : Refine.Aggr.FixedWeights.check s = true
[2162] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[2163] open  count : Refine.Canon tbl.circuits.size
[2164] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[2165] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[2166] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[2167] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[2168] open  {maxDepth} : ℕ
[2169] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[2170] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[2171] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[2172] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[2173] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[2174] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[2175] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[2176] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[2177] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[2178] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[2179] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2180] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2181] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[2182] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[2183] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[2184] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[2185] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2186] open (local)  {ap} : AggregatePure.AllowedParams
[2187] open (local)  {w} : AggregatePure.ChildProofWitness
[2188] open (local)  {dig} : StarkWire.Digest32Words
[2189] open (local)  a : AggregateSpec.TreeUsesChild t w
[2190] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[2191] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[2192] open  {blob} : ByteArray
[2193] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[2194] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[2195] open  {allow} : StarkWire.ByteList
[2196] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[2197] open  canonical : CompressWrapSpec.ValidBytes allow
[2198] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[2199] open  {LeafConcl} : Ix.Cert.IxVMBridge.Digest8 → Prop
[2200] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2201] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[2202] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2203] open  {ko} : Cryptix.CertiFRI.P3.Digest
[2204] open  {cp} : ByteArray × ByteArray
[2205] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[2206] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[2207] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[2208] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[2209] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[2210] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[2211] open (local)  a : cb.size < 2 ^ 35
[2212] open (local)  a : n.2.1.size < 2 ^ 35
[2213] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[2214] open  {entryA} : String
[2215] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[2216] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2217] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[2218] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[2219] open  {pkgBytesV} : ByteArray
[2220] open  {srcBytesV} : ByteArray
[2221] open  {pinnedPkgV} : ByteArray
[2222] open  {pinnedVkV} : ByteArray
[2223] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[2224] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[2225] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[2226] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[2227] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[2228] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[2229] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2230] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[2231] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[2232] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[2233] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[2234] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[2235] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[2236] open (local)  {tbl} : List ByteArray
[2237] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2238] open (local)  t : AggregatePure.AggrTreeWitness
[2239] open (local)  a : t.rootStep = w
[2240] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[2241] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[2242] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[2243] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2244] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[2245] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2246] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[2247] open (local)  dd : Ix.Cert.IxVMBridge.Digest16
[2248] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[2249] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[2250] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[2251] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[2252] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[2253] open (local)  tbl : List ByteArray
[2254] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[2255] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[2256] open (local)  refClaim : ByteArray
[2257] open (local)  refRoleBytes : ByteArray
[2258] open (local)  refConstBytes : ByteArray
[2259] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[2260] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[2261] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[2262] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2263] open  view : IxVM.Refinement.View
[2264] open  hashedBlobs : List ByteArray
[2265] open  refs : List ByteArray
[2266] open  b₀ : Address
[2267] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2268] open  Dep : Address → Address → Prop
[2269] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2270] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[2271] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[2272] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[2273] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[2274] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[2275] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[2276] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[2277] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[2278] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[2279] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2280] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[2281] open  {ap} : AggregatePure.AllowedParams
[2282] open  {root} : Cryptix.CertiFRI.P3.Digest
[2283] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[2284] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[2285] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[2286] open  hr : k.preprocessedCommit = some #[root]
[2287] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[2288] open (local)  a : kind = 1
[2289] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[2290] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[2291] open  {s} : AggregatePure.AggrStepWitness
[2292] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[2293] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[2294] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[2295] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[2296] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[2297] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[2298] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2299] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[2300] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[2301] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[2302] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[2303] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[2304] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[2305] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2306] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[2307] open (local)  s : AggregatePure.AggrStepWitness
[2308] open (local)  a : raw m = some s
[2309] open (local)  idxV : ℕ
[2310] open (local)  blob : ByteArray
[2311] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[2312] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[2313] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[2314] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[2315] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[2316] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[2317] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[2318] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[2319] open  LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop
[2320] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d pre → LeafConcl d
[2321] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[2322] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[2323] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[2324] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[2325] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[2326] open  {κ} : ℕ → ℕ → ℝ
[2327] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[2328] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[2329] open  {A} : Type
[2330] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2331] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[2332] open  {W} : ι → ℕ
[2333] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[2334] open  hcl : Class A adv root
[2335] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[2336] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[2337] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[2338] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[2339] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[2340] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2341] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2342] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2343] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2344] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[2345] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[2346] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[2347] open  {pkgBytesF} : ByteArray
[2348] open  {srcBytesF} : ByteArray
[2349] open  {pinnedPkgF} : ByteArray
[2350] open  {pinnedVkF} : ByteArray
[2351] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[2352] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[2353] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[2354] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2355] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2356] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2357] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2358] open  hsysO : keyO.toSystem = some sysO
[2359] open  hckO : keyO.check = true
[2360] open  hwO : keyO.wireOk = true
[2361] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[2362] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[2363] open  {vkBytesO} : ByteArray
[2364] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2365] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2366] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[2367] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[2368] open  hsrcO : LO.base.source = prepO.environment.source
[2369] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[2370] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[2371] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[2372] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[2373] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[2374] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[2375] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[2376] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[2377] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2378] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[2379] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[2380] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[2381] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2382] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2383] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[2384] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2385] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2386] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2387] open (local)  WI : Bool → ℕ
[2388] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2389] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[2390] open  vkDigest : Address
[2391] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2392] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2393] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[2394] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[2395] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[2396] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[2397] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[2398] open (local)  i : Fin 7
[2399] open (local)  i : Fin (7 + 1)
[2400] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2401] open (local)  WO : ℕ
[2402] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[2403] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[2404] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[2405] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[2406] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[2407] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[2408] open  {NS} : ℕ
[2409] open  hS : setup.QueryBound NS
[2410] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[2411] open  root : K × A → Node
[2412] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[2413] open  hcol : Refine.Range.Collision64 xs
[2414] open (local)  a : lf.2.2.2.size < 2 ^ 40
[2415] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV lf.2
[2416] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[2417] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[2418] open  hlen : cb.size < 2 ^ 35
[2419] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2420] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[2421] open  {leafOd} : StarkWire.Digest32Words
[2422] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[2423] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[2424] open  hfit : leafNode.2.2.size < 2 ^ 40
[2425] open  hknow : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV leafNode
[2426] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[2427] open (local)  a : (read m).isSome = true
[2428] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[2429] open (local)  {d} : ℕ
[2430] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[2431] open (local)  {od} : StarkWire.Digest32Words
[2432] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[2433] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[2434] open  {bytesV} : ByteArray
[2435] open  {equationsV} : Json
[2436] open  {rootsV} : List String
[2437] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[2438] open  {limitsV} : Ix.Kernel.Admission.Limits
[2439] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[2440] open  {frV} : IxCC.AiurBackend.Driver.Front
[2441] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[2442] open  {envV?} : Option IxCC.Ixon.V3.Env
[2443] open  {rootIdxV} : ℕ
[2444] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[2445] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[2446] open  {fuelEraseV} : Bool
[2447] open  {fuelEraseMinV} : ℕ
[2448] open  {deadFieldEraseV} : Bool
[2449] open  {constFoldV} : Bool
[2450] open  {partialEvalTargetedV} : Bool
[2451] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[2452] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[2453] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[2454] open  {manifestRootV} : IxCC.Src.CId
[2455] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[2456] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[2457] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[2458] open  {bindSlopeV} : ℕ
[2459] open  {bindSlackV} : ℕ
[2460] open  {maxDepthV} : ℕ
[2461] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[2462] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[2463] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[2464] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[2465] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[2466] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2467] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[2468] open  hsysA : kA.toPinnedSystem = some sysA
[2469] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[2470] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[2471] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[2472] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[2473] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[2474] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[2475] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[2476] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[2477] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[2478] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[2479] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2480] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[2481] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[2482] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[2483] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[2484] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[2485] open (local)  {fslots} : ℕ
[2486] open (local)  {slots} : ℕ
[2487] open (local)  {width} : ℕ
[2488] open (local)  _hfslots : 32 ≤ fslots
[2489] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[2490] open (local)  _hwidth : 32 ≤ width
[2491] open (local)  {W_aux} : Type
[2492] open (local)  [inst] : Fintype W_aux
[2493] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2494] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2495] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2496] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[2497] open (local)  {Q} : ℕ
[2498] open (local)  {NvF} : ℕ
[2499] open (local)  {NvV} : ℕ
[2500] open (local)  {NvA} : ℕ
[2501] open (local)  {NvO} : ℕ
[2502] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2503] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2504] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2505] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[2506] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[2507] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[2508] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[2509] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[2510] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2511] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2512] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2513] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2514] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2515] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2516] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2517] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[2518] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2519] open (local)  m : ℕ
[2520] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2521] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2522] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2523] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2524] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2525] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2526] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[2527] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[2528] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[2529] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[2530] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[2531] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[2532] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[2533] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[2534] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2535] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2536] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2537] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[2538] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[2539] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2540] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[2541] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2542] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2543] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2544] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2545] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2546] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2547] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2548] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2549] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[2550] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[2551] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2552] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2553] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2554] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2555] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2556] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[2557] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2558] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2559] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2560] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2561] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2562] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2563] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2564] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2565] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2566] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2567] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2568] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[2569] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[2570] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[2571] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[2572] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[2573] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[2574] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[2575] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[2576] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[2577] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2578] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[2579] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[2580] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[2581] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[2582] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2583] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[2584] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2585] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2586] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2587] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2588] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[2589] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[2590] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2591] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[2592] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2593] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2594] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2595] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2596] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2597] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2598] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2599] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[2600] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[2601] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[2602] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[2603] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[2604] open  {rA} : Cryptix.CertiFRI.P3.Digest
[2605] open  hkey : kA.preprocessedCommit = some #[rA]
[2606] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[2607] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[2608] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[2609] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[2610] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[2611] open  {a} : Ix.Cert.IxVMBridge.Digest8
[2612] open  {b} : Ix.Cert.IxVMBridge.Digest8
[2613] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[2614] open  hLeaf8 : ∀ {preV : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d preV → LeafConcl d
[2615] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2616] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2617] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2618] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.OuterExtractHolds8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[2619] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[2620] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[2621] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[2622] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2623] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[2624] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[2625] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[2626] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[2627] open  hwO : keyO.key.wireOk = true
[2628] open  hrwO : keyO.randomizerWidth < 65536
[2629] open  hmlO : keyO.minLogDegree < 65536
[2630] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[2631] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[2632] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[2633] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[2634] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[2635] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[2636] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[2637] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[2638] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[2639] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2640] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[2641] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[2642] open (local)  a : keyO.toSystem = some sysO
[2643] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2644] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[2645] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[2646] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2647] open  Vview : IxVM.Refinement.View
[2648] open  seeds : List Address
[2649] open  AxHolds : Address → Address → Prop
[2650] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[2651] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2652] open  LiteralClassOf : Address → Address → Prop
[2653] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[2654] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[2655] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[2656] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[2657] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[2658] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[2659] open  shardCount : ℕ → ℕ
[2660] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[2661] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[2662] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[2663] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[2664] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[2665] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[2666] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[2667] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[2668] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[2669] open  {rejectInactive} : Bool
[2670] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[2671] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[2672] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[2673] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[2674] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[2675] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[2676] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[2677] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[2678] open  {view} : IxVM.Refinement.View
[2679] open  {hashedBlobs} : List ByteArray
[2680] open  {refs} : List ByteArray
[2681] open  {b₀} : Address
[2682] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[2683] open  {Dep} : Address → Address → Prop
[2684] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[2685] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[2686] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2687] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2688] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[2689] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2690] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2691] open  {m} : ℕ
[2692] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[2693] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[2694] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[2695] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2696] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2697] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2698] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[2699] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[2700] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2701] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2702] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2703] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[2704] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[2705] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[2706] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[2707] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[2708] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[2709] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[2710] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2711] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2712] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2713] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2714] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2715] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2716] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2717] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2718] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[2719] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2720] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2721] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2722] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2723] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2724] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[2725] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[2726] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2727] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2728] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2729] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[2730] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[2731] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[2732] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[2733] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[2734] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2735] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2736] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2737] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2738] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2739] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2740] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2741] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2742] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2743] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2744] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2745] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2746] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2747] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[2748] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2749] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2750] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[2751] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[2752] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[2753] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2754] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2755] open (local)  {Nv} : ℕ
[2756] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[2757] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[2758] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2759] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d16, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d16] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d16
[2760] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[2761] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[2762] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d16, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d16] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d16
[2763] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2764] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2765] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2766] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2767] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[2768] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[2769] open  {q} : ℕ
[2770] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2771] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2772] open  {δ} : ℝ
[2773] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[2774] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[2775] open  {q'} : ℕ
[2776] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[2777] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2778] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[2779] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2780] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2781] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2782] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2783] open  {budget} : ℕ
[2784] open  {κ} : ℝ
[2785] open  {ε} : ℝ
[2786] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2787] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2788] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[2789] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[2790] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2791] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[2792] open  cost : c.total q ≤ n
[2793] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[2794] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[2795] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[2796] open  loss : δ + ε ≤ κ
[2797] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[2798] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[2799] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[2800] open (local)  q' : ℕ
[2801] open (local)  δ : ℝ
[2802] open (local)  a : δ < 1
[2803] open  m : ℕ
[2804] open  hm2 : 2 ≤ m
[2805] open  hdvd : m ∣ 2 ^ 32
[2806] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2807] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[2808] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[2809] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[2810] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[2811] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[2812] open  queries : n ^ 2 ≤ 2 ^ 125
[2813] open  err : δ < 1 / 512
[2814] open (local)  q : ℕ
[2815] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[2816] open  V : Type u_1
[2817] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[2818] open  {args} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[2819] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2820] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[2821] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[2822] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[2823] open  fixed : cL.sys.FixedOk
[2824] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[2825] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[2826] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[2827] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[2828] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2829] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[2830] open  cap : n ≤ 2 ^ 64
[2831] open  costL : cL.total Q ≤ n
[2832] open  costO : cO.total Q ≤ n
[2833] open  d : Ix.Cert.IxVMBridge.Digest16
[2834] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2835] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2836] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[2837] open  queries : n ^ 2 ≤ 2 ^ 127
[2838] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[2839] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[2840] open  hsysL : keyL.toPinnedSystem = some cL.sys
[2841] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[2842] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[2843] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[2844] open  cap : n ^ 2 ≤ 2 ^ 123
[2845] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[2846] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[2847] open  queries : n ≤ 2 ^ 61
[2848] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[2849] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[2850] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[2851] open  fixed : c.sys.FixedOk
[2852] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[2853] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[2854] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[2855] open  commit : c.sys.fri.commitPowBits ≤ G.width
[2856] open  fit : c.Fits budget
[2857] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[2858] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[2859] open  cost : c.total budget ≤ n
[2860] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2861] open  err : κ < 1 / 512
[2862] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[2863] open  cost : c.total Q ≤ n
[2864] open  {tot} : ℝ
[2865] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[2866] open  hsys : key.toPinnedSystem = some c.sys
[2867] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[2868] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[2869] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[2870] open  queries : n ≤ 2 ^ 60
[2871] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[2872] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[2873] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[2874] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[2875] open  PO : Cryptix.CertiFRI.Stark.Profile
[2876] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[2877] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[2878] open  hwO : kO.wireOk = true
[2879] open  hckO : kO.check = true
[2880] open  hksO : kO.toSystem = some sysO
[2881] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[2882] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[2883] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[2884] open  prepO : Aiur.Modules.Prepared outerProg.prog
[2885] open  hmO : outerProg.Matches prepO
[2886] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[2887] open  hfindO : prepO.find? outerProg.entry = some selO
[2888] open  hresO : selO.resolved.name = outerProg.entry
[2889] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[2890] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[2891] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[2892] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2893] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2894] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2895] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2896] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[2897] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2898] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2899] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2900] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2901] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2902] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[2903] open  hwO : kO.key.wireOk = true
[2904] open  hrwO : kO.randomizerWidth < 65536
[2905] open  hmlO : kO.minLogDegree < 65536
[2906] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[2907] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[2908] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[2909] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2910] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2911] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2912] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[2913] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[2914] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2915] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2916] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2917] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2918] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2919] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[2920] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[2921] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[2922] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2923] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[2924] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2925] open (local)  {NvO} : Fin (7 + 1) → ℕ
[2926] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[2927] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[2928] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[2929] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2930] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2931] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[2932] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[2933] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[2934] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[2935] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2936] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2937] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[2938] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[2939] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2940] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[2941] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[2942] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[2943] open  preO : Cryptix.CertiFRI.Stark.Preset
[2944] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[2945] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[2946] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[2947] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[2948] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2949] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[2950] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2951] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2952] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2953] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2954] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2955] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2956] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[2957] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[2958] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[2959] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2960] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[2961] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[2962] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[2963] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2964] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[2965] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2966] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2967] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2968] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2969] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[2970] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[2971] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2972] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[2973] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[2974] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2975] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[2976] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[2977] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[2978] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[2979] open  {extNames} : Fin (m + 1) → String
[2980] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2981] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2982] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[2983] open  vkDig : Fin (m + 1) → ByteArray
[2984] open  cb : Fin (m + 1) → ByteArray
[2985] open  hvk0 : (vkDig 0).size = 32
[2986] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[2987] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[2988] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[2989] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[2990] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[2991] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[2992] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digest8Value Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digest8Value (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[2993] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[2994] open (local)  i : Fin (m + 1)
[2995] open  {fuels} : Fin k → ℕ
[2996] open  {extNames} : Fin k → String
[2997] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[2998] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2999] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[3000] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[3001] open  vkDig : Fin k → ByteArray
[3002] open  cb : Fin k → ByteArray
[3003] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[3004] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[3005] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[3006] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[3007] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digest8Value Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digest8Value (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[3008] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[3009] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[3010] open (local)  i : Fin k
[3011] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3012] open (local)  i : Fin 3
[3013] open (local)  i : Fin (3 + 1)
[3014] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3015] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[3016] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3017] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3018] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3019] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3020] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3021] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[3022] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[3023] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[3024] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[3025] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[3026] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[3027] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3028] open (local)  i : Fin m
[3029] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3030] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[3031] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3032] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3033] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3034] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3035] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3036] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3037] open (local)  WF : ℕ
[3038] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[3039] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[3040] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3041] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[3042] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3043] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[3044] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3045] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3046] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[3047] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3048] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3049] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[3050] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[3051] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[3052] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3053] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[3054] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3055] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3056] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3057] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[3058] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3059] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[3060] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3061] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[3062] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[3063] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[3064] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3065] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[3066] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[3067] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[3068] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3069] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[3070] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3071] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3072] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[3073] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[3074] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[3075] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[3076] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[3077] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[3078] open  cps : Fin (m + 1) → ByteArray × ByteArray
[3079] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[3080] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[3081] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[3082] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[3083] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap (2 ^ 39) kV sysV TV idxV d pre → LeafConcl d
[3084] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 1706
[3085] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[3086] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[3087] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap (2 ^ 39) kA kV sysV TV idxV lf.2
[3088] open  hsz : key.size < 2 ^ 64
[3089] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[3090] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[3091] open  key : ByteArray
[3092] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[3093] open  hm : Refine.Outer.NarrowCW.Matches prep
[3094] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[3095] open  hsrc : LO.base.source = prep.environment.source
[3096] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[3097] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[3098] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[3099] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[3100] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3101] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[3102] open  reserved : Ix.Cert.IxVMBridge.Digest8
[3103] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[3104] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[3105] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[3106] open  a : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
[3107] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[3108] open (local)  i : Fin 8
[3109] open  {predKey} : ByteArray
[3110] open  hsz : predKey.size < 2 ^ 64
[3111] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[3112] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[3113] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3114] open  hsrc : L.base.source = prep.environment.source
[3115] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[3116] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[3117] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[3118] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[3119] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[3120] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[3121] open  hname : R.name = sel.resolved.name
[3122] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[3123] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[3124] open  hargs : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
[3125] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[3126] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[3127] open  hm : Refine.Outer.NarrowRec.Matches prepared
[3128] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[3129] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[3130] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[3131] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[3132] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls
[3133] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[3134] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[3135] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[3136] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[3137] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls
[3138] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[3139] open  h64 : Refine.Lenient.SampleBound 64 calls
[3140] open  cb₀ : ByteArray
[3141] open  hcb₀ : cb₀.size < 2 ^ 35
[3142] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[3143] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[3144] open  hm : Refine.Outer.NarrowCW.Matches prepared
[3145] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[3146] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls
[3147] open  vkDig₀ : ByteArray
[3148] open  hvk32 : vkDig₀.size = 32
[3149] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[3150] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[3151] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls
[3152] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[3153] open  {x} : MultiStark.F
[3154] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[3155] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[3156] open  {ms} : StarkWire.BatchMessageList
[3157] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[3158] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[3159] open  {ws} : StarkWire.NatList
[3160] open  {wv} : Aiur.SourceValue MultiStark.F
[3161] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[3162] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[3163] open  weights : Refine.RepNatList h ws wv
[3164] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[3165] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[3166] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[3167] open  {name} : String
[3168] open  {args} : List (Aiur.SourceValue MultiStark.F)
[3169] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[3170] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[3171] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[3172] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[3173] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[3174] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[3175] open  {kb'} : ByteArray
[3176] open  {cb'} : ByteArray
[3177] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[3178] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[3179] open  {r0} : ℕ
[3180] open  {r1} : ℕ
[3181] open  {r2} : ℕ
[3182] open  {r3} : ℕ
[3183] open  {r4} : ℕ
[3184] open  {r5} : ℕ
[3185] open  {r6} : ℕ
[3186] open  {r7} : ℕ
[3187] open  {s0} : ℕ
[3188] open  {s1} : ℕ
[3189] open  {s2} : ℕ
[3190] open  {s3} : ℕ
[3191] open  {s4} : ℕ
[3192] open  {s5} : ℕ
[3193] open  {s6} : ℕ
[3194] open  {s7} : ℕ
[3195] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[3196] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[3197] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[3198] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[3199] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[3200] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[3201] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3202] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[3203] open (local)  a : k.toPinnedSystem = some S
[3204] open  {dV} : StarkWire.Digest32Words
[3205] open  {dA} : StarkWire.Digest32Words
[3206] open  {len} : ℕ
[3207] open  {rowsK} : ℕ
[3208] open  {rowsP} : ℕ
[3209] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[3210] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[3211] open  hkb : kb.size ≤ 8 * rowsK + 7
[3212] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[3213] open  hpb : pb.size ≤ 8 * rowsP + 7
[3214] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[3215] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[3216] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[3217] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[3218] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
