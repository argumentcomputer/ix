# Claim binder inventory

957 theorems, 40241 binder occurrences.

Generated from the built Lean declarations by [CheckClaimTheorems](../Scripts/CheckClaimTheorems.lean). Scope includes the [claims table](claims.md#2-machine-checked-theorems), the CLI theorem citations and all theorem roots in the compiled IxVM manifest.

Numbers in each row are inclusive ranges in declaration order. Look up the number in the binder key below. Repeated entries are shared by displayed name, type and status. Braces denote implicit parameters and brackets denote instance arguments.

* **open** means the theorem caller chooses the input or must supply the evidence. It includes data and adversary parameters as well as logical premises. A runnable predicate stays open unless this index identifies a check for that exact instance.
* **open (local)** applies inside a result branch or after a witness has been supplied. The local names refer to that branch. Existential outputs and facts inside a bad event are not inputs.
* **CI** means discharged by [CheckIxvmFir](../Scripts/CheckIxvmFirDriver.lean) in the IxCCAiur job for the linked program reconstructed from the pinned closure and equations only. It stays open for any other linked value.

Read the Lean declaration for the conclusion, definitions, branch structure and implicit arguments suppressed by the pretty printer. The index records hypotheses without asserting that a CLI route satisfies them.

## Theorem index

* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked` — 1–31
* `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked` — 1–8, 32–34, 10–12, 35–37, 15–16, 38, 18–19, 39–41, 21–30, 42
* `Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.first_batch` — 43–71
* `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.advance` — 72–89
* `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix.circuit` — 72, 84–86, 88–93
* `Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Result.resident` — 72–87, 94–95
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.exec_accumulate` — 43–44, 96, 45–46, 51–52, 97–105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_slice` — 43–44, 96, 45, 106, 46, 107–110, 99, 111–116, 101–102, 117–118, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.exec_draws_limbs` — 43–45, 61, 46, 109, 119–120, 51–53, 58–59, 56, 121, 99, 111, 122–123, 101–102, 124–126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.Slots.publics` — 51–52, 61, 127–130, 130
* `Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.draws` — 131–133
* `Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.exec_accumulate` — 43–44, 96, 45–46, 51–52, 134–135, 99–102, 136–137, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.buffer` — 138, 58, 60, 59, 45, 48, 139–144
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.pending_pinned` — 132, 131, 145
* `Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.accepted` — 53, 55, 146–154
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map` — 43–47, 109, 53, 58–59, 56, 60–61, 64, 155, 66, 156–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha` — 43–47, 109, 53, 56, 58–59, 61, 64, 60, 159, 99, 111, 160, 66, 161, 157–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits` — 43–47, 109, 53, 56, 58–61, 64, 162, 100, 66, 163, 157–158, 164–165, 157, 166–172
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.blocks` — 43, 173–175
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.calls` — 43, 176–177, 174, 178
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAt_iff` — 43, 179–180
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checked` — 43, 181–183, 174–175, 174, 178
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_header` — 43–44, 96, 45, 184, 74, 185–187, 72, 188–193, 101–102, 194–195, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.circuit_step` — 43–45, 72–74, 78–79, 86, 196–197, 101–102, 194, 198, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.claim_payload` — 43–47, 53, 109, 58–59, 61, 64, 56, 199, 99–100, 200, 157–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.commitment` — 43–45, 201–203, 101–102, 204–205, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_lookups` — 43–45, 184, 206–213, 101–102, 214–215, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes` — 43–44, 96, 45, 184–186, 72, 83, 74, 187, 75, 188–189, 216–218, 101–102, 219–220, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes_checked` — 43–45, 184–185, 75, 74, 73, 186, 72, 83, 78–79, 216, 221, 218, 101–102, 219, 222, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system` — 43–45, 72–73, 78–79, 202, 101–102, 223–224, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system_with_one` — 43–45, 72–73, 78–79, 202, 101–102, 223–224, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_widths` — 43–45, 184, 74, 206, 225–227, 210, 228–231, 101–102, 232–233, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_zeros_with_user` — 43–45, 184–185, 74, 206, 234, 210, 235–236, 101–102, 237–238, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.finish_circuit` — 43–45, 184–185, 74, 225–226, 239, 76, 240, 196, 241–242
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_circuit` — 43–44, 96, 45, 187, 72, 188–190, 101–102, 223, 243, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_nodes` — 43–44, 96, 45, 72, 187–189, 216, 101–102, 223, 243, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_pinned` — 43–45, 58–60, 46, 48, 244, 99, 111, 245–249
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_scanned` — 43–45, 72–73, 78–79, 227, 101–102, 223–224, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_tables` — 43–45, 72–73, 78–79, 209, 101–102, 223–224, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.lookup_payload` — 43–45, 61, 64, 47, 46, 109, 53, 58–59, 56, 121, 99, 111, 250–253, 157–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.message_payload_preserved` — 43–47, 53, 109, 58–59, 61, 64, 56, 60, 254, 99–100, 66, 255–256, 157–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.node_span` — 43–45, 184–185, 75, 74, 73, 186, 72, 83, 78–79, 64, 47, 216, 257, 221, 218, 258–259, 71
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_batch_tail` — 43–46, 58–59, 48, 260–263, 101–102, 264–265, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_claim_rows` — 43–44, 96, 45–46, 266–267, 72, 268–271, 261–262, 272–274, 101–102, 275–276, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_pinned` — 43–46, 58–59, 48, 60, 50, 53, 277, 99, 111, 278, 101–102, 279–280, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks` — 43–47, 109, 53, 56, 58–61, 64, 281, 99–100, 66, 255, 282–283, 157–158, 164–165, 157, 166–172
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_block` — 43–46, 48, 58–59, 284, 261, 285, 101–102, 279, 286, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_first` — 43–46, 58–59, 48, 50–51, 284, 99, 111, 287, 101–102, 279, 288, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start` — 43–47, 109, 53, 58–59, 56, 60–61, 64, 289, 99, 290, 66, 291–292, 157–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two` — 43–47, 109, 53, 58–59, 56, 61, 64, 293, 99, 294–296, 157–158
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first` — 43–46, 58, 60, 188–189, 297, 261, 298, 101–102, 299–300, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first_flush` — 43–46, 58, 60, 188–189, 297, 301, 261, 285, 101–102, 299–300, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_init` — 43–46, 58, 60, 189, 181, 302–303, 101–102, 304–305, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_seed` — 43–46, 58, 60, 189, 181, 302, 306, 101–102, 304, 307, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape_with_tables` — 43–46, 58, 60, 189, 188, 308, 261, 298, 101–102, 299, 309, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_vk_auth_with_tables` — 43–46, 58, 60, 189, 188, 310, 261, 298, 101–102, 299, 311, 126
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload` — 43–47, 109, 53, 56, 58–59, 61, 64, 312, 99, 111, 313–314, 157–158, 164–165, 157, 166–172
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.sampled` — 45, 58–59, 48, 138, 50–51, 315, 287
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_attempt` — 43–44, 96, 45–46, 107, 316, 109, 50, 99–100, 116, 317–318, 101–102, 319–320, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_base_bounded` — 43–44, 96, 45–46, 107, 321, 75, 109, 50, 322–324, 99, 290, 116, 317, 325–326, 101–102, 327–328, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_readState` — 43–44, 96, 45–46, 107, 329, 48, 99–100, 116, 330–331, 101–102, 332–333, 105
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_ext_cases` — 334–336
* `Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.observe_shard` — 337, 109, 338, 51–52, 56, 339–340
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First.checked` — 72–83, 341–346
* `Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.agrees` — 48–49, 338, 109, 50, 54–56, 347–349, 150–151, 350–353
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.bridged_qrom` — 354–359, 188, 79, 360–370, 370, 370–371
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.disagreement_of_rejection` — 357, 372–373, 188, 79, 360, 374–376
* `Cryptix.CertiWHIR.Exec.TraceExtract.BridgedTrace.production_contexts` — 355
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_qrom` — 354–356, 377–379, 357–359, 188, 79, 360–364, 380, 366, 381, 367–368
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.bridged_spec` — 382–386, 79, 387–390
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift_sound` — 384–385, 391, 389
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_qrom` — 354–356, 392–394, 357, 188, 79, 360, 374, 395–397, 366, 398, 369–370, 370, 370–371
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_spec` — 382–385, 399, 386, 79, 400, 389, 401
* `Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.direct_zk_qrom` — 354–356, 392–394, 357, 188, 79, 360, 374, 395–396, 402, 366, 398
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128` — 403, 5, 404–406, 23, 407, 25–27, 408–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 414–416, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 417, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 418, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 419, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 420, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 421, 415–416, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128` — 403, 5, 404–405, 422, 406, 23, 407, 25–27, 408–410, 423, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 424, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 425, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 426, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 427, 415–416, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128` — 403, 5, 404–405, 422, 406, 23, 407, 25–27, 408–410, 428, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 429, 415–416, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 430, 415–416, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128` — 403, 5, 404–406, 23, 407, 25–27, 408–410, 431, 412–413
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25` — 432–469, 370, 470
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J` — 432–442, 471, 444, 472–473, 447, 474–475, 450–458, 476–479, 463–469, 370, 480
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23` — 432–433, 481, 434–440, 482, 441, 483–484, 444, 485–488, 453, 455–456, 489, 458, 490–493, 463–464, 494, 465, 495–499
* `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23` — 432–433, 481, 434–440, 482, 441, 483–484, 444, 485–488, 453, 455–456, 489, 458, 500–503, 463–464, 494, 465, 495–499
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123` — 504–527, 6, 528–552, 549–550, 553–554, 552, 549–550, 555
* `Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 504–527, 6, 528–529, 556, 532–552, 549–550, 553–554, 552, 549–550, 555
* `Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123` — 504–509, 511–517, 519–527, 6, 528–529, 556–557, 533–538, 558, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` — 506–509, 511–515, 522–527, 559, 6, 528–531, 557, 533, 560, 535–538, 561, 540–545, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs` — 562
* `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true` — none
* `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` — 563–591, 26, 592–604
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone` — 605–610, 403, 5, 404–406, 23, 407, 25–27, 408–410, 611, 182, 612–623, 369–370, 370, 370–371, 182, 624–626, 182, 627–629, 182, 627, 630–632, 182, 633–635
* `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone` — 605–609, 636, 403, 5, 404–405, 422, 406, 23, 407, 25–27, 408–410, 637, 182, 612–618, 620–623, 182, 624, 638, 619, 625–626, 182, 627–629, 182, 627, 639–640, 182, 627–629, 182, 627, 639, 182, 641–645, 619, 646–651, 369–370, 370, 370–371, 182, 652, 625, 653, 182, 627–629, 182, 627, 654–695, 498–499, 668–683, 696, 686, 697–698, 687–695, 699–708, 671–672, 674, 709–713, 691, 714–728, 708, 671–672, 674, 729–731, 712, 732, 691, 714, 733–739, 720, 740, 722–728, 708, 671–672, 674, 741–743, 712, 744, 691, 714, 745–749, 738–739, 668–678, 750–752, 682, 753, 684–689, 754, 691, 755–759, 499, 668–678, 750–752, 682, 753, 760, 686, 697–698, 687–689, 754, 691, 755–758, 668–678, 750–751, 761, 682, 762, 684–689, 754, 691, 763–766, 759, 499, 668–678, 750–751, 761, 682, 762, 760, 686, 697–698, 687–689, 754, 691, 763–766, 668–678, 750, 680–691, 767–770, 498–499, 668–678, 750, 680–683, 696, 686, 697–698, 687–691, 767–770, 668–678, 750, 680–691, 771–774, 498–499, 668–678, 750, 680–683, 696, 686, 697–698, 687–691, 771–774
* `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional` — 775–776, 565, 777–779, 569–586, 780–782, 590, 783, 26, 592–601, 784, 603–604
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone` — 785, 606–607, 786–790, 1–3, 791, 19, 792, 21, 793–796, 569–573, 797–803, 590, 804, 26–27, 409, 805–807
* `Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone` — 785, 606–607, 808, 699–708, 671–672, 674, 709–713, 691, 714–728, 708, 671–672, 674, 729–731, 712, 732, 691, 714, 733–739, 720, 740, 722–728, 708, 671–672, 674, 741–743, 712, 744, 691, 714, 745–749, 738–739, 668–678, 750–752, 682, 753, 684–689, 754, 691, 755–759, 499, 668–678, 750–752, 682, 753, 760, 686, 697–698, 687–689, 754, 691, 755–758, 668–678, 750–751, 761, 682, 762, 684–689, 754, 691, 763–766, 759, 499, 668–678, 750–751, 761, 682, 762, 760, 686, 697–698, 687–689, 754, 691, 763–766, 668–678, 750, 680–691, 767–770, 498–499, 668–678, 750, 680–683, 696, 686, 697–698, 687–691, 767–770, 668–678, 750, 680–691, 771–774, 498–499, 668–678, 750, 680–683, 696, 686, 697–698, 687–691, 771–774
* `Ix.Cert.Aggr.V7Child.BindingDischarge.canonical` — 809–812
* `Ix.Cert.Aggr.V7Child.BindingDischarge.observed` — 809, 813–823, 823
* `Ix.Cert.Aggr.V7Child.BindingDischarge.verified` — 809, 814–819, 822
* `Ix.Cert.Aggr.V7Child.BindingDischarge.well_formed` — 809, 824–825
* `Ix.Cert.Aggr.V7Child.CatalogChecks.classOf.fields` — 813, 826–833
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog.fields` — 813, 826–827, 834–836
* `Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv.fields` — 813, 826–827, 834, 828–829, 837, 831, 835, 838–839
* `Ix.Cert.Aggr.V7Child.CatalogChecks.part.fields` — 813, 840–841, 826–827, 842–843
* `Ix.Cert.Aggr.V7Child.CatalogChecks.preimage.stream` — 813, 826–827, 834, 840, 844
* `Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase.fields` — 813, 826–831, 845–849
* `Ix.Cert.Aggr.V7Child.CatalogChecks.tree.fields` — 813, 826–827, 835, 841, 850
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog` — 813–814, 816, 815, 819, 851–871
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.cross` — 813–814, 816, 815, 819, 851–856, 872–888, 865, 870, 889
* `Ix.Cert.Aggr.V7Child.CatalogDerivation.discharge` — 813–814, 816, 815, 819, 853–856, 809, 890, 818, 820, 891, 821, 892–898, 865, 823, 823, 870–871
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.child_wires` — 813–814, 816, 815, 899, 819, 851–852, 900
* `Ix.Cert.Aggr.V7Child.CatalogReceipt.selected` — 813–814, 816, 815, 819, 851–852, 901–902, 821, 903–907
* `Ix.Cert.Aggr.V7Child.DischargeChecks.context.fields` — 813, 826–829, 837, 831, 845–848, 908
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding.fields` — 813, 826–827, 834, 828–829, 909
* `Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv.fields` — 813, 826–827, 834, 828–829, 837, 831, 835, 838, 910
* `Ix.Cert.Aggr.V7Child.DischargeChecks.preimage.stream` — 813, 826–827, 834, 840, 911
* `Ix.Cert.Aggr.V7Child.LinkChecks.dynamic` — 813–814, 912–914, 826–827, 915–919
* `Ix.Cert.Aggr.V7Child.LinkChecks.evaluation` — 813–814, 912–914, 826–827, 915, 920, 916, 851–852, 917–918, 921–926, 823, 823
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic` — 813–814, 927, 815–816, 928, 917–918, 929–931
* `Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation` — 813–814, 927, 851–852, 815–816, 928, 917–918, 921, 929, 932–933, 922–923, 931, 823, 823
* `Ix.Cert.Aggr.V7Child.ObservedEntry.wrap` — 813–814, 934–937
* `Ix.Cert.Aggr.V7Child.PairChild.accepted_frame` — 938, 814, 939
* `Ix.Cert.Aggr.V7Child.RangeChecks.join` — 813–814, 912–914, 826–827, 915, 920, 916, 851–852, 940, 921–925, 941, 823, 823
* `Ix.Cert.Aggr.V7Child.RangeChecks.leaf` — 813, 912–914, 826–827, 915–916, 940, 942–943
* `Ix.Cert.Aggr.V7Child.RangeChecks.output_of_obs` — 813, 914, 826–827, 915–916, 940, 944
* `Ix.Cert.Aggr.V7Child.RangeChecks.root` — 813–814, 912–914, 826–827, 915, 920, 916, 942, 945, 925, 946, 823
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_join` — 813–814, 927, 851–852, 815–816, 928, 940, 921, 929, 947, 933, 922–923, 931, 823, 823
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf` — 813–814, 927, 815–816, 928, 940, 942, 929, 948, 931
* `Ix.Cert.Aggr.V7Child.RangeChecks.verified_root` — 813–814, 927, 815–816, 928, 942, 929, 949–950, 931, 823
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.local_link` — 951, 794, 952–958
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.of_walk` — 951, 794, 952–953, 813–814, 816, 959, 954–956, 960–965
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.read_iff` — 951, 794, 952–957
* `Ix.Cert.Aggr.V7Child.ReceiptTree.Request.reconstructed` — 951, 794, 952–953, 813–814, 816, 959, 954–956, 961, 966–969
* `Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt` — 813–814, 816, 815, 970, 890, 971–976
* `Ix.Cert.Aggr.V7Child.ReceiptTree.evidence_iff` — 813–814, 816, 959, 815, 977
* `Ix.Cert.Aggr.V7Child.ReceiptTree.fromExtraction` — 978, 778, 813–814, 816, 959, 794, 952, 979–980, 955, 981–982, 961, 983–989
* `Ix.Cert.Aggr.V7Child.ReceiptTree.valid_of_reached` — 794, 952, 978, 990–991, 980, 955, 982, 961, 992–995
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_none_iff` — 794, 952, 978, 953, 996–1000, 599
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_some_iff` — 794, 952, 978, 953, 996–1000, 599, 962–963
* `Ix.Cert.Aggr.V7Child.ReceiptTree.walk_iff` — 794, 952, 978, 953, 996–1000, 599
* `Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at` — 814, 816, 815, 890, 971, 975, 973, 976, 1001–1004
* `Ix.Cert.Aggr.V7Child.WrapTrace.binding` — 813–814, 75, 815, 1005–1006, 816, 936, 1007–1010
* `Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation` — 813–814, 75, 1005, 936, 1008
* `Ix.Cert.Aggr.V7Child.boundSlot` — 813, 826–827, 914–915, 1011–1017, 920, 1018–1020, 823
* `Ix.Cert.Aggr.V7Child.catalogDispatch` — 813–814, 936, 826, 920, 1021–1023
* `Ix.Cert.Aggr.V7Child.catalogInputs` — 813–814, 912–914, 826–827, 915, 920, 899, 1024–1025, 916, 842, 1026–1028, 925, 1029, 823, 823
* `Ix.Cert.Aggr.V7Child.decoded_header` — 1030–1032
* `Ix.Cert.Aggr.V7Child.decoderWords_sound` — 826, 1033–1035
* `Ix.Cert.Aggr.V7Child.dischargeDispatch` — 813–814, 936, 826, 920, 1021–1022, 1036
* `Ix.Cert.Aggr.V7Child.dischargeInputs` — 813–814, 912–914, 826–827, 915, 920, 1037, 1024–1025, 916, 1038, 1026–1028, 925, 1039, 823, 823
* `Ix.Cert.Aggr.V7Child.installed_header` — 1030, 1003, 374, 1040
* `Ix.Cert.Aggr.V7Child.leafWrap` — 813, 826–827, 915, 914, 1041–1042, 815, 1043–1044, 816, 1045, 1006, 936, 1046–1047, 1007, 1048–1051
* `Ix.Cert.Aggr.V7Child.linkOne_eq` — 1052–1053
* `Ix.Cert.Aggr.V7Child.pairChildrenBinding` — 814, 1024–1025, 1054–1055, 920, 1026–1028, 1056–1058
* `Ix.Cert.Aggr.V7Child.pairDispatch` — 813–814, 936, 826, 920, 1021–1022, 1059
* `Ix.Cert.Aggr.V7Child.pairInputs` — 813–814, 912–914, 826–827, 915, 920, 1001, 1060–1061, 1024–1025, 916, 1062, 1026–1028, 925, 1063, 823, 823
* `Ix.Cert.Aggr.V7Child.pairSlotRows` — 813, 1041–1042, 1015–1017, 1064–1065, 826, 1066, 827, 1067–1072, 920, 1073–1076, 823, 823
* `Ix.Cert.Aggr.V7Child.pairSlots` — 813, 1041–1042, 914, 1015–1017, 916, 826–827, 915, 920, 1077–1079, 1069–1070, 1062, 1073, 925, 1080, 823, 823
* `Ix.Cert.Aggr.V7Child.quadChildrenBinding` — 814, 920, 1081, 852, 938, 1082–1096
* `Ix.Cert.Aggr.V7Child.quadDispatch` — 813–814, 936, 826, 920, 1021–1022, 1097
* `Ix.Cert.Aggr.V7Child.quadSlotRows` — 813–814, 912–913, 920, 1071–1072, 1098–1112, 1081, 852, 938, 1082, 1087–1091, 1113–1117, 823, 823, 823, 823
* `Ix.Cert.Aggr.V7Child.quadSlots` — 813, 1041–1042, 914, 1015–1017, 916, 826–827, 915, 920, 1077, 1118, 1018–1019, 1119, 823, 823, 823, 823
* `Ix.Cert.Aggr.V7Child.recursiveWrap` — 813, 826–827, 915, 914, 1041–1042, 815, 1043–1044, 816, 1045, 1006, 936, 1046–1047, 1120–1122, 1049–1050, 1123
* `Ix.Cert.Aggr.V7Child.remainingDispatch` — 813–814, 936, 826, 920, 1021–1022, 1124
* `Ix.Cert.Aggr.V7Child.remainingDispatch_of_selected` — 813–814, 936, 826, 920, 1125, 1021–1022, 1126
* `Ix.Cert.Aggr.V7Child.terminalBinding` — 814–815, 1006, 816, 936, 1127–1133
* `Ix.Cert.Aggr.V7Child.verifiedCatalogInputs` — 813–814, 819, 1024–1025, 815–816, 1134, 842, 821, 903, 1135, 1026–1027, 1136, 823, 823
* `Ix.Cert.Aggr.V7Child.verifiedPair` — 813–814, 1024–1025, 815–816, 936, 374, 826, 920, 1134, 1062, 1022, 1059, 1028, 1026–1027, 1137, 823, 823
* `Ix.Cert.Aggr.V7Child.verifiedQuad` — 813–815, 1077, 816, 936, 374, 826, 920, 1118, 1022, 1138, 1018, 1137, 823, 823, 823, 823
* `Ix.Cert.Aggr.V7Child.verifiedQuadChildren` — 813–814, 1081, 852, 938, 1082, 815–816, 936, 374, 826, 920, 1134, 1118, 1022, 1097, 1091, 1087–1090, 1137, 823, 823, 823, 823
* `Ix.Cert.Aggr.V7Child.wrapDispatch` — 813–814, 934–936, 826, 920, 1134, 1022, 1139–1140
* `Ix.Cert.Aggr.V7DirectKey.canonical_sizes` — 1030, 1141–1142
* `Ix.Cert.Aggr.V7DirectKey.capacity` — 1030, 1143–1146
* `Ix.Cert.Aggr.V7DirectKey.covered` — 1030, 374, 515, 1007, 1143–1144, 1147–1148, 182, 1149
* `Ix.Cert.Aggr.V7DirectKey.dispatch` — 1030, 1141–1142, 1150
* `Ix.Cert.Aggr.V7DirectKey.first_message` — 1030, 1141, 1151, 1142, 1152
* `Ix.Cert.Aggr.V7DirectKey.installed` — none
* `Ix.Cert.Aggr.V7DirectKey.shard_message` — 1030, 1141, 1153, 1142, 1154–1156, 92, 1157
* `Ix.Cert.Aggr.V7DirectReceipt.accepted` — 1030, 374, 515, 1007, 1147
* `Ix.Cert.Aggr.V7DirectReceipt.canonical` — 1141, 1153, 1158–1163
* `Ix.Cert.Aggr.V7DirectReceipt.qrom_bound` — 794–796, 569–573, 1164–1168, 1–3, 791, 1169, 19, 1170, 21, 793, 797–801, 1171–1172, 590, 1173, 26–27, 409, 1174
* `Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound` — 1175, 853–856, 1176–1179, 867–868, 1180, 870–871
* `Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound` — 1175, 853–856, 1176, 1181, 892–893, 1182–1183, 870–871
* `Ix.Cert.Aggr.acceptedAggrTreeV7_sound` — 1175, 853–855, 1184–1188
* `Ix.Cert.Aggr.aggregated_root_catalog_sound` — 1189, 855–856, 1190–1191, 1177, 1192–1198
* `Ix.Cert.Aggr.aggregated_root_checkEnv_sound` — 1189, 855–856, 1190–1191, 1181, 892–893, 1182, 1199, 870–871
* `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` — 1200–1202, 1189, 855, 1203–1211
* `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound` — 1189, 855, 1212, 1190, 1213–1214, 892–893, 1215–1216, 1197–1198
* `Ix.Cert.Aggr.aggregated_root_sound` — 1217–1251, 1189, 855, 1252–1257
* `Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok` — 1258–1259
* `Ix.Cert.Aggr.quadJoin_sound_19` — 1200–1201, 1260–1290, 1290, 1290, 1290, 1290, 1290–1294, 1291
* `Ix.Cert.Aggr.quadJoin_sound_20` — 1200–1201, 1260–1287, 1295, 1289–1290, 1290, 1290, 1290, 1290, 1290–1294
* `Ix.Cert.Frontend.verifyElabProof_e2e_sound` — 1296–1312, 1309–1312
* `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` — 1296–1298, 1313–1314, 1299–1303, 1306–1307, 1315, 1309–1312, 1309–1312
* `Ix.Cert.Frontend.verifyStandaloneElabV1_sound` — 1316, 1298–1303, 1317–1318
* `Ix.Cert.IxVMBridge.V7Envelope.accepted_parts` — 815, 1030, 1003, 374, 1319
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_binding` — 815, 1030, 374, 515, 1320–1323
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_not_root` — 815, 1030, 1324, 374, 1325–1326, 337, 270, 1327–1329
* `Ix.Cert.IxVMBridge.V7Envelope.leaf_root_agree` — 815, 1043–1044, 816, 1005–1006, 1046–1047, 1007, 1330–1331
* `Ix.Cert.IxVMBridge.V7Envelope.root_binding` — 815, 1030, 374, 1325, 1332, 1326, 1333, 515, 1334–1335
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_narrow_root` — 1030, 374, 1336, 936, 1337, 515, 608, 1338–1339
* `Ix.Cert.IxVMBridge.WhirDispatch.accepted_root` — 1030, 374, 1336, 936, 515, 608, 1340
* `Ix.Cert.IxVMBridge.WhirDispatch.narrow_digest_eq` — 1326, 1333, 1337, 269, 1341–1345
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond` — 1–7, 1346, 8, 1347–1349, 19, 39–41, 21, 1350–1351, 24–27, 1352, 29, 1353–1354
* `Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond` — 1–6, 1355, 7, 1346, 8, 1356–1358, 1349, 19, 39, 21, 1350–1351, 24–27, 1352, 29, 1353, 1359
* `Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound` — 785, 606, 1360–1365, 1362–1363, 174, 1366–1368, 174, 1369
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` — 1370, 1002, 1371–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7` — 1370, 1002, 1371–1373, 1390–1391, 1376–1381, 549, 1392–1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389
* `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7` — 1370, 1002, 1371–1372, 1394–1396, 1390, 1397–1401, 1376–1381, 549, 1392–1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` — 1402–1405, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` — 1402, 1406, 1404–1405, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` — 1402, 1407, 1404–1405, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1` — 1402, 1408, 1404, 1409, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` — 1402, 1410–1418, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1404, 1419, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` — 1402, 1420–1421, 1412–1418, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1404, 1422, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` — 1402, 1423, 1404, 1409, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 1384, 528, 1385, 540, 1379, 542, 1386–1389
* `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds` — 699–708, 671–672, 674, 709–713, 691, 714–728, 708, 671–672, 674, 729–731, 712, 732, 691, 714, 733–739, 720, 740, 722–728, 708, 671–672, 674, 741–743, 712, 744, 691, 714, 745–749, 738–739, 668–678, 750–752, 682, 753, 684–689, 754, 691, 755–759, 499, 668–678, 750–752, 682, 753, 760, 686, 697–698, 687–689, 754, 691, 755–758, 668–678, 750–751, 761, 682, 762, 684–689, 754, 691, 763–766, 759, 499, 668–678, 750–751, 761, 682, 762, 760, 686, 697–698, 687–689, 754, 691, 763–766, 668–678, 750, 680–691, 767–770, 498–499, 668–678, 750, 680–683, 696, 686, 697–698, 687–691, 767–770, 668–678, 750, 680–691, 771–774, 498–499, 668–678, 750, 680–683, 696, 686, 697–698, 687–691, 771–774
* `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` — 1424, 1395–1396, 1356, 1425–1428, 1349, 1429–1431, 6, 1432, 528–530, 1433, 540, 1379, 542, 1386–1387, 1434–1435
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond` — 785, 606, 1360, 1436, 787–789, 1437, 1–3, 791, 19, 792, 21, 793–796, 569–573, 797–803, 590, 1438, 26–27, 409, 805–807
* `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64` — 785, 606, 1360, 1439–1443, 434–435, 437, 1444–1448, 458, 1449–1454, 738–739
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` — 1370, 1455–1458, 785, 1424, 1395–1396, 1459–1464, 540, 1379, 542, 1386–1389
* `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify` — 1370, 785, 1371–1373, 1424, 1395–1396, 1465–1467, 1460–1461, 1468, 540, 1379, 542, 1386–1389
* `Ix.Cert.ReaderStreamsTrace.compileCorrect` — 1469–1493, 1487–1488, 1494–1497, 1484–1485, 1498–1500
* `Ix.Cert.Security.guardedArity_soundness_133` — 1030, 1501, 1395–1396, 1502–1507, 1349, 6, 540, 1379, 542, 1387, 1435
* `Ix.Cert.Security.guardedField_soundness_133` — 1030, 1501, 1395–1396, 1502–1506, 1349, 6, 540, 1379, 542, 1387, 1435
* `Ix.Cert.Security.guardedMemo_soundness_133` — 1030, 1501, 1395–1396, 504–505, 515, 1508–1511, 1502–1506, 1349, 6, 540, 1379, 542, 1387, 1435
* `Ix.Cert.Security.guardedPerChannel_soundness_133` — 1030, 1501, 1395–1396, 1502–1507, 1349, 6, 540, 1379, 542, 1387, 1435
* `Ix.Cert.Security.guardedTrimmed_soundness_133` — 1030, 1501, 1395–1396, 1502–1507, 1349, 6, 540, 1379, 542, 1387, 1435
* `Ix.Cert.Security.innerV6_keyOk_stdQro61_5` — 1–6, 1355, 7, 1356–1357, 19, 39, 21, 1512, 23, 1513, 25–27, 1514–1517
* `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond` — 1–7, 1346, 8, 1347–1349, 19, 39–41, 21, 1350–1351, 24–27, 1352, 29, 1353, 1518
* `Ix.Cert.V7.ProfileAgreement.floor` — 1519
* `Ix.Cert.V7.ProfileAgreement.presets` — none
* `Ix.Cert.V7.batch_shard_bounds` — none
* `Ix.Cert.V7.cdhz25_strict_policy_controls` — none
* `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls` — none
* `Ix.Cert.V7.legacy_v7_queries_rejected` — none
* `Ix.Cert.V7.locked_presets_meet_cdhz25_floor` — none
* `Ix.Cert.Whir.BoundVerifier.accepted_v2_dispatch` — 1030, 1003, 374, 608, 1520
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe` — 1521–1523
* `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound` — 630–632, 182, 612–614, 631–632, 1524–1529, 625, 1530–1531, 182, 627–629, 182, 627, 631–632, 1525–1527, 1532, 1528–1529, 1533–1534, 182, 627–629, 182, 627
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest` — 1535, 605, 1536–1537, 607–608, 1538–1540, 823, 1541–1542
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound` — 605–610, 403, 5, 404–406, 23, 407, 25–27, 408–410, 611, 182, 612–615, 618–623, 1543, 369–370, 370, 370–371, 182, 624–625, 1544, 182, 627–629, 182, 627
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk` — 605–609, 636, 432–433, 481, 434–440, 482, 441, 483–484, 444, 485–488, 453, 455–456, 489, 458, 1545–1548, 498–499
* `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound` — 605–609, 636, 403, 5, 404–405, 422, 406, 23, 407, 25–27, 408–410, 637, 182, 612–615, 618, 620–623, 1549, 182, 624, 638, 619, 625, 1544, 182, 627–629, 182, 627, 639, 1550, 182, 627–629, 182, 627
* `Ix.Cert.Whir.FixedHopV7Claims.eq_word` — 1551, 826–827, 1552–1557
* `Ix.Cert.Whir.FixedHopV7Claims.root_aggregate` — 1551, 827, 1554, 1030, 374, 1336, 936, 1337, 1558–1559, 515, 608, 1560–1561, 1556, 1338–1339, 1562–1567
* `Ix.Cert.Whir.FixedHopV7Claims.root_transfer` — 1551, 826, 1554, 1568–1569, 1555–1556, 1570–1572, 1566, 1573
* `Ix.Cert.Whir.FixedHopV7Claims.same_claims` — 1551, 826–827, 1552–1553, 1574, 1554, 1033, 1575, 1555–1556, 1576–1578
* `Ix.Cert.Whir.FixedHopV7Claims.same_limbs` — 1551, 826–827, 1552–1553, 1574, 1554, 1033, 1555–1556, 1579–1580
* `Ix.Cert.Whir.FixedHopV7Claims.source_checked` — 1551, 1558, 1581
* `Ix.Cert.Whir.FixedHopV7FullSound.pack_digest64` — 1551, 826–827, 1574, 1554, 1582, 1555, 1583
* `Ix.Cert.Whir.FixedHopV7FullSound.root_checks` — 1551, 826–827, 1575, 1574, 1554–1555, 1584
* `Ix.Cert.Whir.FixedHopV7FullSound.root_wire` — 1551, 827, 1554, 1030, 374, 1336, 936, 1337, 1558–1559, 515, 608, 1560–1561, 1338–1339, 1562–1564
* `Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding` — 1585, 1030, 1003, 374, 1586–1592, 182, 1149, 1593, 1593, 1593–1595, 1593, 182, 1596, 1593
* `Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent` — 1585, 1030, 1003, 374, 1597–1598, 1588–1592, 182, 1149, 1593, 1593, 1593–1595, 1593, 182, 1596, 1593
* `Ix.Cert.Whir.SingleDigest.Direct.accepted` — 1585, 815, 1030, 1003, 374, 1599
* `Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate` — 1585, 815, 1030, 374, 1600, 936, 515, 1601
* `Ix.Cert.Whir.SingleDigest.Direct.accepted_floor` — 1585, 815, 1030, 1003, 374, 1599
* `Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch` — 1585, 1030, 1003, 374, 1586–1592
* `Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch` — 1585, 1030, 1003, 374, 1597–1598, 1588–1592
* `Ix.Cert.Whir.SingleDigest.Direct.accepted_vm` — 1585, 815, 1030, 374, 515, 1327, 1602
* `Ix.Cert.Whir.SingleDigest.Direct.authKey_concrete` — none
* `Ix.Cert.Whir.SingleDigest.Direct.installed` — none
* `Ix.Cert.Whir.SingleDigest.Direct.key_concrete` — none
* `Ix.Cert.Whir.SingleDigest.Direct.verify_concrete` — none
* `Ix.Cert.Whir.SingleDigest.Direct.zkKey_concrete` — none
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.adaptive_pair` — 1603–1605
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_calls` — 1264, 1606–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_installed` — 1264, 1606–1609
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.extend_table` — 1264, 1615–1619
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_bound` — 1200, 1620, 75, 1621
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_finite` — 1200, 1622
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_bound` — 1264, 1615–1616, 1609, 1150
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_calls` — 1264, 1615–1616, 1609–1610
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_lift` — 1264, 1615–1616, 1609
* `Ix.Cert.Whir.SingleDigest.Footprint.Domain.site_card` — 1264, 1615–1616, 1623–1625
* `Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_addresses` — 1626–1628, 1165, 1629, 1610–1611, 1630, 1613, 1631
* `Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_footprint` — 1610, 1626–1628, 1165, 1629, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_wire_digests` — 1632, 1585, 337, 270, 1325, 1332, 1326, 1333, 1633
* `Ix.Cert.Whir.SingleDigest.Footprint.Host.no_legacy_vm` — 1610, 1165, 1634–1636
* `Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_footprint` — 1610, 1165, 1634, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_wire_digest` — 1632, 1585, 337, 270, 1320–1321, 1637
* `Ix.Cert.Whir.SingleDigest.Footprint.Limits.accepted_cost` — 1585, 1030, 1003, 374, 815, 1599
* `Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform` — 1030, 1003, 374, 815, 1319, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Limits.presets` — none
* `Ix.Cert.Whir.SingleDigest.Footprint.Limits.uniform_execution` — 1585, 1030, 1003, 374, 815, 1599, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.aggregate_trace` — 1610, 1638, 1164, 1639, 1165, 1626, 1628, 1627, 1629, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_aggregate` — 1638, 1164, 1639, 1165, 1626, 1628, 1627, 1629
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_vm` — 1638, 1164, 1639, 1165, 1634
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.installed` — 1638, 1164, 1640, 1639
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate` — 1638, 1164, 1639, 1165, 1626, 1628, 1627, 1629
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm` — 1638, 1164, 1639, 1165, 1634
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.job_iff` — 1585, 815, 1030, 1003, 374
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.recorded` — 1610, 1638, 1164, 1640, 1639, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.success_log` — 1585, 815, 1030, 1003, 374, 1599
* `Ix.Cert.Whir.SingleDigest.Footprint.Online.uniform` — 1638, 1164, 1640, 1639
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.has_extension` — 1264, 1263, 1641–1646
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed` — 1264, 1263, 778, 1641–1642, 1647–1649
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_on_table` — 1264, 1263, 778, 1641–1642, 1647–1649, 1610
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.perm_zero` — 1650
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_bound` — 1264, 1263, 778, 1641–1642, 1647, 1623, 1649
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_installed` — 1264, 1263, 778, 1641–1642, 1647, 1649
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_run` — 1264, 1263, 778, 1641–1642, 1647, 1649, 1651
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay` — 1264, 1263, 778, 1641–1642, 1647–1648, 1623, 1652–1653, 1644–1645, 1654–1656, 1611, 1657
* `Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound` — 1264, 1263, 778, 1641–1642, 1647–1648, 1623, 1658, 571, 1659–1664
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.address_eq` — 1264, 1263, 1641–1642, 1665–1666
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.cap_upper` — 1264, 1641, 1623
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.check_calls` — 1264, 1263, 1641–1642, 1609–1610
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_bound` — 1264, 1263, 1641–1642, 1623, 1665, 1667
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_run` — 1264, 1263, 1641–1642, 1665, 1667, 1610
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.extend` — 1264, 1263, 1641–1642, 1668–1670, 1619
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_installed` — 1671
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_run` — 1610, 1671
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.lift_check` — 1264, 1263, 1641–1642, 1609
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.range_iff` — 1264, 1263, 1641–1642, 1603
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound` — 1264, 1263, 1641–1642, 1623, 75, 1672–1673
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed` — 1264, 1263, 1641–1642, 1674
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_run` — 1264, 1263, 1641–1642, 1674, 1610
* `Ix.Cert.Whir.SingleDigest.Footprint.Routes.site_card` — 1264, 1263, 1641–1642, 1623, 1658
* `Ix.Cert.Whir.SingleDigest.Footprint.Tail.transcript_tail_exact` — 1675–1681, 1610, 1682–1683
* `Ix.Cert.Whir.SingleDigest.Footprint.Tail.v7_tail_controls` — 1676, 1684–1685, 1610, 1686
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_calls` — 1610, 1687, 1639, 1688, 1626–1628, 1165, 1629, 1611–1614, 1613–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_recorded` — 1610, 1687, 1639, 1688, 1626–1628, 1165, 1629, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate` — 1687, 1639, 1688, 1626–1628, 1165, 1629
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify` — 1689, 1640, 1690
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.call_limit` — 1691
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate` — 1687, 1639, 1688, 1626–1628, 1165, 1629, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint` — 1689, 1640, 1690, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.route_limits` — none
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate` — 1610, 1687, 1639, 1688, 1626–1628, 1165, 1629
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed` — 1687, 1639, 1688, 1626–1628, 1165, 1629
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed` — 1689, 1640, 1690
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_verify` — 1689, 1640, 1690, 1610
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.schedules` — none
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_calls` — 1610, 1689, 1640, 1690, 1611–1614, 1613–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_footprint` — 1610, 1689, 1640, 1690, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.aggregate_execution` — 1585, 815, 1030, 374, 1043–1044, 936, 515, 1046, 1692, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.authenticated_key` — 1585, 1030, 48, 1693, 1611, 1694, 1613, 1695
* `Ix.Cert.Whir.SingleDigest.Footprint.bound_check` — 1610, 1696–1698
* `Ix.Cert.Whir.SingleDigest.Footprint.bound_checkZk` — 1610, 1699, 1697–1698
* `Ix.Cert.Whir.SingleDigest.Footprint.bounded_execution` — 1585, 1030, 1003, 374, 815, 1599, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.covers_check` — 1585, 1700–1701, 787, 1698, 1702, 1611, 1703, 1613, 1704
* `Ix.Cert.Whir.SingleDigest.Footprint.covers_checkZk` — 1585, 1700–1701, 1440, 1698, 1705, 1611, 1706, 1613, 1707
* `Ix.Cert.Whir.SingleDigest.Footprint.hiding_execution` — 1585, 1030, 1003, 374, 1586, 1611, 1708, 1613, 1709
* `Ix.Cert.Whir.SingleDigest.Footprint.hiding_footprint` — 990, 1710–1717, 1610–1614, 1611–1612
* `Ix.Cert.Whir.SingleDigest.Footprint.hiding_header` — 1585, 1030, 1003, 374, 1586, 1611, 1718, 1613, 1719
* `Ix.Cert.Whir.SingleDigest.Footprint.hiding_join` — 1585, 1030, 1003, 374, 1632, 1440, 1700, 1720–1723
* `Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate` — 815, 1030, 374, 1043–1044, 936, 515, 1046, 1724, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.installed_execution` — 1030, 1003, 374, 815, 1319, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.installed_vm` — 815, 1030, 374, 515, 1327, 1725, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.opening_footprint` — 1675, 1726–1727, 1677, 1728, 1681, 1729, 1610–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.positive_difficulty_buffered` — 1676, 1730, 1684, 1610, 1686, 1731
* `Ix.Cert.Whir.SingleDigest.Footprint.pruned_footprint` — 990, 1710–1711, 1732, 1713–1716, 1733, 1610–1614, 1611–1612
* `Ix.Cert.Whir.SingleDigest.Footprint.run_opening` — 1675, 1726–1727, 1677, 1728, 1681, 1729, 1610
* `Ix.Cert.Whir.SingleDigest.Footprint.transcript_zero` — 1675, 1734, 1682, 1676, 1678–1681
* `Ix.Cert.Whir.SingleDigest.Footprint.transparent_execution` — 1585, 1030, 1003, 374, 1597, 1611, 1735, 1613, 1736
* `Ix.Cert.Whir.SingleDigest.Footprint.transparent_header` — 1585, 1030, 1003, 374, 1597, 1611, 1737, 1613, 1738
* `Ix.Cert.Whir.SingleDigest.Footprint.transparent_join` — 1585, 1030, 1003, 374, 1632, 787, 1700, 1720, 1739–1741
* `Ix.Cert.Whir.SingleDigest.Footprint.vm_execution` — 1585, 815, 1030, 374, 515, 1327, 1602, 1611–1614
* `Ix.Cert.Whir.SingleDigest.Footprint.zero_difficulty` — 1676, 1684, 1610, 1686
* `Ix.Cert.Whir.SingleDigest.accepted` — 1585, 1002–1003, 607–608, 1742
* `Ix.Cert.Whir.SingleDigest.accepted_aggregate` — 1585, 1743–1744, 1043–1044, 936, 374, 1046, 515, 608, 1745
* `Ix.Cert.Whir.SingleDigest.accepted_fixed` — 1585, 1002–1003, 374, 608, 1746
* `Ix.Cert.Whir.SingleDigest.accepted_transcript` — 1585, 1002–1003, 607–608, 1742
* `Ix.Cert.Whir.SingleDigest.address_concrete` — none
* `Ix.Cert.Whir.SingleDigest.aggregateWire_claim` — 1610, 1747, 1165, 1629
* `Ix.Cert.Whir.SingleDigest.aggregateWire_concrete` — none
* `Ix.Cert.Whir.SingleDigest.aggregate_concrete` — 1688, 1687, 1626–1628, 1165, 1629, 1639
* `Ix.Cert.Whir.SingleDigest.aggregate_transcript` — 1585, 1743–1744, 1043–1044, 936, 374, 1046, 515, 608, 1745
* `Ix.Cert.Whir.SingleDigest.allowed_concrete` — none
* `Ix.Cert.Whir.SingleDigest.b2m16_concrete` — none
* `Ix.Cert.Whir.SingleDigest.claim_concrete` — none
* `Ix.Cert.Whir.SingleDigest.fixed_concrete` — 1689, 1640, 1690
* `Ix.Cert.Whir.SingleDigest.installed_transcript` — 1002–1003, 607–608, 1748
* `Ix.Cert.Whir.SingleDigest.leafInput_eq_iff` — 1325, 1332, 1749–1752
* `Ix.Cert.Whir.SingleDigest.leafInput_ne_nodeInput` — 1753–1758
* `Ix.Cert.Whir.SingleDigest.leafInput_ne_query` — 1753–1754, 1759–1761
* `Ix.Cert.Whir.SingleDigest.narrow_concrete` — none
* `Ix.Cert.Whir.SingleDigest.nodeInput_eq_iff` — 1762–1765, 1751–1752
* `Ix.Cert.Whir.SingleDigest.nodeInput_ne_query` — 1755–1756, 1759–1761
* `Ix.Cert.Whir.SingleDigest.pair_concrete` — 1760, 1766–1767
* `Ix.Cert.Whir.SingleDigest.query_eq_iff` — 1768–1769, 1326, 1333
* `Ix.Cert.Whir.SingleDigest.rounds` — 1770
* `Ix.Cert.Whir.SingleDigest.verify_concrete` — none
* `Ix.Cert.Whir.SingleDigest.vmWire_claim` — 1610, 1165, 1634
* `Ix.Cert.Whir.SingleDigest.vmWire_concrete` — none
* `Ix.Cert.Whir.SingleDigest.whir_concrete` — none
* `Ix.Cert.Whir.V7BatchFraming.checked_batch` — 1771, 1002, 1701, 1003, 1772–1773
* `Ix.Cert.Whir.V7BatchFraming.checked_mismatch` — 1771, 1002, 1701, 1003, 1158, 1774, 1772–1773, 1775–1776
* `Ix.Cert.Whir.V7BatchFraming.decoded_mismatch` — 1771, 1701, 1158, 1774, 1772, 1777, 1776
* `Ix.Cert.Whir.V7BatchFraming.direct_receipt` — 1030, 374, 1336, 936, 816, 814, 890, 608, 58, 78, 1771, 1778–1781
* `Ix.Cert.Whir.V7BatchFraming.fixed_receipt` — 1030, 374, 1336, 936, 816, 1337, 1782–1783, 1701, 814, 890, 608, 58, 78, 1771, 1784, 1339, 1779–1780, 1785, 1772, 1786
* `Ix.Cert.Whir.V7BatchFraming.reject_wrong_count` — 1771, 1002, 1701, 1003, 1158, 1772, 1787–1788
* `Ix.Cert.Whir.V7Circuit.accepted_draw` — 43, 1030, 1003, 374, 1789, 608, 1158, 357, 1790–1794, 369–370, 370, 370–371, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7Circuit.accepted_scan` — 43, 1030, 1003, 374, 1789, 608, 357, 1790–1791, 1793, 369–370, 370, 370–371
* `Ix.Cert.Whir.V7Circuit.checks_entry` — 43, 1790
* `Ix.Cert.Whir.V7Circuit.decoder` — 43, 78–79, 1790, 1795–1797, 101–102, 223, 1798–1799
* `Ix.Cert.Whir.V7Circuit.first_layout` — 43, 78–79, 1800
* `Ix.Cert.Whir.V7Circuit.scanned` — 43, 78–79, 1790, 1801
* `Ix.Cert.Whir.V7ClaimLink.accepted_hop3_pin` — 1030, 1003, 374, 608, 1520
* `Ix.Cert.Whir.V7ClaimLink.direct_batch` — 1030, 374, 1336, 936, 515, 608, 58, 78, 1771, 1340, 1779
* `Ix.Cert.Whir.V7ClaimLink.fixed_batch` — 1030, 374, 1336, 936, 1337, 1558, 515, 608, 58, 78, 1771, 1338–1339, 1779, 1802
* `Ix.Cert.Whir.V7ClaimLink.full_wire_binding` — 1003, 1803, 1700, 1804–1805
* `Ix.Cert.Whir.V7ClaimLink.hop3_qrom_wire` — 1030, 1003, 374, 1789, 608, 1158, 1520, 1792, 357, 399, 1806–1811, 369–370, 370, 370–371
* `Ix.Cert.Whir.V7ClaimLink.wire_eq_or_mismatch` — 1003, 1158, 1700, 1792, 1812
* `Ix.Cert.Whir.V7FirstDraw.accepted_draw` — 43, 1030, 1003, 374, 1789, 608, 1158, 357, 1813, 1791–1793, 1814, 369–370, 370, 370–371, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit` — 43, 1030, 1003, 374, 1789, 608, 357, 1813, 1791, 1793, 369–370, 370, 370–371
* `Ix.Cert.Whir.V7FirstDraw.decoder` — 43, 78–79, 1813, 1815, 1796–1797, 101–102, 223, 1798–1799
* `Ix.Cert.Whir.V7FirstDraw.draw` — 43, 78–79, 45, 58, 60, 59, 47, 64, 1813, 1816–1821
* `Ix.Cert.Whir.V7FirstDraw.first_circuit` — 43, 78–79, 1813, 1801
* `Ix.Cert.Whir.V7FirstDraw.reached` — 43, 78–79, 1003, 1158, 1813, 1822, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7Pinned.accepted_pinned` — 43, 1030, 1003, 374, 1789, 608, 1158, 357, 1823, 1791–1793, 369–370, 370, 370–371
* `Ix.Cert.Whir.V7Pinned.reached` — 43, 78–79, 1003, 1158, 1823–1824, 1792, 1825
* `Ix.Cert.Whir.V7Rom.accepted_first` — 43, 1030, 1003, 374, 1789, 608, 1158, 357, 1826, 1791–1793, 1827, 369–370, 370, 370–371, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7Rom.accepted_start` — 43, 1030, 1003, 374, 1789, 608, 357, 1826, 1791, 1793, 369–370, 370, 370–371
* `Ix.Cert.Whir.V7Rom.checked` — 43, 1826, 182–183, 182–183, 1828, 182–183, 1829, 174, 1830
* `Ix.Cert.Whir.V7Rom.observe` — 43, 78–79, 1003, 1158, 1826, 1831–1832, 1792, 1825, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7Rom.observe_decoded` — 43, 78–79, 1003, 1158, 1833, 75, 1834–1835, 58, 60, 1826, 1836–1845, 1792, 1825, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7Rom.start` — 43, 78–79, 45, 1826, 101–102, 1846–1848
* `Ix.Cert.Whir.V7System.accepted_draw` — 43, 1030, 1003, 374, 1789, 608, 1158, 357, 1849, 1791–1793, 369–370, 370, 370–371, 164–165, 164–165, 164–165
* `Ix.Cert.Whir.V7System.checks_entry` — 43, 1849
* `Ix.Cert.Whir.V7System.decoder` — 43, 78–79, 1849, 1796–1797, 101–102, 223, 1798–1799
* `Ix.Cert.Whir.V7System.observed` — 43, 78–79, 1003, 1158, 1849, 1801, 1792, 1825, 164–165, 164–165, 164–165
* `Ix.Cert.compileWritten_sound_live` — 1850–1876, 1484–1489, 1877, 1491–1493, 1487–1488, 1494, 1878, 1496–1497, 1484–1485, 1498, 1879–1880, 1484–1486, 1881–1882, 1881, 1883–1884, 1487–1489, 1885, 1491–1493, 1487–1488, 1494, 1886, 1496–1497, 1484–1485, 1498, 1887–1888, 1484–1485, 1498, 1887–1888, 1484–1486, 1881–1882, 1881, 1883–1884, 1487–1489, 1885, 1491–1493, 1487–1488, 1494, 1886, 1496–1497, 1484–1485, 1498, 1887–1888, 1484–1485, 1498, 1887–1895
* `Ix.HostAdmission.Checked.no_empty_type` — 1896, 1851, 1897, 1867, 1861, 1898–1900, 1496–1497, 1901–1902
* `Ix.HostAdmission.Checked.tierTyped_readTier` — 1896, 1851, 1897, 1867, 1861, 1898
* `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound` — 1896, 1851, 1903–1908, 1898, 1909–1911, 1910, 1912–1914, 1913, 1915, 1899–1900, 1496–1497, 1901–1902
* `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound` — 1896, 1851, 1916–1917, 1905, 1918–1921, 1910–1911, 1910, 1912–1913, 1915, 1899–1900, 1496–1497, 1901–1902
* `Ix.HostAdmission.certify_pinned_trustAnchors` — 1867, 1861, 1897, 1922–1923, 1913–1914
* `Ix.Kernel.Admission.checkBytesStrict_no_empty_type` — 1924, 1851, 1925–1927, 1861, 1928–1932, 1899, 1933, 1496–1497, 1901, 1934
* `Ix.Kernel.Admission.checkBytesWith_no_empty_type` — 1924, 1851, 1926–1927, 1935, 1861, 1928–1931, 1936, 1899, 1933, 1496–1497, 1901, 1934
* `Ix.Kernel.model_exists` — 1937, 1850–1851, 1938–1941
* `Ix.Kernel.model_exists_cfg` — 1937, 1850–1851, 1938–1939, 1942, 1940, 1943
* `IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet` — 1944–1959, 75, 1960–1961, 1861, 1962–1973
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–2050
* `IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1987, 2051–2052, 1990–2012, 2053, 2014–2050
* `IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet` — 1960, 2054–2069, 1954–1955, 2070, 2011, 2071, 1223, 2072–2075, 1218–1220, 1224, 2076–2097, 1982, 2098–2104, 2017–2034, 1238, 2105–2118, 1229, 2119–2135, 516, 2136–2151, 2039–2050, 2152–2157
* `IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` — 1850–1851, 2158, 1214, 2159–2169
* `IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound` — 2170–2174, 2069, 2175–2177, 1955, 2178–2204, 1150, 2205–2214
* `IxCC.AiurBackend.StreamBindings.GuardedLinked.sound` — 1987, 47, 515, 2187–2189, 2215–2218, 2197–2199, 2219–2220, 2089, 2221–2227, 2225, 2228–2233, 2227, 2234–2241
* `IxCC.AiurBackend.StreamBindings.Implementations.sound` — 2170–2172, 2174, 2069, 2175–2177, 1955, 2178–2189, 2242, 2191–2199, 2243–2244, 2202, 2245–2248, 2206–2210, 2249–2251
* `IxCC.AiurBackend.StreamBindings.Linked.guarded` — 1987, 2252–2264, 2262–2263, 2265–2266, 2253–2264, 2262–2263, 2265–2266
* `IxCC.AiurBackend.StreamBindings.Linked.sound` — 1987, 47, 515, 2187–2189, 2215–2216, 2252, 2218, 2197–2199, 2219–2220, 2089, 2221–2224, 2243, 2267, 2202, 2268–2269, 2247–2248, 2206, 2270–2276
* `IxCC.AiurBackend.StreamBindings.Pack16.implements` — 2187–2189, 2277, 1987, 47, 515, 2215–2216, 2218, 2278–2281, 2225, 2282, 2229–2233, 2227, 2234–2239, 2283
* `IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound` — 2170–2172, 2174, 2069, 2175, 2284, 1947, 2084, 75, 2187–2188, 2285–2296
* `IxCC.AiurBackend.StreamBindings.V7.catalogue` — 2277, 1987, 2278, 2297–2298, 2280–2281
* `IxCC.AiurBackend.StreamBindings.guardedLinked_of_check` — 1987, 2299, 2253–2264, 2262–2263, 2265–2266, 2253–2264, 2262–2263, 2265–2266
* `IxCC.Correct.Ep1Bridge.Cells.verify_sound` — 2300–2306, 1861, 2307–2317, 2314, 2318–2321, 1491–1492, 2310–2315, 2322–2327, 1491–1492, 2328, 1496–1497
* `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional` — 1896, 1851, 2329–2330, 2303, 2331–2332, 1861, 2333–2335, 1883, 2336–2337, 1492, 182, 2338–2340, 2310–2317, 2314, 2318–2319, 2310–2315, 2337, 1492, 2341, 1496–1497, 2322, 2337, 1492, 2341, 1496–1497, 2310–2317, 2314, 2318–2321
* `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional` — 1896, 1851, 2303, 2331–2332, 1861, 2333–2334, 2342, 1883, 2336–2337, 1492, 182, 2338–2340, 2310–2317, 2314, 2318–2319, 2310–2315, 2337, 1492, 2341, 1496–1497, 2322, 2337, 1492, 2341, 1496–1497, 2310–2317, 2314, 2318–2321
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` — 1896, 1851, 2303, 2331–2332, 1861, 2333, 2343–2344, 2337, 1492, 2337, 1492, 182, 2338–2340, 2310–2317, 2314, 2318–2319, 2310–2315, 2337, 1492, 2341, 1496–1497, 2322, 2337, 1492, 2341, 1496–1497, 2310–2317, 2314, 2318–2321
* `IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv` — 1896, 1851, 2303, 2331–2332, 1861, 2333, 2343–2344, 1883, 2336–2337, 1492, 2337, 1492, 182, 2338–2340, 2310–2317, 2314, 2318–2319, 2310–2315, 2337, 1492, 2341, 1496–1497, 2322, 2337, 1492, 2341, 1496–1497, 2310–2317, 2314, 2318–2321
* `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional` — 1896, 1851, 2303, 2331–2332, 1861, 2333, 2345–2346, 1883, 2336–2337, 1492, 2310–2315, 2324–2327, 2337, 1492, 2347, 1496–1497, 2322, 2324–2327, 2337, 1492, 2347, 1496–1497, 2310–2317, 2314, 2318–2321
* `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional` — 1896, 1851, 2303, 2331–2332, 1861, 2333, 2348–2349, 1883, 2336–2337, 1492, 2310–2315, 2324–2327, 2337, 1492, 2347, 1496–1497, 2322, 2324–2327, 2337, 1492, 2347, 1496–1497, 2310–2317, 2314, 2318–2321
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124` — 2350, 515, 2351, 2134–2135, 2352–2353, 1223, 2354–2356, 1424, 1395, 2357, 785, 2358–2363, 1357, 1460, 1356, 1425–1426, 2364–2369, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap` — 516, 2350, 515, 2351, 2134–2135, 2352–2353, 1223, 2354–2356, 1424, 1395, 2357, 785, 2358–2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 2374–2375, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123` — 1960, 2376–2422, 514, 2423–2444, 6, 540, 2445, 542, 1386, 2446–2451
* `IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` — 1960, 2452–2453, 2376–2405, 2454–2455, 2408–2422, 514, 2423–2439, 2456–2457, 2442–2444, 6, 540, 2445, 542, 1386, 2446–2451
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_implementations` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2217, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2217, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2217, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2371
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2217, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2217, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2217, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip` — 1850–1851, 516, 2480, 2350, 515, 2481–2482, 2134–2135, 2352–2353, 2355, 2463, 1223, 2483, 2356, 1424, 1395, 2357, 785, 2358–2360, 2484, 2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2470, 2485–2486, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479
* `IxCCAiur.IxVM.V7LeafMemo.Replayed.applied` — 504–505, 1223, 2487–2488, 2189, 515, 374, 2489–2492, 2153, 2493, 2155–2157, 2494–2497, 2156, 2498
* `IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff` — 504–505, 1223, 2487–2488, 2499
* `IxCCAiur.IxVM.V7LeafMemo.replayed_iff` — 504–505, 1223, 2487–2488, 2189, 374, 814, 1007, 2500–2501
* `IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo` — 504–505, 1223, 2189, 2502–2503, 1228, 2504, 1236–1237, 1239, 2015, 2505–2513, 2492, 2153, 2493, 2155–2157, 2494–2497, 2156, 2498
* `IxCCAiur.IxVM.V7VectorRun.run_of_lowered` — 504–505, 1223, 2189, 2502–2503, 1236–1237, 1239, 2510, 2506–2508, 2512–2513, 2110–2111, 2514, 2113, 2515–2531, 2492, 2153, 2493, 2155–2157, 2494–2497, 2156, 2498
* `IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain` — 1850–1851, 504–505, 1223, 2532, 2189, 2533, 1228, 2534–2535, 2015, 2505, 2536–2538, 1007, 2539, 813–814, 75, 815–816, 1005–1006, 936, 1008–1010, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545–2551
* `IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row` — 814, 1007, 374, 2552, 182, 2553
* `IxCCAiur.IxVM.V7VerifiedLeaf.compiled` — 504–505, 1223, 2189, 2532, 814, 1007, 374, 1896, 1851, 2533, 2552, 2554, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545
* `IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique` — 814, 1007, 2555–2557
* `IxCCAiur.IxVM.V7VerifiedWrap.compiled_leaf_wrap` — 1850–1851, 504–505, 1223, 2532, 2189, 2533, 1228, 2534–2535, 2015, 2505, 2536–2538, 1007, 2539, 1043–1044, 816, 1045, 1006, 936, 815, 1046–1049, 813, 2558–2559, 915, 914, 1041–1042, 1050, 2560, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545
* `IxCCAiur.IxVM.V7VerifiedWrap.unpack` — 2561–2562
* `IxVM.Refinement.Endpoint.circuitComposed` — none
* `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` — 1223, 2563–2565, 1220, 2566–2567, 1224, 2568–2585, 1255, 2586, 1257
* `IxVM.Refinement.Endpoint.circuitShardedComposed` — none
* `Refine.Aggr.ChildObserved.single` — 2587–2588, 826, 47, 2589–2592
* `Refine.Aggr.FixedActive.result` — 1551, 2593–2599, 826, 2600–2604
* `Refine.Aggr.FixedAllowed.entry_blob` — 2605–2620, 826, 2621–2645
* `Refine.Aggr.FixedBatch.body` — 1551, 2646–2648, 826–827, 2601, 2649–2654
* `Refine.Aggr.FixedBatch.calculations` — 1551, 2587, 2646, 826, 2600–2601, 2655–2656
* `Refine.Aggr.FixedBatch.canonical` — 2587, 2657, 2646, 2658–2661
* `Refine.Aggr.FixedBatch.canonical_size` — 2662, 2646, 2663
* `Refine.Aggr.FixedBatch.entry` — 1551, 2664, 2588, 2657, 826–827, 2601, 2649–2650, 2665–2667, 628, 2668–2669
* `Refine.Aggr.FixedBatch.extract` — 1551, 2587, 2670, 515, 2671, 2664, 2672, 2606, 2673–2674, 826–827, 2601, 2675–2679, 2666–2667, 628, 2680–2687
* `Refine.Aggr.FixedBatch.pinned` — 2587, 2657, 2646, 2593, 2658–2661, 2688–2691
* `Refine.Aggr.FixedBatch.tableDigest_eq` — 2587, 2593, 2692
* `Refine.Aggr.FixedBinding.bridge` — 1551, 2664, 2672, 2605–2606, 2673, 2588, 826, 2600–2601, 2693–2697, 2679
* `Refine.Aggr.FixedBinding.catalog` — 1551, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 2696, 2699, 2679
* `Refine.Aggr.FixedBinding.cross` — 1551, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 2696, 2700, 2679
* `Refine.Aggr.FixedBinding.discharge` — 1551, 2701, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 2696, 2702, 2679
* `Refine.Aggr.FixedBinding.dynamic` — 1551, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 2696, 2703, 2679
* `Refine.Aggr.FixedBinding.eval` — 1551, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 2696, 2704, 2679
* `Refine.Aggr.FixedBudget.extract` — 1551, 2587, 2593, 2670, 515, 2671, 2664, 2672, 2606, 2673–2674, 826–827, 2601, 2705–2706, 2688, 2690, 2676–2679, 2666–2667, 628, 2707, 2687
* `Refine.Aggr.FixedBudget.result` — 1551, 2587, 2593, 2646, 826, 2600, 2708, 2601, 2709–2710, 2706, 2688, 2711, 2653, 2712–2714
* `Refine.Aggr.FixedChallenge.transcript` — 2587, 2657, 2593, 2646, 1551, 2715, 2706, 2688, 2659, 2716, 2660, 2712, 2717–2720, 826, 2600, 2708, 2721–2729, 2713, 2730–2732
* `Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch` — 508–509, 513–514, 511–512, 2733–2738, 506, 2739–2742, 522, 2743–2749
* `Refine.Aggr.FixedChildBridge.of_leaf` — 2587, 2750–2752, 508–509, 2753, 2412, 2754–2758, 2687, 2759
* `Refine.Aggr.FixedChildBridge.of_recursive` — 2587, 506, 2750–2752, 508–509, 2760–2761, 2754, 522, 2762–2769
* `Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom` — 508–509, 513–514, 511–512, 2733–2738, 2761, 506, 2751–2752, 2741–2742, 2770–2773
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain` — 1030, 2657, 2662, 2774–2777
* `Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23` — 1030, 2657, 2662, 2774–2776, 2778
* `Refine.Aggr.FixedClaims.leaf` — 826, 1066, 2779, 827, 2601, 2780, 2588, 2781, 1551, 515, 2657, 2674, 2782–2787, 2677, 2788–2796
* `Refine.Aggr.FixedClaims.recursive` — 826, 1066, 2779, 827, 2601, 2780, 2588, 2781, 1551, 2750–2751, 2664, 2672, 2797, 2671, 2798–2799, 2674, 2800–2801, 2782–2783, 2802–2805, 2784–2785, 2806–2807, 2786, 2650, 2787, 2808–2813, 2793, 2814–2821, 2686, 2822–2823
* `Refine.Aggr.FixedComp.result` — 1551, 2824–2825, 826–827, 2601, 2826–2847, 2588, 2848–2851
* `Refine.Aggr.FixedDispatch.leaf` — 1551, 2664, 2671, 826–827, 2601, 515, 2672, 2606, 2673–2674, 2852–2853, 2787, 2677–2678, 2854, 2666–2667, 628
* `Refine.Aggr.FixedDispatch.recursive` — 1551, 2750–2751, 2664, 2672, 2671, 2674, 826–827, 2601, 2852, 2650, 2787, 2808–2810, 2855–2857, 2686, 2822–2823
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858, 2752, 2601, 2859–2860
* `Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade` — 1551, 2587, 506, 2750–2752, 2601, 508–509, 2760, 2753, 2761, 2412, 2754, 522, 2755, 2762, 2756, 2763–2764, 2757, 2765–2766, 2861–2862, 2687, 2759, 2768–2769
* `Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement` — 1551, 2752, 2601, 2863–2867
* `Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body` — none
* `Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858, 2752, 2868, 2859, 2869–2871
* `Refine.Aggr.FixedEntry.result` — 1551, 2673, 2698, 2588, 826, 2600–2601, 2872–2873
* `Refine.Aggr.FixedEval.result` — 1551, 106, 2874, 2831, 2875–2877, 92, 2878, 2588, 826–827, 2601, 2879–2882
* `Refine.Aggr.FixedExecution.calls` — 1551, 2587, 2657, 2593, 2646, 2601, 2883, 2706, 2688, 2884, 2712, 2679, 2885–2886
* `Refine.Aggr.FixedExecution.extract` — 1551, 2587, 2593, 2670, 515, 2671, 2664, 2672, 2606, 2673–2674, 826–827, 2601, 2883, 2706, 2688, 2690, 2676–2679, 2666–2667, 628, 2887–2888, 2687
* `Refine.Aggr.FixedFingerprint.result` — 1551, 2874, 2831, 2875, 73, 106, 47, 2889–2893, 2588, 826, 2600–2601, 2894–2897, 2881, 2898–2901
* `Refine.Aggr.FixedInputs.pull` — 1551, 2593, 106, 337, 826, 2600, 2674, 2601, 2902–2906
* `Refine.Aggr.FixedKeyDigest.eq_of_obs` — 1551, 826–827, 2727, 2781, 2588, 2907–2911
* `Refine.Aggr.FixedLimbs.result` — 1551, 2912, 826, 2600, 2674, 2601, 2913–2914
* `Refine.Aggr.FixedLoader.load_sys_one` — 2664, 2672, 2588, 826–827, 2601, 2915–2917, 2854
* `Refine.Aggr.FixedLogup.result` — 1551, 106, 73, 47, 2918–2919, 2874, 2831, 2836, 2920–2921, 2890, 826, 2838–2847, 2922, 2877, 2923, 2848, 2924–2929, 270, 1834, 2930–2936, 2588, 827, 2601, 2937–2944
* `Refine.Aggr.FixedLookup.lookup` — 1551, 2593, 106, 337, 826, 2600, 2674, 2601, 2945, 2904–2905, 2946
* `Refine.Aggr.FixedMaps.circuit` — 1551, 826, 2600, 2674, 2601, 337, 2593, 2947–2949
* `Refine.Aggr.FixedMeta.read` — 1551, 2593–2594, 337, 2826, 826, 2600–2601, 2674, 2950–2962, 2949, 2963–2973
* `Refine.Aggr.FixedNode.circuit` — 1551, 2593–2594, 337, 2826, 826, 2600, 2674, 2601, 2974, 2962, 2949
* `Refine.Aggr.FixedNode.reads` — 1551, 2593, 106, 2874, 2975–2976, 337, 826, 2600, 2674, 2601, 2977–2978
* `Refine.Aggr.FixedOodLoop.result` — 1551, 2593, 2979–2991, 2834, 2832–2833, 2836, 2992–2993, 2840, 2846, 2994–3003, 2588, 826–827, 2727, 3004–3020
* `Refine.Aggr.FixedPair.pair` — 1551, 3021–3022, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 3023–3024, 2679
* `Refine.Aggr.FixedPair.structural` — 1551, 3021–3022, 2664, 2672, 2605–2606, 2673, 2698, 2588, 826, 2600–2601, 3023, 3025, 2679
* `Refine.Aggr.FixedPair.wrap` — 1551, 2701, 2664, 2672, 2605–2606, 2673, 2588, 826, 2600–2601, 3026, 3023, 3027, 2867, 3028–3030
* `Refine.Aggr.FixedParent.child` — 1551, 2587, 2593, 2750–2751, 2664, 2672, 2671, 2674, 826, 2600–2601, 3031, 2706, 2688, 2690, 3032, 2808, 3033–3037, 2679, 2885
* `Refine.Aggr.FixedParent.covered_miss_le` — 1200, 3038, 26, 3039
* `Refine.Aggr.FixedParent.extract` — 1551, 2587, 2593, 2751–2752, 826, 2600–2601, 2588, 3040, 3031, 2706, 2688, 2690, 3035, 3041–3042, 2679, 2885, 3043–3046
* `Refine.Aggr.FixedParent.of_replay` — 1551, 2587, 2593, 2751–2752, 826, 2600, 2588, 2601, 3047–3048, 3043–3046
* `Refine.Aggr.FixedPinLoop.result` — 1551, 2594–2595, 3049–3050, 2708, 3051, 2588, 826, 2600–2601, 3052–3057
* `Refine.Aggr.FixedPinRows.result` — 1551, 2593–2595, 3058, 2596, 3059, 2597, 2722, 826, 2600–2601, 3060–3063
* `Refine.Aggr.FixedPolicy.extract` — 1551, 2587, 2593, 2670, 515, 2671, 2664, 2672, 2606, 2673–2674, 826–827, 2601, 3064, 2706, 2688, 2690, 2676–2679, 2666–2667, 628, 2681, 3065, 2687
* `Refine.Aggr.FixedPolicy.tableFacts` — 1551, 2593, 2601, 2646, 826, 2600, 2587, 3066, 2650, 2658, 2688, 3067, 2655
* `Refine.Aggr.FixedPolicy.widths` — 1551, 2593, 2601, 2646, 826, 2600, 3068, 2653, 2655
* `Refine.Aggr.FixedPrep.merkle` — 1551, 826, 2600, 2781, 2601, 3069–3071
* `Refine.Aggr.FixedPrep.result` — 1551, 826, 2600, 2781, 2601, 3069–3071
* `Refine.Aggr.FixedRangeEntry.child` — 1551, 2750–2751, 826, 2600, 2588, 2601, 2664, 2672, 2671, 3072, 2808–2810, 3073, 2856–2857, 2686, 2822–2823
* `Refine.Aggr.FixedRangeEntry.join` — 1551, 2750–2751, 826, 2600, 2588, 2698, 2601, 2664, 2672, 3072, 2808–2810, 3074, 2856–2857, 2686, 2822–2823, 2686, 2822–2823
* `Refine.Aggr.FixedRangeEntry.leaf` — 1551, 826, 2600, 2588, 2698, 2601, 3075, 2908, 2664, 2672, 3072, 3076–3078, 2856
* `Refine.Aggr.FixedRangeEntry.output` — 1551, 826, 2600, 2588, 2698, 2601, 3072, 3079, 2679
* `Refine.Aggr.FixedRangeEntry.root` — 1551, 2750–2751, 826, 2600, 2588, 2698, 2601, 2908, 2664, 2672, 3072, 3076, 3032, 2808–2810, 3080, 2856–2857, 2686, 2822–2823
* `Refine.Aggr.FixedRangeExecution.covered_miss_le` — 1200, 3038, 26, 3039
* `Refine.Aggr.FixedRangeExecution.extract` — 1551, 2587, 2593, 2751–2752, 826, 2600, 2588, 2601, 3081, 3047, 2885, 3043–3046
* `Refine.Aggr.FixedRangeExecution.of_replay` — 1551, 2587, 2593, 2751–2752, 826, 2600, 2588, 2601, 3081, 3047–3048, 3043–3046
* `Refine.Aggr.FixedRangeLeaf.verify` — 1551, 2587, 2593, 2601, 2600, 3082–3084, 2783, 3085, 2708, 2721, 3051, 2723–2726, 3086–3087, 2706, 2688, 3088–3095, 2679, 2885, 3096–3098
* `Refine.Aggr.FixedRangeTree.join` — 2587, 2593, 2750–2752, 3099–3107
* `Refine.Aggr.FixedRangeTree.leaf` — 2587, 2593, 2750–2752, 3108
* `Refine.Aggr.FixedRangeTree.reconstruct` — 2587, 2593, 2750–2751, 3082, 3109–3118, 3096–3097
* `Refine.Aggr.FixedRangeTree.result` — 2587, 2593, 2750–2752, 2706, 2688, 2659, 2690, 3119–3123
* `Refine.Aggr.FixedRecursive.extract_lenient` — 1551, 2664, 2672, 2797, 2671, 2588, 2915, 826, 2800, 827, 2804–2805, 3124, 2650, 2916, 2811, 3125, 2819–2820, 3126–3127
* `Refine.Aggr.FixedRecursive.extract_pinned` — 1551, 2664, 2672, 2797, 2671, 2588, 2915, 826, 2800, 827, 2804–2805, 3124, 2650, 2916, 2811, 3125, 2819–2821, 3126–3127, 2823, 2686, 2822
* `Refine.Aggr.FixedRecursive.result` — 1551, 2664, 2672, 2797, 2671, 2588, 826, 2800, 827, 2804–2805, 3124, 2750–2751, 2650, 2808, 2811, 3125, 2819–2821, 3126–3130, 2686, 2822–2823
* `Refine.Aggr.FixedRomPull.result` — 1551, 2593, 106, 337, 826, 2600, 2674, 2601, 3131–3136
* `Refine.Aggr.FixedRoots.facts` — 1551, 2593, 337, 2594, 2826–2827, 3137, 2962, 3138
* `Refine.Aggr.FixedRoots.result` — 1551, 106, 73, 47, 2874, 3139, 2831, 2875, 2929, 2836, 2994, 3002, 2588, 826, 2600–2601, 3140–3141, 2923, 3142–3145, 2881, 3146
* `Refine.Aggr.FixedSamples.bound` — 2601, 3147–3150, 2588, 826–827, 3151–3154
* `Refine.Aggr.FixedSamples.covered_failure_le` — 1200, 3038, 26, 3039
* `Refine.Aggr.FixedSamples.failure` — 2601, 3155, 628, 3156, 628, 3157
* `Refine.Aggr.FixedSamples.twoRejected` — 2741, 2601, 3158, 3155
* `Refine.Aggr.FixedShard.result` — 47, 1551, 2593, 2979, 3159–3162, 2832–2833, 3163, 3059, 2708, 3164–3168, 2722, 2588, 826–827, 2601, 3169–3189
* `Refine.Aggr.FixedShardLoop.shards` — 1551, 2587, 2657, 2646, 2601, 3190, 2884, 2886, 826, 2600, 2708, 3051, 2722, 2726, 2723–2725, 3191, 2674, 2727, 3192–3201
* `Refine.Aggr.FixedSplit.result` — 1551, 2593–2594, 3202, 2983, 2595, 3059, 826, 2600, 2598–2599, 3051, 3167, 2721, 2601, 3203–3209
* `Refine.Aggr.FixedTraversal.checkStaticPolicy_spec` — 1551, 2587, 506, 2593, 2761, 2412, 2858, 3210
* `Refine.Aggr.FixedTraversal.extract_range` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858–2859, 3211, 961, 3212, 2752, 3213–3219
* `Refine.Aggr.FixedTraversal.extract_tree` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858–2859, 3211, 961, 3212, 2752, 3220, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227
* `Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3228–3230
* `Refine.Aggr.FixedTraversal.not_treeClosed_missing` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3231
* `Refine.Aggr.FixedTraversal.not_treeClosed_zero` — 1551, 2587, 2593, 2761, 3232–3236
* `Refine.Aggr.FixedTraversal.rangeClosed_of_obs` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3228, 3237–3247
* `Refine.Aggr.FixedTraversal.rangeRoot_collapse` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858–2859, 3211, 961, 2752, 3248–3249, 3214–3215, 2687, 3250, 3216–3219
* `Refine.Aggr.FixedTraversal.treeClosed_of_obs` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3228, 3237–3239, 3251–3253
* `Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode` — 2587, 508–509, 2412, 2752, 2742, 2747
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858–2859, 3211, 961, 3212, 3082, 3254–3255
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3228, 3237, 3256–3257
* `Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3228, 3237, 3258
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode` — 506, 508–509, 2761, 2751–2752, 2742, 3259
* `Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor` — 506, 508–509, 2761, 2412, 3260, 2751–2752, 2742, 3261
* `Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape` — 1551, 2587, 506, 2593, 2761, 2858, 3211, 961, 3212, 2752, 3228, 3237, 3262
* `Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision` — 1551, 2587, 506, 2593, 508–509, 2760, 2753, 2761, 2412, 2858–2859, 3211, 961, 3263–3265
* `Refine.Aggr.FixedVerifiedNode.extract` — 3266, 2587, 2593, 515, 508–509, 513–514, 511–512, 2733–2738, 2741, 506, 3212, 3267–3270, 3081, 3031, 2706, 2688, 2690, 3271, 2492, 2153, 2493, 2155–2157, 3272–3274, 1257, 3275–3276, 3043–3046
* `Refine.Aggr.FixedVerifier.acceptance` — 1551, 2587, 2657, 2593, 2646, 2601, 826, 2600, 2883, 2706, 2688, 2690, 2884, 2712, 2679, 2655, 3277, 2885–2886, 2687
* `Refine.Aggr.FixedVerifier.extract` — 1551, 2587, 2593, 2670, 515, 2671, 2664, 2672, 2606, 2673–2674, 826–827, 2601, 3031, 2706, 2688, 2690, 2676–2679, 2666–2667, 628, 2887, 2687
* `Refine.Aggr.FixedVerifier.gates` — 1551, 2587, 2593, 2670, 515, 2671, 2664, 2672, 2606, 2673–2674, 826–827, 2601, 3031, 2706, 2688, 2690, 2676–2679, 2857, 3278, 1396, 3279–3281, 2687, 3282
* `Refine.Aggr.FixedVerifier.ood` — 1551, 2593, 2979, 3283, 2983–2991, 2834, 2832–2833, 2836, 2992–2993, 2840, 2846, 2994–3003, 2588, 826–827, 2727, 3004–3020
* `Refine.Aggr.FixedVerifier.output` — 2587, 2657, 2646, 515, 3124, 2674, 2884, 3284–3287
* `Refine.Aggr.FixedVerifier.shards` — 1551, 2587, 2657, 2593, 2646, 2601, 826, 2600, 3288–3289, 2706, 2688, 2884, 2712, 2679, 2885, 2655, 3290, 3159, 337, 3161, 3059, 2708, 3051, 3165, 3168, 3166–3167, 2722, 2588, 826, 2600, 2727, 3291, 3192, 3292–3302, 3062, 3303
* `Refine.Aggr.FixedWeights.weights` — 1551, 2593, 2601, 826–827, 2674, 3304–3308
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3316–3317, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3316–3317, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3316–3317, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap` — 1974, 1850–1851, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3318–3319, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3316–3317, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479, 2450–2451
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3316–3317, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479, 2450–2451
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3316–3317, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479, 2450–2451
* `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap` — 1974, 1850–1851, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1425–1426, 2364–2367, 3318–3319, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479, 2450–2451
* `Refine.EndToEnd.CompiledIxVM128.verifiedFields16_of_checkLinked` — 1974, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2418, 3321–3323
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks` — 508–509, 2761, 2412, 3212, 2751, 3324, 961, 504–505, 2754, 3325–3333
* `Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations` — 508–509, 2761, 2412, 3212, 3334, 961, 504–505, 3335–3337, 3328–3333
* `Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits` — 508–509, 2761, 2412, 3338, 3212, 3334, 961, 504–505, 3339–3340, 3337, 3341
* `Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier` — 508–509, 2761, 2412, 3212, 2741, 961, 3342–3348, 2754, 3349, 3325, 3350–3354, 3351–3353, 3355, 3329–3333, 3329–3333
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374–3386, 535–538, 3387, 3394, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` — 1974, 1960, 1189, 855, 3395, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374–3378, 3381, 3396, 3382–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3381, 3396, 3382–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3395, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374–3378, 3381, 3396, 3382–3386, 535–538, 3387, 3394, 540–552, 549–551, 3389, 3381, 3396, 3382–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 3375–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict` — 1974, 1960, 3405–3411, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 3375–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3375–3386, 535–538, 3387, 3394, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict` — 1974, 1960, 3405–3411, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 3375–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict` — 1974, 1850–1851, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` — 1974, 1850–1851, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374–3386, 535–538, 3387, 3394, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374–3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374–3386, 535–538, 3387, 3394, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 3386, 535–538, 3387–3388, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 510, 506, 508, 511, 513, 522–524, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374, 532–538, 3412, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3397, 528–531, 528–530, 3374, 532–538, 3418, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` — 1974, 1960, 1202, 1189, 855, 3419, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374, 532–538, 3418, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1202, 1189, 855, 528–531, 528–530, 3374, 532–538, 3418, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3420, 1190, 3421, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374, 532–538, 3418, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3420, 528–531, 528–530, 3374, 532–538, 3418, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1974, 1960, 3405–3411, 510, 506, 508, 511, 513, 522–524, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374, 532–538, 3412, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 3405–3411, 528–531, 528–530, 3374, 532–538, 3418, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 506, 508, 511, 513, 522–524, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374, 557, 533–538, 3422, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3397, 528–531, 528–530, 3374, 557, 533–538, 3423, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` — 1974, 1960, 1202, 1189, 855, 3419, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374, 557, 533–538, 3423, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1202, 1189, 855, 528–531, 528–530, 3374, 557, 533–538, 3423, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3420, 1190, 3421, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374, 557, 533–538, 3423, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3420, 528–531, 528–530, 3374, 557, 533–538, 3423, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict` — 1974, 1960, 3405–3411, 506, 508, 511, 513, 522–524, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374, 557, 533–538, 3422, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 3405–3411, 528–531, 528–530, 3374, 557, 533–538, 3423, 540–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family` — 3212, 3424, 2751, 2774, 3425–3431
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec` — 515, 3212, 3432
* `Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified` — 515, 3212, 508–509, 513–514, 511–512, 2733–2738, 2741, 506, 3267–3269, 3433
* `Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution` — 515, 3212, 504–505, 2751–2752, 3434–3439
* `Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified` — 515, 3212, 508–509, 513–514, 511–512, 2733–2738, 2741, 506, 504–505, 3267–3269, 3440–3442, 3433, 3443–3445, 3439
* `Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed` — 515, 508–509, 513–514, 511–512, 2733–2736, 506, 504–505, 3446–3447, 3267–3269, 3440–3442, 3448–3449, 3449–3451, 3443–3445, 3439, 3452–3453, 548, 3454–3455, 3329–3333
* `Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff` — 2751–2752, 3434
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract` — 508–509, 2761, 2412, 2751–2752, 504–505, 3456, 2741, 3457, 961, 3458–3461, 3329–3333
* `Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip` — 508, 2761, 504–505, 3462, 516, 2412, 509, 514, 512, 3463, 2054, 1264, 3464–3471, 951, 3472, 26, 3473–3477, 458, 549–551, 3389, 549–550, 553–554
* `Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff` — 504–505, 515, 3212, 2751–2752, 3434
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction` — 504–505, 515, 3212, 3478, 508–509, 3479–3485, 2741, 3486–3488
* `Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction` — 504–505, 515, 3212, 3478, 508–509, 3479, 3486–3487
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 1189, 855, 3420, 1190, 3421, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 1202, 1189, 855, 3419, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3420, 1190, 3421, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1202, 1189, 855, 3419, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 6
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3420, 1190, 3421, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 6, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 532–538, 3523, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1202, 1189, 855, 3419, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 6, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 557, 533–538, 3531, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3532, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 6, 3533–3537
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3532, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 6, 3533–3537
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3532, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 3538–3539, 3533–3537, 3540–3541, 532–538, 3523, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3532, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3538–3539, 3533–3537, 3540–3541, 557, 533–538, 3531, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le` — 2054, 951, 574, 3464, 3550–3552, 3472, 26, 3473, 3553
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le` — 1200, 3038, 26, 3039
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le` — 1200, 3038, 26, 3039
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le` — 1200, 3038, 26, 3039
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision` — 2741, 3110, 3554–3555
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_aggr_vset_of_treeClosed` — 1551, 2587, 506, 2593, 508–509, 514, 2760, 2753, 2761, 2412, 2858, 3462, 2859, 516, 512, 3463, 3211, 961, 3212, 2752, 3220, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.fixed_outer_aggr_of_known_target` — 1551, 2587, 506, 2593, 508–509, 514, 2760, 2753, 2761, 2412, 2858, 3462, 2859, 516, 512, 3463, 3343, 3347, 3558, 2657, 3559–3561, 3211, 961, 2752, 3562, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf` — 2587, 508–509, 514, 2412, 3462, 516, 512, 3463, 3563–3567
* `Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed` — 1551, 2587, 506, 2593, 508–509, 513–514, 511–512, 2733–2736, 2760, 2753, 2761, 2412, 2858, 3446–3447, 2859, 523–524, 3568, 3448–3449, 3569, 3449, 3570–3574, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted` — 1551, 2587, 506, 2593, 508–509, 514, 2760, 2753, 2761, 2412, 2858, 3462, 2859, 516, 512, 3463, 3211, 961, 3212, 2752, 3220, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted` — 1551, 2587, 506, 2593, 508–509, 514, 2760, 2753, 2761, 2412, 2858, 3462, 2859, 516, 512, 3463, 3343, 3347, 3558, 2657, 3559–3561, 3211, 961, 2752, 3562, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported` — 2587, 2657, 2662, 515, 3278, 1396, 3279–3280, 2658, 3575, 3284, 3281–3282
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3614–3619, 3496–3497, 3620–3621, 3508–3514, 3622–3624, 1189, 855, 3397, 1190, 3625–3656
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3614–3619, 3622, 1189, 855, 3397, 1190, 3625–3655, 3657
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3614–3619, 3622, 1202, 1189, 855, 3419, 3626–3655, 3658
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3614–3619, 3622, 1189, 855, 3420, 1190, 3659, 3626–3655, 3660
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3614–3619, 3622, 3626–3643, 3661, 3644, 3662, 3646–3652, 3663, 3654–3655, 3664–3665
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3615, 3618, 3666–3669, 3508–3509, 3670, 3511–3513, 3671–3674, 3626–3630, 3675, 3632–3634, 3676–3678, 3638–3639, 3641, 3679–3681, 3649, 3682–3685
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3616, 3615, 3619, 3618, 3666–3669, 3508–3509, 3670, 3511–3513, 3671–3674, 1189, 855, 3397, 1190, 3625–3630, 3686, 3632–3634, 3687–3689, 3638–3639, 3642, 3641, 3679, 3690–3692, 3650, 3649, 3682, 3693–3696
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3616, 3615, 3619, 3618, 3666–3669, 3508–3509, 3670, 3511–3513, 3671–3674, 1202, 1189, 855, 3419, 3626–3630, 3686, 3632–3634, 3687–3689, 3638–3639, 3642, 3641, 3679, 3690–3692, 3650, 3649, 3682, 3693–3695, 3697
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3616, 3615, 3619, 3618, 3666–3669, 3508–3509, 3670, 3511–3513, 3671–3674, 1189, 855, 3420, 1190, 3659, 3626–3630, 3686, 3632–3634, 3687–3689, 3638–3639, 3642, 3641, 3679, 3690–3692, 3650, 3649, 3682, 3693–3695, 3698
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3616, 3615, 3619, 3618, 3496–3497, 3620–3621, 3508–3514, 3622–3624, 3626–3630, 3686, 3632–3634, 3699–3701, 3638–3639, 3642, 3641, 3643, 3661, 3702–3704, 3650, 3649, 3651, 3705–3709
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 2453, 3576–3593, 3710–3711, 3596–3602, 3712–3713, 2417, 2420, 3714, 2418, 3715, 2421–2422, 514, 2423–2427, 3716–3717, 2431–2433, 2435–2436, 3718–3722, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3616, 3615, 3619, 3618, 3496–3497, 3620–3621, 3508–3514, 3622–3624, 3626–3630, 3686, 3632–3634, 3699–3701, 3638–3639, 3642, 3641, 3643, 3661, 3702–3704, 3650, 3649, 3651, 3705–3709
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3615, 3618, 3626–3630, 3723, 3632–3634, 3724–3726, 3638–3639, 3641, 3661, 3727, 3649, 3728–3730
* `Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3615, 3618, 3496–3497, 3620–3621, 3508–3514, 3622–3624, 3626–3630, 3731, 3632–3634, 3732–3734, 3638–3639, 3643, 3641, 3735–3736, 3651, 3649, 3737–3740
* `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — 1974, 1850–1851, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2353, 2355, 2463, 1223, 2464, 2356, 1424, 1395, 2357, 785, 2358–2360, 3741, 2467, 1357, 1460, 1356, 3742, 2364, 2468–2470, 3743–3744, 6, 540, 1379, 542, 1387, 2371
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target` — 3342–3343, 508–509, 2761, 2412, 3344–3347, 961, 2741, 3745–3747, 2657, 3560, 3748–3749, 3329–3333, 3329–3333
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted` — 508–509, 2761, 2412, 2751–2752, 3434, 3750–3751
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch` — 504–505, 508, 513, 511, 2761, 3752, 3441–3442, 3212, 3753–3755
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip` — 3462, 1370, 1455–1456, 3494, 1458, 3495–3504, 504–505, 508, 2761, 516, 2412, 509, 514, 512, 3756–3759, 538, 3760, 540, 1379, 542, 3543, 1387, 3761, 1389, 3762, 548–549, 3763, 551, 3764, 549, 3763, 553–554, 3764, 549, 3763, 3765
* `Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip` — 3462, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 504–505, 508, 2761, 516, 2412, 509, 514, 512, 3756–3759, 538, 3760, 540, 1379, 542, 1387, 1389, 3762, 548–549, 3763, 551, 3764, 549, 3763, 553–554, 3764, 549, 3763, 3765
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1402, 3774, 1404–1405, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 3386, 535–538, 3775, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555, 1384, 528, 1385, 540, 1379, 542, 1386–1389, 3386, 535–538, 3775, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526, 3777–3778, 3529–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1402, 3779, 1404, 3780–3782, 1405, 3783–3786, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1402, 3774, 1404, 3780–3782, 1405, 3783–3785, 3787, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3788–3789, 3407–3409, 3790, 3411, 3791–3804, 855, 1370, 1455–1456, 3494, 1458, 3495–3504, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3375–3379, 3805, 3381–3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379, 3805, 3381–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 1370, 1455–1456, 3494, 1458, 3495–3504, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 1455–1456, 3494, 1458, 3495–3504, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3397, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 1455–1456, 3494, 1458, 3495–3504, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 1455–1456, 3494, 1458, 3495–3504, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 3405–3411, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 1370, 1455–1456, 3494, 1458, 3495–3504, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 557, 533–538, 3423, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 1455–1456, 3494, 1458, 3495–3504, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3397, 557, 533–538, 3423, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 1455–1456, 3494, 1458, 3495–3504, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 557, 533–538, 3423, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 1455–1456, 3494, 1458, 3495–3504, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 3405–3411, 557, 533–538, 3423, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict` — 1974, 1960, 1189, 855, 1370, 1455–1456, 3494, 1458, 3495–3504, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374–3386, 535–538, 3387–3388, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 1455–1456, 3494, 1458, 3495–3504, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374–3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3375–3386, 535–538, 3387, 3394, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 532–538, 3418, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 532–538, 3418, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 557, 533–538, 3423, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 557, 533–538, 3423, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 532–538, 3418, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3397, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 532–538, 3418, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 3392–3393, 6, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 532–538, 3418, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 3405–3411, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 532–538, 3418, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 557, 533–538, 3423, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1189, 855, 3397, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 557, 533–538, 3423, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 557, 533–538, 3423, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip` — 1974, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 3405–3411, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389, 557, 533–538, 3423, 540, 3524, 542, 3525–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict` — 1974, 1960, 1189, 855, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3373, 6, 528–531, 528–530, 3374–3386, 535–538, 3387–3388, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 528–531, 528–530, 3374–3386, 535–538, 3387, 3394, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 1455–1458, 3505, 3495–3497, 3507–3514, 3806, 3500, 3807–3809, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 1455–1458, 3505, 3495–3497, 3507, 3810, 3806, 3500, 3807–3809, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3279, 3811, 1370, 1455–1456, 3812, 1458, 3505, 3495–3497, 3621, 3508–3514, 3806, 3500, 3813, 3808–3809, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 3505, 1371–1373, 3495–3497, 3621, 3814–3816, 3806, 3500, 3817, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507, 3810, 3515–3517, 3500, 3518–3519, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 3505, 1371–1372, 3506, 3496–3497, 3621, 3508–3514, 3521, 3516–3517, 3500, 3518–3519, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 1370, 3505, 1371–1372, 3506, 3496–3497, 3621, 3814, 3521, 3516–3517, 3500, 3518–3519, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3386, 535–538, 3387, 3394, 540, 3524, 542, 3525–3530, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 1455–1456, 3494, 1458, 3495–3504, 1189, 855, 3397, 1190, 3398, 510, 518, 3818
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 1455–1456, 3494, 1458, 3495–3504, 3819–3825, 510, 518, 3818
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1974, 1960, 1370, 1455–1456, 3494, 1458, 3495–3504, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 509, 514, 3366–3368, 527, 3370, 3392–3393, 510, 3826, 3818
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 1455–1456, 3494, 1458, 3495–3504, 1189, 855, 3397, 1190, 3398, 3827
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 1455–1456, 3494, 1458, 3495–3504, 3819–3825, 3827
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1974, 1960, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 509, 514, 3366–3368, 527, 3370, 3392–3393, 510, 3826, 3818
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e` — 1974, 1960, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 508, 3827, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 509, 514, 3366–3368, 527, 3370, 3392–3393
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 1189, 855, 3397, 1190, 3398, 510, 518, 3818, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 3819–3825, 510, 518, 3818, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 1189, 855, 3397, 1190, 3398, 3827, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1370, 3505, 1371–1372, 3506, 3496–3497, 3520, 3499, 3521, 3516–3517, 3500, 3518–3519, 3819–3825, 3827, 1376–1381, 549, 3522, 1393, 1384, 528, 1385, 540, 1379, 542, 1387, 1389
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1189, 855, 3397, 1190, 3398, 510, 518, 3818, 3828–3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1189, 855, 3420, 1190, 3421, 510, 518, 3818, 3828–3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 3819–3825, 510, 518, 3818, 3828–3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 1189, 855, 3397, 1190, 3398, 3827–3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 3819–3825, 3827–3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 509, 514, 3366–3368, 527, 3370, 3392–3393, 510, 3826, 3818, 3831–3832, 3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 509, 514, 3366–3368, 527, 3370, 3392–3393, 1189, 855, 3420, 1190, 3421, 510, 3826, 3818, 3833–3835, 3830
* `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1974, 1960, 508, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 509, 514, 3366–3368, 527, 3370, 3392–3393, 3819–3825, 510, 3826, 3818, 3833–3835, 3830
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 1189, 855, 3397, 1190, 3625–3630, 3836, 3632–3634, 3837, 3700, 3838, 3638–3642, 3839–3841, 3648–3650, 3842–3845
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 1202, 1189, 855, 3419, 3626–3630, 3836, 3632–3634, 3837, 3700, 3838, 3638–3642, 3839–3841, 3648–3650, 3842–3844, 3846
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 1189, 855, 3420, 1190, 3847, 3626–3630, 3836, 3632–3634, 3837, 3700, 3838, 3638–3642, 3839–3841, 3648–3650, 3842–3844, 3848
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3614–3615, 3620, 3617–3618, 3495–3498, 3849–3850, 3623–3624, 3626–3630, 3851, 3632–3634, 3852, 3700, 3853, 3638–3641, 3643, 3854–3856, 3648–3649, 3651, 3857–3860
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3614–3615, 3620, 3617–3618, 3496–3497, 3621, 3508–3514, 3622–3624, 3626–3630, 3851, 3632–3634, 3852, 3700, 3853, 3638–3641, 3643, 3854–3856, 3648–3649, 3651, 3857–3859, 3861
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3616, 3615, 3619, 3618, 3622, 1189, 855, 3397, 1190, 3625–3630, 3686, 3632–3634, 3699–3701, 3638–3639, 3642, 3641, 3643, 3702, 3862, 3704, 3650, 3649, 3651, 3705, 3863, 3707, 3864
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 2453, 3576–3593, 3710–3711, 3596–3602, 3712–3713, 2417, 2420, 3714, 2418, 3715, 2421–2422, 514, 2423–2427, 3716–3717, 2431–2433, 2435–2436, 3718–3722, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3616, 3615, 3619, 3618, 3622, 1189, 855, 3397, 1190, 3625–3630, 3686, 3632–3634, 3699–3701, 3638–3639, 3642, 3641, 3643, 3702, 3862, 3704, 3650, 3649, 3651, 3705, 3863, 3707, 3864
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3616, 3615, 3619, 3618, 3622, 1202, 1189, 855, 3419, 3626–3630, 3686, 3632–3634, 3699–3701, 3638–3639, 3642, 3641, 3643, 3702, 3862, 3704, 3650, 3649, 3651, 3705, 3863, 3707, 3865
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3356–3357, 508, 513, 511, 2761, 3358–3360, 3610–3613, 3496–3497, 3620–3621, 3508–3514, 3623–3624, 3616, 3615, 3619, 3618, 3622, 1189, 855, 3420, 1190, 3847, 3626–3630, 3686, 3632–3634, 3699–3701, 3638–3639, 3642, 3641, 3643, 3702, 3862, 3704, 3650, 3649, 3651, 3705, 3863, 3707, 3866
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3496–3497, 3620, 3507–3514, 3867, 3623–3624, 3615, 3618, 3626–3630, 3731, 3632–3634, 3732–3734, 3638–3639, 3643, 3641, 3735, 3868, 3651, 3649, 3737, 3869–3870
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3496–3497, 3620–3621, 3508–3514, 3622–3624, 3615, 3618, 3626–3630, 3731, 3632–3634, 3732–3734, 3638–3639, 3643, 3641, 3735, 3868, 3651, 3649, 3737, 3869, 3871
* `Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3496–3497, 3620–3621, 3508–3514, 3622–3624, 3615, 3618, 3626–3630, 3731, 3632–3634, 3732–3734, 3638–3639, 3643, 3641, 3735–3736, 3651, 3649, 3737–3739, 3872
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict` — 1974, 1960, 2376–2399, 2401–2407, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2439, 3873–3874, 3626–3630, 3875, 3632–3634, 3876, 3733, 3877, 3638–3641, 3878–3879, 3648–3649, 3880–3883
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1974, 1960, 2376–2388, 3614, 2389–2399, 2401–2405, 3617, 2406–2407, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 3615, 2423–2427, 3606–3607, 2430–2433, 2435–2439, 3618, 3873–3874, 3626–3630, 3875, 3632–3634, 3876, 3733, 3877, 3638–3641, 3884–3885, 3648–3649, 3880–3882, 3886
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict` — 1974, 1960, 2376–2399, 2401–2407, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2439, 3873–3874, 3626–3630, 3875, 3632–3634, 3876, 3733, 3877, 3638–3641, 3878–3879, 3648–3649, 3880–3882, 3887
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict` — 1974, 1960, 2376–2388, 3614, 2389–2399, 2401–2405, 3617, 2406–2407, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 3615, 2423–2427, 3606–3607, 2430–2433, 2435–2439, 3618, 3873–3874, 3626–3630, 3875, 3632–3634, 3876, 3733, 3877, 3638–3641, 3884–3885, 3648–3649, 3880–3882, 3888
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict` — 1974, 1960, 2376–2399, 2401–2407, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2439, 3873–3874, 3626–3630, 3875, 3632–3634, 3876, 3733, 3877, 3638–3641, 3878, 3889, 3648–3649, 3880, 3890–3891
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict` — 1974, 1960, 2376–2388, 3614, 2389–2399, 2401–2405, 3617, 2406–2407, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 3615, 2423–2427, 3606–3607, 2430–2433, 2435–2439, 3618, 3873–3874, 3626–3630, 3875, 3632–3634, 3876, 3733, 3877, 3638–3641, 3884, 3892, 3648–3649, 3880, 3890, 3893
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1426, 2364–2367, 3316–3317, 3626–3630, 3894, 3632–3634, 3895, 3725, 3896, 3638–3639, 3897–3901
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict` — 1974, 1850–1851, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 3902, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1426, 2364–2367, 1347, 3316–3317, 3626–3630, 3894, 3632–3634, 3895, 3725, 3896, 3638–3639, 3897, 3903, 3899–3900, 3904
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 3902, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1426, 2364–2367, 1347, 3316–3317, 3626–3630, 3894, 3632–3634, 3895, 3725, 3896, 3638–3639, 3897, 3903, 3899, 3905–3907
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2353, 2355, 2463, 1223, 2464, 2356, 1424, 1395, 3902, 2357, 785, 2358–2360, 3741, 2467, 1357, 1460, 1356, 1426, 2364, 2468–2470, 1347, 3743–3744, 3626–3630, 3894, 3632–3634, 3895, 3725, 3896, 3638–3639, 3897, 3903, 3899, 3905–3906, 3908
* `Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2353, 1223, 3314, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 3315, 2466, 2363, 1357, 1460, 1356, 1426, 2364–2367, 3316–3317, 3626–3630, 3894, 3632–3634, 3895, 3725, 3896, 3638–3639, 3897–3899, 3905–3906, 3909
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice` — 3910–3915
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public` — 3910–3911, 3914, 3912–3913, 3916
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le` — 3910–3911, 3917, 3914, 3912–3913, 3918–3919
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild` — 3910–3914, 3920, 3919, 3921
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder` — 3910–3911, 3919, 3922–3924
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover` — 3910–3911, 3919, 3922–3923
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover` — 3910–3911, 3913, 75, 3925, 2919, 3926, 3914, 3927–3937
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public` — 3910–3911, 3914, 3913, 75, 3925, 2919, 3926–3936, 3938
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds` — 3910, 3922–3923
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge` — 3939–3944
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier` — 3945–3947, 3939–3941, 3948–3950
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier` — 3939–3941, 3948–3950
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one` — 3910–3913, 3919, 3951
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le` — 3910–3911, 3833, 3919, 3922–3923, 3952–3953
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one` — 75, 3914, 3954–3955
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff` — 3910, 3922–3923
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder` — 3910, 3922–3923, 3956–3957
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete` — 3910, 26, 75, 3914, 3927, 3958, 1851, 504–505, 3959, 515–516, 3960–3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one` — 3910, 26, 75, 3914, 3927, 3958, 1851, 504–505, 3959, 515–516, 3960–3971, 3979, 3973–3977, 3980, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap` — 3910, 26, 75, 3914, 3927, 3958, 1851, 504–505, 3959, 515–516, 3960–3966, 3981–3984, 3968, 3970, 3985–3986, 3973–3975, 3987–3988, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one` — 3910, 26, 75, 3914, 3927, 3958, 1851, 504–505, 3959, 515–516, 3960–3966, 3981–3984, 3968, 3970, 3985, 3989, 3973–3975, 3987–3988, 3990, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom` — 3910, 26, 3958, 1851, 504–505, 1424, 515–516, 3925, 2919, 3927, 3960, 3991–3992, 3963–3964, 3993–3998, 3975, 3999–4000, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight` — 3910, 26, 75, 3914, 3958, 1851, 504–505, 1424, 515–516, 3925, 3960, 3991–3992, 3963–3964, 3993–3997, 3972, 4001, 3975, 3999, 4002, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one` — 3910, 26, 75, 3926, 3958, 1851, 504–505, 1424, 515–516, 3925, 3960, 3991–3992, 3963–3964, 3993–3997, 3954, 4001, 4003, 3975, 3999, 4004, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover` — 3910, 26, 75, 3958, 1851, 504–505, 1424, 515–516, 3960, 3991–3992, 3963–3964, 3993–3997, 3972, 4005, 3975, 3999, 4006–4007, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap` — 3910, 26, 75, 3926, 3958, 1851, 504–505, 1424, 515–516, 3925, 3960, 3991–3992, 3963–3964, 3993–3994, 1356, 4008–4010, 3996, 3986, 4001, 3975, 3999, 4011, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one` — 3910, 26, 75, 3926, 3958, 1851, 504–505, 1424, 515–516, 3925, 3960, 3991–3992, 3963–3964, 3993–3994, 1356, 4008–4010, 3996, 4012, 4001, 4003, 3975, 3999, 4011, 3978
* `Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete` — 3910, 26, 75, 3914, 3927, 3958, 1851, 504–505, 3959, 515–516, 3960–3970, 4013, 3932, 3975, 4014, 3972–3974, 4015–4016, 3978
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3614, 3617, 3615, 3618, 4017–4018, 3496–3497, 4019–4023, 3624, 4024–4027, 3621, 3510, 4028–4031, 3626–3629, 4032–4033, 3632–3634, 4034–4036, 3638–3641, 3643, 3854, 4037, 3856, 3648–3649, 4038–4043
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 2452, 2376–2399, 2401–2404, 2454–2455, 2405, 3614, 3617, 3615, 3618, 4017, 4044, 3496–3497, 4019, 4045–4047, 4021–4022, 4048, 3518, 4049, 4025–4027, 3621, 3510, 4028–4031, 3626–3629, 4050, 4033, 3632–3634, 4051, 4035, 4052, 3638–3641, 3643, 4053–4055, 3648–3649, 4038, 4056–4060
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 4061, 3626–3629, 4062–4063, 3632–3634, 4064–4066, 3638–3639, 3641, 4067–4069, 3649, 4070–4073
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3615, 3618, 4074, 3626–3629, 4075–4076, 3632–3634, 4077, 4065, 4078, 3638–3639, 3641, 4067, 4079–4080, 3649, 4070, 4081–4083
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip` — 1974, 1960, 2453, 3576–3593, 3710–3711, 3596–3602, 3712–3713, 2417, 2420, 3714, 2418, 3715, 2421–2422, 514, 2423–2427, 3716–3717, 2431–2433, 2435–2436, 3718–3722, 3615, 3618, 4074, 3626–3629, 4075–4076, 3632–3634, 4077, 4065, 4078, 3638–3639, 3641, 4067, 4079–4080, 3649, 4070, 4081–4083
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 4084–4086, 3505, 4018, 3496–3497, 4087, 4022, 4088, 4025–4027, 3621, 3510, 4028–4031, 3626–3629, 4032, 4089, 3632–3634, 4090–4092, 3638–3639, 3641, 3643, 4093–4094, 3649, 4038, 4095–4097
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 4084, 4098, 3505, 4044, 3496–3497, 4099, 4022, 4100, 4025–4027, 3621, 3510, 4028–4031, 3626–3629, 4050, 4089, 3632–3634, 4101, 4091, 4102, 3638–3639, 3641, 3643, 4103–4104, 3649, 4038, 4105–4107
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3615, 3618, 4017–4018, 3496–3497, 4019–4023, 3624, 4024–4027, 3621, 3510, 4028–4031, 3626–3629, 4032, 4089, 3632–3634, 4090–4092, 3638–3639, 3641, 3643, 3736, 3735, 3649, 4038, 4108–4109, 4096, 4110
* `Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap` — 1974, 1960, 2453, 3576–3604, 2417–2418, 3605, 2420–2422, 514, 2423–2427, 3606–3607, 2430–2433, 2435–2438, 3608–3609, 2439, 3615, 3618, 4017, 4044, 3496–3497, 4019, 4045–4047, 4021–4022, 4048, 3518, 4049, 4025–4027, 3621, 3510, 4028–4031, 3626–3629, 4050, 4089, 3632–3634, 4101, 4091, 4102, 3638–3639, 3641, 3643, 4111–4112, 3649, 4038, 4113–4114, 4106, 4115
* `Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf` — 504–505, 1223, 2189, 2487–2488, 813–816, 890, 1007, 374, 973, 4116, 2501, 2491, 4117–4118, 2492, 2153, 2493, 2155–2157, 2494–2497, 2156, 2498, 2492, 4119, 2493, 4120, 2156–2157
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf` — 504–505, 1223, 2189, 2487–2488, 813–816, 890, 1007, 374, 1960, 4121, 2501, 2491, 973, 4116, 4122, 182, 2553, 4123–4125, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545, 3399–3403, 4126, 2492, 4119, 2493, 4120, 2156–2157
* `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree` — 504–505, 1223, 2189, 2487–2488, 813–816, 890, 1960, 4127, 4121, 2501, 2491, 973, 4116, 4128–4130, 4128–4131, 2547, 1593, 4132–4135, 182, 2553, 4123–4124, 4136, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545, 3399–3403, 4137, 2492, 4119, 2493, 4120, 2156–2157, 4138–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4144–4150, 4222, 4152–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4223–4224, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 4218, 4225, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4223–4224, 4226–4227, 3400–3403, 4228, 4226–4227, 3400–3403, 4229–4230, 465, 4231, 4131, 2547–2550, 4232
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 1189, 855, 3420, 1190, 3421, 510, 518, 4234
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 3405–3411, 510, 518, 4234
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 1189, 855, 3420, 1190, 3421, 4234
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 3405–3411, 4234
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 3405–3411, 510, 518, 4234–4235
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 1189, 855, 3420, 1190, 3421, 510, 518, 4236
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 3405–3411, 510, 518, 4236
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 1189, 855, 3420, 1190, 3421, 4236
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 3405–3411, 4236
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 3405–3411, 510, 518, 4236, 4235
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3405–3411, 510, 518, 4236, 3541, 532–538, 3523, 540, 3542, 542, 3543–3544, 4237, 3546–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins` — 3833, 4238–4241, 3835, 4242–4253
* `Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64` — 2919, 4254–4269
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1189, 855, 3397, 1190, 3398, 510, 518, 3538–3541, 532–538, 3523, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1189, 855, 3420, 1190, 3421, 510, 518, 3538–3541, 532–538, 3523, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 1202, 1189, 855, 3419, 3538–3541, 557, 533–538, 3531, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3405–3411, 3538–3541, 557, 533–538, 3531, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 4270, 3539, 4271–4272, 3386, 535–538, 3387, 3394, 540, 4273, 542, 3543, 4274–4278, 3529, 4279, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 3538–3541, 3386, 535–538, 3387, 3394, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 4280–4281, 3540–3541, 3386, 535–538, 3387, 3394, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 4282–4283, 3540–3541, 3386, 535–538, 3387, 3394, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 4280, 4284, 3540–3541, 3386, 535–538, 3387, 3394, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 4282, 4285, 3540–3541, 3386, 535–538, 3387, 3394, 540, 3542, 542, 3543–3548, 3529, 3549, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3833, 4286, 3539, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 4287, 4253, 3386, 535–538, 3387, 3394, 540, 4288, 542, 3543, 4289–4293, 3529, 4294, 548–552, 549–551, 3389, 3379–3385, 549–551, 555, 555, 3390–3391, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 510, 518, 1189, 855, 3397, 1190, 3398, 3538–3539, 6, 3540–3541, 532–538, 3523, 540, 4295, 542, 4296, 3543, 4297–4300, 3546, 4301–4302, 3529, 4303, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 510, 518, 1189, 855, 3420, 1190, 3421, 3538–3539, 6, 3540–3541, 532–538, 3523, 540, 4295, 542, 4296, 3543, 4297–4300, 3546, 4301–4302, 3529, 4303, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1202, 1189, 855, 3419, 3538–3539, 6, 3540–3541, 557, 533–538, 3531, 540, 4295, 542, 4296, 3543, 4297–4300, 3546, 4301–4302, 3529, 4303, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 3405–3411, 3538–3539, 6, 3540–3541, 557, 533–538, 3531, 540, 4295, 542, 4296, 3543, 4297–4300, 3546, 4301–4302, 3529, 4303, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 510, 518, 3405–3411, 3538–3539, 4235, 6, 3540–3541, 532–538, 3523, 540, 4295, 542, 4296, 3543, 4297–4300, 3546, 4301–4302, 3529, 4303, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 3386, 535–538, 3387, 4306, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1456, 3494, 1458, 3495–3504, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 3356–3357, 2761, 506, 508, 511, 513, 522–524, 3358–3360, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 3386, 535–538, 3387, 4306, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–551, 555, 555, 3390–3391, 3399–3404, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455, 3766–3768, 3506, 3496–3497, 3520, 3499–3501, 3769–3773, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1458, 3505, 3495–3497, 3507–3514, 3806, 3500, 3807–3809, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 1455–1458, 3505, 3495–3497, 3507–3514, 3806, 3500, 3807–3809, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 3279, 3811, 1370, 1455–1456, 3812, 1458, 3505, 3495–3497, 3621, 3508–3514, 3806, 3500, 3813, 3808–3809, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 3543, 4308–4310, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 1189, 855, 3397, 1190, 3398, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3507–3517, 3500, 3518–3519, 510, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3365, 518, 3366–3368, 527, 525, 3369–3371, 4304–4305, 6, 532–538, 4314, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap` — 1974, 1960, 3405–3411, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 2405, 2454–2455, 2408–2410, 1370, 3505, 1371–1372, 3506, 3496–3497, 3621, 3508–3514, 3521, 3516–3517, 3500, 3518–3519, 506, 508, 511, 513, 522–524, 2453, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 4304–4305, 6, 557, 533–538, 4315, 540, 4307, 542, 4296, 4308–4309, 4300, 3526, 4311–4312, 3529, 4313, 548–552, 549–550, 553–554, 552, 549–550, 555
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
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_pack16_execution` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_qrom_stack_and_batchLogDeg23` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_sq8Coherence_bidirectionalClaim_and_row11` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_stream_and_extraction_controls` — none
* `Refine.EndToEnd.NonVacuityWitnesses.nonempty_wave4_fixed_traversal_and_stream_controls` — none
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 510, 518, 1189, 855, 3397, 1190, 3398, 4316
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 510, 518, 1202, 1189, 855, 3419, 4316
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 510, 518, 1189, 855, 3420, 1190, 3421, 4316
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 2452, 2376–2388, 3489, 2390, 3490–3492, 2394–2403, 3493, 4233, 2454–2455, 2408–2410, 6, 510, 518, 3405–3411, 4316
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 510, 518, 1189, 855, 3397, 1190, 3398, 4316, 3541, 532–538, 3523, 540, 3542, 542, 3543–3544, 4237, 3546–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 510, 518, 1202, 1189, 855, 3419, 4316, 3541, 532–538, 3523, 540, 3542, 542, 3543–3544, 4237, 3546–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 510, 518, 1189, 855, 3420, 1190, 3421, 4316, 3541, 532–538, 3523, 540, 3542, 542, 3543–3544, 4237, 3546–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e` — 1974, 1960, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 3309–3310, 1993–1996, 2132–2133, 3311–3313, 2417–2418, 3361, 2420, 2412, 507, 509, 514, 3362–3368, 527, 525, 3369–3371, 3392–3393, 6, 510, 518, 3405–3411, 4316, 3541, 532–538, 3523, 540, 3542, 542, 3543–3544, 4237, 3546–3548, 3529, 3549, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion` — 2452, 2386–2388, 4317, 3833, 4318, 510, 508, 511, 513, 509, 512, 514, 2412, 516, 4319–4321, 4253, 532–538, 4322, 540, 4323, 542, 4296, 3543, 4324–4326, 4300, 4291, 4327–4328, 3529, 4329–4333, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion` — 3833, 4318, 510, 508, 511, 513, 509, 512, 514, 2412, 516, 4319, 4334–4335, 4253, 532–538, 4322, 540, 4288, 542, 3543, 4289, 4336, 4291–4293, 3529, 4294, 4330–4333, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound` — 3833, 4318, 4337–4338, 3835, 4242–4243, 4339–4340, 4287, 4287, 4253
* `Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata` — 4341, 1979, 1987, 1223, 2464, 2355, 4342–4359
* `Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate` — 4341, 1979, 1987, 1223, 4360, 2355, 1030, 4342, 4361, 4344–4359
* `Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata` — 4341, 1979, 1987, 1223, 2464, 2355, 4342–4343, 4362–4364, 2280–2281, 2225, 2282, 2229–2233, 2227, 2234–2239, 2283
* `Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate` — 4341, 1979, 1987, 1223, 4360, 2355, 1030, 4342, 4361–4364, 2280–2281, 2225, 2282, 2229–2233, 2227, 2234–2239, 2283
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 3742, 2364, 2468–2477, 6, 540, 1379, 542, 1387, 2371
* `Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked` — 1974, 1960, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2353, 2355, 2463, 1223, 2464, 2356, 1424, 1395, 2357, 785, 2358–2360, 3741, 2467, 1357, 1460, 1356, 3742, 2364, 2468–2470, 3743–3744, 6, 540, 1379, 542, 1387, 2371
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` — 1974, 1960, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2353, 2355, 2463, 1223, 2464, 2356, 1424, 1395, 2357, 785, 2358–2360, 3741, 2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2470, 3743–3744, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370–2373
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` — 1974, 1960, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2353, 2355, 2463, 1223, 2464, 2356, 1424, 1395, 2357, 785, 2358–2360, 3741, 2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2470, 3743–3744, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479, 2450–2451
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` — 1974, 1960, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2353, 2463, 1223, 2464, 2355–2356, 1424, 1395, 2357, 785, 2358–2360, 2465–2467, 1357, 1460, 1356, 1425–1426, 2364, 2468–2477, 1429–1431, 6, 540, 1379, 542, 1386–1387, 2370, 2478–2479, 2450–2451
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1974, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 1402, 3774, 1404–1405, 1376–1381, 549, 1382–1384, 528, 1385, 540, 1379, 542, 1386–1389, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555, 1384, 528, 1385, 540, 1379, 542, 1386–1389, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526, 3777–3778, 3529–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1974, 1370, 1455–1458, 3505, 3495–3497, 3507–3514, 3806, 3500, 3807–3809, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked` — 1974, 3279, 3811, 1370, 1455–1456, 3812, 1458, 3505, 3495–3497, 3621, 3508–3514, 3806, 3500, 3813, 3808–3809, 1960, 510, 506, 508, 511, 513, 522–524, 516, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2417, 2420, 2463, 2418, 3413, 2412, 507, 509, 514, 3362–3365, 518, 3414–3415, 527, 525, 3369, 3416–3417, 3322–3323, 6, 532–538, 3418, 540, 3524, 542, 3543, 3525, 3776, 3526–3530, 548–552, 549–550, 553–554, 552, 549–550, 555
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 513–514, 511–512, 2733–2736, 3446–3447, 2760, 2753, 2761, 2412, 2858–2859, 523–524, 3568, 516, 3463, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2418, 3321–3323, 3328, 3449, 3569, 3449, 4365, 3571–3574, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 514, 512, 2760, 2753, 2761, 2412, 2858–2859, 516, 3463, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2418, 3321–3323, 3211, 961, 3212, 2752, 3220, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 514, 512, 2760, 2753, 2761, 2412, 2858–2859, 4366, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2418, 3321, 4367–4368, 2473–2476, 4369, 3211, 961, 3212, 2752, 3220, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556, 4370
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked` — 1974, 3462, 2587, 508–509, 514, 512, 2412, 516, 3463, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2418, 3321–3323, 3563–3567
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 514, 512, 2760, 2753, 2761, 2412, 2858–2859, 516, 3463, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2132–2133, 3311, 2462, 3320, 2418, 3321–3323, 3343, 3347, 3558, 2657, 3559–3561, 3211, 961, 2752, 3562, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556–3557
* `Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 514, 512, 2760, 2753, 2761, 2412, 2858–2859, 4366, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2418, 3321, 4367–4368, 2473–2476, 4369, 3343, 3347, 3558, 2657, 3559–3561, 3211, 961, 2752, 3562, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556, 4370
* `Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields16_of_checkLinked_pinned` — 1974, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2418, 3321, 4367–4368, 2473–2476, 4369
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 514, 512, 2760, 2753, 2761, 2412, 2858–2859, 4366, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2418, 3321, 4367–4368, 2473–2476, 4369, 3211, 961, 3212, 2752, 3220, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556, 4370
* `Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted` — 1974, 3462, 1551, 2587, 506, 2593, 508–509, 514, 512, 2760, 2753, 2761, 2412, 2858–2859, 4366, 1868, 1975–1977, 1861, 1978–1982, 1954, 1983–1984, 2458, 1985, 2459, 1986–1987, 2460–2461, 1993–1996, 2462, 2418, 3321, 4367–4368, 2473–2476, 4369, 3343, 3347, 3558, 2657, 3559–3561, 3211, 961, 2752, 3562, 3214, 3221–3223, 2687, 3224, 3216, 3225, 3218–3219, 3226–3227, 3222–3223, 3556, 4370
* `Refine.EndToEnd.V7BindingDischarge.compiled` — 504–505, 1223, 2189, 2487–2488, 813–816, 809, 890, 818–819, 1960, 4121, 2501, 2491, 4371–4373, 4116, 4374, 823, 823, 182, 2553, 4123–4124, 4375, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545, 3399–3403, 4376, 2492, 4119, 2493, 4120, 2156–2157, 4128, 4377–4378, 4133–4135, 182, 2553, 4123–4124, 4136, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545, 3399–3403, 4137, 2492, 4119, 2493, 4120, 2156–2157, 4144–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4144–4150, 4222, 4152–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4223–4224, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 4218, 4225, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4223–4224, 4226–4227, 3400–3403, 4379, 4226–4227, 3400–3403, 4380
* `Refine.EndToEnd.V7BindingDischarge.single_digest` — 813–814, 890, 1007, 374, 4381–4382
* `Refine.EndToEnd.V7BindingDischarge.single_two_run` — 504–505, 1223, 2189, 2487–2488, 813–816, 809, 890, 818–819, 1960, 4121, 2501, 2491, 4371–4373, 4116, 4374, 1007, 374, 4381, 4144–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4144–4150, 4222, 4152–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4223–4224, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 4218, 4225, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4223–4224, 4226–4227, 3400–3403, 4383, 4226–4227, 3400–3403, 4384
* `Refine.EndToEnd.V7CheckedCoverage.checked_aggregate` — 504–505, 1223, 2189, 2487–2488, 813–816, 794, 952, 951, 953, 4385, 569–573, 1960, 4127, 4121, 2501, 2491, 4386–4387, 565, 576–590, 4388, 26, 592–593, 4389–4391, 599, 4392–4393
* `Refine.EndToEnd.V7CheckedCoverage.missing_occurrence` — 504–505, 1223, 2189, 2487–2488, 813–816, 794, 952, 951, 953, 1960, 4127, 4121, 2501, 2491, 954, 4394–4396, 955, 961–963, 4397–4398
* `Refine.EndToEnd.V7CheckedDirect.checked_direct` — 504–505, 1223, 2189, 2487–2488, 4399, 1960, 4121, 4400, 2491, 794–796, 569–573, 1166, 4401, 793, 4402–4404, 800–801, 1171–1172, 590, 1173, 26–27, 409, 4405
* `Refine.EndToEnd.V7CheckedDirect.key_bounds` — 1030, 4406, 1145, 1142
* `Refine.EndToEnd.V7DirectCompiled.compiled_direct` — 504–505, 1223, 2189, 2487–2488, 4399, 1960, 4121, 4400, 2491, 794–796, 569–573, 1166, 1–3, 791, 4407, 19, 4408, 21, 793, 797–801, 1171–1172, 590, 1173, 26–27, 409, 4409
* `Refine.EndToEnd.V7DirectCompiled.of_opening` — 504–505, 1223, 2189, 2487–2488, 4399, 1960, 4121, 4400, 2491, 1007, 374, 4410–4411, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545, 3399–3403, 4126
* `Refine.EndToEnd.V7ExtractedTree.compiled_aggregate` — 504–505, 1223, 2189, 2487–2488, 813–816, 794–796, 569–573, 978, 990, 1960, 4127, 4121, 2501, 2491, 4386–4387, 565, 576–590, 4388, 26, 592–593, 4412, 996–997, 4413, 984, 4414, 4391, 4415, 599, 4416–4420
* `Refine.EndToEnd.V7ExtractedTree.covered_accepted` — 504–505, 1223, 2189, 2487–2488, 813–816, 4421, 4395, 4422
* `Refine.EndToEnd.V7ExtractedTree.of_receipts` — 504–505, 1223, 2189, 2487–2488, 813–816, 1960, 4127, 4121, 2501, 2491, 4395, 890, 4423, 973, 4116, 4128–4130, 4128–4131, 2547, 1593, 4132–4135, 182, 2553, 4123–4124, 4136, 2540–2541, 2540, 2542, 2540, 2543, 2540, 2544, 2540, 2545, 3399–3403, 4137, 2492, 4119, 2493, 4120, 2156–2157, 4138–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4144–4150, 4222, 4152–4154, 1913, 1913, 4155–4162, 4159, 4163–4177, 182, 4178–4179, 4159, 4180–4183, 4157–4159, 4163–4166, 4184–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202–4209, 4206, 4210–4212, 1899, 1933, 4213–4217, 4189–4190, 4180, 4191, 4183, 4192, 4159–4161, 4193, 1496, 4194–4195, 1899, 4196–4199, 4157–4158, 4200, 4157–4158, 4201, 1899, 1933, 4202, 4223–4224, 4210–4212, 1899, 1933, 4213–4214, 1913, 4155, 4206–4209, 4218–4219, 4206–4209, 4218, 4225, 4206–4209, 1899, 4220, 4202, 1899, 4221, 4202, 4223–4224, 4226–4227, 3400–3403, 4228, 4226–4227, 3400–3403, 4229
* `Refine.Outer.NarrowFixedHop.Matches.source_eq` — 1002, 4424–4426
* `Refine.Outer.NarrowFixedHop.tablesChecked` — 1689, 4424
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient` — 4427–4428, 1395–1396, 4429–4443, 3354
* `Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient` — 4444–4447, 1395, 4448, 1459, 4449–4450, 4435, 4451–4460, 3354
* `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — 4461–4463, 3753–3754, 4464, 2535, 4465–4467, 3354
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient` — 4444–4445, 4468–4470, 3753–3754, 4464, 2535, 4465, 4471–4472, 3354
* `Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64` — 4444–4445, 4468–4470, 3753–3754, 4464, 2535, 4465, 4471–4476
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient` — 4477–4479, 4457–4458, 4464, 2535, 4465, 4480, 4467, 4443, 3354
* `Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64` — 4477–4479, 4457–4458, 4464, 2535, 4465, 4480, 4467, 4473, 4481–4482, 4474–4475, 4483, 4443
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` — 4444–4445, 4468–4469, 4484, 4457–4458, 4464, 2535, 4465, 4485, 4472, 3354
* `Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64` — 4444–4445, 4468–4469, 4484, 4457–4458, 4464, 2535, 4465, 4485, 4472–4475, 4486
* `Refine.StarkVerifier.FixedSource.count` — 1551, 2588, 826–827, 2601, 4487–4489
* `Refine.StarkVerifier.FixedSource.pairs` — 1551, 2588, 826–827, 2601, 4490, 2721, 4488, 4491–4492
* `Refine.StarkVerifier.FixedSource.rows` — 1551, 2588, 826–827, 2601, 2587, 2593, 2774, 4493, 3049, 4494, 2708, 4435, 4488, 4495–4500
* `Refine.StarkVerifier.FixedSource.transfer` — 1551, 2588, 826–827, 2601, 4501–4502, 4488, 4503–4504
* `WireBridge.FixedChild.pinnedWeak_of_accepts` — 2587, 2657, 2662, 2658, 3575
* `WireBridge.FixedChild.pinned_of_domain` — 2587, 2657, 2662, 2774, 2658, 3575, 4505–4506
* `WireBridge.FixedChild.pinned_of_log23` — 2587, 2657, 2662, 2658, 3575, 4507
* `WireBridge.FixedChild.reject_claim_change` — 2593, 2587, 2657, 2662, 4508–4512
* `WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes` — 4513–4528, 2587, 2657, 2662, 2774, 4529–4531, 4505, 4532–4537
* `WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound` — 4538–4539, 2587, 2657, 2662, 2774, 226, 4540–4548, 4505, 4532, 4549–4550, 4533, 4551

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
[43] open  {prog} : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[44] open  {pubIo} : Cryptix.CertiWHIR.Hop4Air.PubIoMap
[45] open  {tape} : Cryptix.CertiWHIR.Hop4Air.VmTape
[46] open  {sp} : ℕ
[47] open  {fuel} : ℕ
[48] open  {d} : Cryptix.CertiFRI.P3.Digest64
[49] open  {q} : Cryptix.CertiFRI.P3.Digest64
[50] open  {next} : Cryptix.CertiFRI.P3.V7.V7Challenger
[51] open  {x} : Cryptix.CertiFRI.P3.GoldilocksExt5
[52] open  {y} : Cryptix.CertiFRI.P3.GoldilocksExt5
[53] open  {z0} : Cryptix.CertiFRI.P3.GoldilocksExt5
[54] open  {a} : Cryptix.CertiFRI.P3.GoldilocksExt5
[55] open  {zeta} : Cryptix.CertiFRI.P3.GoldilocksExt5
[56] open  {pins} : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Batch
[57] open  {steps} : List ℕ
[58] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[59] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[60] open  {vkMeta} : Cryptix.CertiWHIR.Hop3Air.V7VkDigestMeta
[61] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.Mem
[62] open  {v} : Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.Mem
[63] open  {u} : Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.Mem
[64] open  {s} : Cryptix.CertiWHIR.Hop4Air.VmState
[65] open  rom : Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.Checked prog
[66] open  start : Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables m sys vkMeta pre
[67] open  prior : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.needed m v
[68] open  draw : Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.Finished tape m u v sys pre z0 x y a zeta pins d q steps
[69] open  old : Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.Finished tape m v s.mem sys pre next z0 x y a zeta sp pins d q steps
[70] open  pc : s.pc = 8375
[71] open  run : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[72] open  {fri} : Cryptix.CertiFRI.FriParams
[73] open  {start} : ℕ
[74] open  {count} : ℕ
[75] open  {n} : ℕ
[76] open  {user} : ℕ
[77] open  {last} : ℕ
[78] open  {key} : Cryptix.CertiFRI.P3.Digest64
[79] open  {claim} : Cryptix.CertiFRI.P3.Digest64
[80] open  {xs} : Array (Cryptix.CertiFRI.Stark.Node Cryptix.CertiFRI.P3.Goldilocks)
[81] open  {zs} : Array ℕ
[82] open  {ls} : Array Cryptix.CertiFRI.Stark.Lookup
[83] open  {h} : Cryptix.CertiWHIR.Exec.Hop3Rom.P1CircHeaderRes
[84] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.Mem
[85] open  {u} : Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.Mem
[86] open  {p} : Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Pos
[87] open  step : Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Result m u start key claim fri count p h xs n zs user ls last
[88] open  {items} : Array Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Item
[89] open  prefixOk : Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Prefix m fri p items
[90] open  same : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn (Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.prior p) m u
[91] open  commit : Option Cryptix.CertiFRI.P3.Digest64
[92] open  i : ℕ
[93] open  hi : i < (Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.system items fri commit).circuits.size
[94] open  v : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[95] open  a : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn (Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.prior (p.next h xs n zs ls last)) u v
[96] open  {memSize} : ℕ
[97] open  {hs} : Array (Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
[98] open  rom : Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.Checked prog
[99] open  lo : 10 ≤ sp
[100] open  hi : sp + 1 < 42
[101] open  fuel : ℕ
[102] open  st : Cryptix.CertiWHIR.Hop4Air.VmState
[103] open  a : st.pc = 7687
[104] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.Inputs s.mem hs x y) st
[105] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo memSize tape fuel st = some true
[106] open  {base} : ℕ
[107] open  {ret} : ℕ
[108] open  {xs} : List Cryptix.CertiFRI.P3.GoldilocksExt5
[109] open  {c} : Cryptix.CertiFRI.P3.V7.V7Challenger
[110] open  rom : Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Checked prog
[111] open  hi : sp + 9 < 42
[112] open  low : Cryptix.CertiWHIR.Exec.Hop3Rom.StdRam.APP_BASE ≤ base
[113] open  span : base + xs.length < Cryptix.CertiFRI.P3.Goldilocks.order
[114] open  pos : 0 < xs.length
[115] open  bound : xs.length ≤ 2048
[116] open  retOrd : ret < Cryptix.CertiFRI.P3.Goldilocks.order
[117] open  a : st.pc = 19040
[118] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.cell sp ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG0 = Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.cell base ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG1 = Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.cell xs.length ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.Cells s.mem base xs ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.handle s.mem + 46488) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.AfterDraw tape s.mem c) st
[119] open  {afterBeta} : Cryptix.CertiFRI.P3.V7.V7Challenger
[120] open  {afterGamma} : Cryptix.CertiFRI.P3.V7.V7Challenger
[121] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkLookupLimbs prog = true
[122] open  drawBeta : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (c.observeBytes { data := (List.flatMap Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.bytes (Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.flat pins).toList).toArray }) = (afterBeta, some x)
[123] open  drawGamma : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (afterBeta.observeBytes { data := (Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlow.bytes x).toArray }) = (afterGamma, some y)
[124] open  a : st.pc = 7482
[125] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Observed tape m s.mem sys pre c z0 sp pins ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle s.mem + 36192) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[126] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[127] open  slots : Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.Slots m x y
[128] open  acc : Cryptix.CertiFRI.P3.GoldilocksExt5
[129] open  nextAcc : Cryptix.CertiFRI.P3.GoldilocksExt5
[130] open (local)  j : Fin 5
[131] open  c : Cryptix.CertiFRI.P3.V7.V7Challenger
[132] open  pins : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Batch
[133] open  pos : 0 < (Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.flat pins).size
[134] open  {msgs} : Array (Cryptix.CertiFRI.Stark.BatchMessage Cryptix.CertiFRI.P3.Goldilocks)
[135] open  rom : Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.Checked prog
[136] open  a : st.pc = 7609
[137] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.Inputs s.mem msgs x y) st
[138] open  {m} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[139] open  {out} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[140] open  p1 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv m sys vkMeta
[141] open  p2 : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv m sys pre
[142] open  rows : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2ClaimsAt m pre.headers
[143] open  msgs : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt m pre.messages
[144] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape out sys.fri (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll (Cryptix.CertiWHIR.Hop3Air.v7BatchInit (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri) d) (Cryptix.CertiFRI.Stark.batchFirstMessage sys pre)).inner.pending.data.toList
[145] open  empty : c.pending = ByteArray.empty
[146] open  {header} : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[147] open  {lb} : ℕ
[148] open  size : header.logDegrees.size = (Cryptix.CertiFRI.Stark.activeIndices header.active).length
[149] open  all : Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.Valid header.logDegrees lb zeta z0
[150] open  {IP} : Type
[151] open  {CP} : Type
[152] open  proof : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 IP CP
[153] open  a : proof.active = header.active
[154] open  a : proof.logDegrees = header.logDegrees
[155] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkActiveMap prog = true
[156] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[157] open (local)  a : ℕ
[158] open (local)  a : (fun a => Cryptix.CertiWHIR.Exec.Hop3Rom.LookupCalls.frame sp a ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.frame a) a
[159] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkAlpha prog = true
[160] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 154024) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[161] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.StageTwo.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[162] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkBatchCom prog = true
[163] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[164] open (local)  w : ℕ
[165] open (local)  a : w < 8
[166] open (local)  a : Cryptix.CertiWHIR.Exec.Hop3Rom.Quotient.frame a
[167] open (local)  {IP} : Type
[168] open (local)  {CP} : Type
[169] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 IP CP
[170] open (local)  a : p.stage2Commit = dig
[171] open (local)  a : p.intermediateAccumulators.toList = vs
[172] open (local)  a : p.quotientCommit = q
[173] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkBlocks prog = true
[174] open (local)  k : ℕ
[175] open (local)  hk : k < Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.mainCode.length
[176] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkCalls prog = true
[177] open  trap : Cryptix.CertiWHIR.Exec.Hop3Rom.FailTrap prog Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.addresses.failPc
[178] open (local)  hk : k < (Cryptix.CertiWHIR.Exec.Hop3Rom.emitSubChInitFromBytes Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.initPc Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.b2).length
[179] open  {pc} : ℕ
[180] open  {code} : List Cryptix.CertiWHIR.Hop4Air.VmInstr
[181] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.check prog = true
[182] open (local)  i : ℕ
[183] open (local)  hi : i < prog.size
[184] open  {ci} : ℕ
[185] open  {nodeCur} : ℕ
[186] open  {ranked} : ℕ
[187] open  {romB2Start} : ℕ
[188] open  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[189] open  {claimDig} : Cryptix.CertiFRI.P3.Digest64
[190] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkEntry prog = true
[191] open  index : ci < count
[192] open  bound : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[193] open  rank : ranked ≤ ci
[194] open  a : st.pc = 1227
[195] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.Live s.mem romB2Start innerVk claimDig fri count ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.t✝ 6) = Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.cell✝ ranked) st
[196] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkChunks prog = true
[197] open  index : p.ci < count
[198] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.CircuitStep.Ready s.mem start key claim fri count p) st
[199] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkClaimAccumulator prog = true
[200] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.MessageAcc.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[201] open  {rank} : ℕ
[202] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkDecoder prog = true
[203] open  bound : rank ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxCirc
[204] open  a : st.pc = 3588
[205] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 6) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat rank) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)) st
[206] open  {cursor} : ℕ
[207] open  {pref} : ℕ
[208] open  {argStart} : ℕ
[209] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkLookups prog = true
[210] open  small : ci < Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxCirc
[211] open  limit : pref ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[212] open  initial : cursor ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLookups
[213] open  room : argStart ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLkpArgs
[214] open  a : st.pc = 2562
[215] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.LKP_PREF) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ pref ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 4) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.t✝ 5) = Cryptix.CertiWHIR.Exec.Hop3Rom.Lookups.cell✝ argStart) st
[216] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkNodes prog = true
[217] open  span : nodeCur + h.nodeLenRaw.toNat ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[218] open  cap : n ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxConsts
[219] open  a : st.pc = 1791
[220] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem romB2Start innerVk claimDig fri count ci nodeCur ranked h ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.t✝ 2) = Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.cell✝ n) st
[221] open  base : nodeCur ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[222] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat n)) st
[223] open  a : st.pc = 1160
[224] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem start key claim fri) st
[225] open  {group} : ℕ
[226] open  {len} : ℕ
[227] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkWidths prog = true
[228] open  span : cursor + count ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[229] open  pos : 1 ≤ group
[230] open  lim : group ≤ 8
[231] open  bounded : len ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxLookups
[232] open  a : st.pc = 2847
[233] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.t✝ 10) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ len ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.LKP_GSIZE) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ group ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.NODE_LEN) = Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.cell✝ count) st
[234] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkZeros prog = true
[235] open  span : nodeCur + count ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxNodes
[236] open  initial : cursor ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxZeros
[237] open  a : st.pc = 2359
[238] open  a : (fun s => s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 0) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ ci ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 1) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ nodeCur ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.t✝ 3) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ cursor ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cm✝ ci Cryptix.CertiWHIR.Exec.Hop3Rom.CmOff.NODE_LEN) = Cryptix.CertiWHIR.Exec.Hop3Rom.Zeros.cell✝ count ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.Degrees s.mem nodeCur count) st
[239] open  {off} : ℕ
[240] open  {maxDeg} : ℕ
[241] open  hu : user < 1024
[242] open  hd : maxDeg < 1024
[243] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri) st
[244] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPinned prog = true
[245] open (local)  fuel : ℕ
[246] open (local)  st : Cryptix.CertiWHIR.Hop4Air.VmState
[247] open (local)  a : st.pc = 7263
[248] open (local)  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv s.mem sys pre ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri c.inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[249] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[250] open  pc : s.pc = 7482
[251] open  obs : Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.Observed tape m s.mem sys pre c z0 sp pins
[252] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 99320) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[253] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog pubIo Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[254] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkMessageAccumulator prog = true
[255] open  one : m Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CONST_ONE = Cryptix.CertiFRI.P3.GoldilocksExt5.one
[256] open  draws : Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.Outcome prog pubIo tape fuel s m sys pre c z0 sp pins
[257] open  ready : Cryptix.CertiWHIR.Exec.Hop3Rom.Entry.NodeState s.mem start key claim fri count ci nodeCur ranked h
[258] open  num : s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat n)
[259] open  pc : s.pc = 1791
[260] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkMessages prog = true
[261] open  lo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[262] open  hi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[263] open  len : 72 + (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages < 2 ^ 32
[264] open  a : st.pc = 7138
[265] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.nMsgs = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat pre.messages.size) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt s.mem pre.messages ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words pre.messages) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[266] open  {c} : ℕ
[267] open  {v} : ℕ
[268] open  {seen} : List UInt8
[269] open  {xs} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[270] open  {j} : ℕ
[271] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkClaimRows prog = true
[272] open  cb : c + xs.size ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaims
[273] open  vb : v + (List.flatMap Array.toList xs.toList).length ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxClaimVals
[274] open  len : 72 + seen.length + 8 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs < 2 ^ 32
[275] open  a : st.pc = 7017
[276] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 0) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat j) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 2) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat xs.size) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 3) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat c) ∧ s.mem (Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.t 4) = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat 0) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ClaimSlicesAt s.mem c v xs ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem fri seen ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 208 * Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.words xs) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[277] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPinnedMessage prog = true
[278] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some z0)
[279] open  a : st.pc = 7263
[280] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv s.mem sys pre ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiWHIR.Exec.Hop3Rom.Pins.cell sp ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 63128) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[281] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkPoints prog = true
[282] open  inv : m Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.constInv7 = Cryptix.CertiFRI.P3.GoldilocksExt5.embed Cryptix.CertiWHIR.Exec.Hop3Rom.inv7Gl
[283] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[284] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[285] open  hi : sp + 9 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[286] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 26) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[287] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner = (next, some x)
[288] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre d).inner.pending.data.toList ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 16640) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[289] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkShardStart prog = true
[290] open  hi : sp + 8 < 42
[291] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 102440) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[292] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[293] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkStageTwo prog = true
[294] open  hi : sp + 7 < 42
[295] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 104104) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[296] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.ActiveMap.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[297] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkFirst prog = true
[298] open  hi : sp + 8 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[299] open  a : st.pc = 3624
[300] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[301] open  sample : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkSample prog = true
[302] open  spLo : Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE ≤ sp
[303] open  spHi : sp + 6 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[304] open  a : st.pc = Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.start
[305] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 137540) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[306] open  spHi : sp + 5 < Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE + 32
[307] open  a : (fun st => st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + 140000) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv st.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt st.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[308] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkShape prog = true
[309] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[310] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkVkAuth prog = true
[311] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ 8 * ((s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat + Cryptix.CertiWHIR.Exec.Hop3Rom.ObserveVk.handleBudget sys.circuits.size) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv s.mem sys vkMeta ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk innerVk ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claimDig) st
[312] open  ok : Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.checkZeta prog = true
[313] open  room : 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.handle m + 174200) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order
[314] open  done : Cryptix.CertiWHIR.Exec.Hop3Rom.Alpha.Completed prog pubIo tape fuel s m sys pre c z0 sp pins
[315] open  h : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord tape sys pre d m next
[316] open  {w} : UInt64
[317] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 24633 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.sampleBase
[318] open  draw : c.sampleU64 = (next, w)
[319] open  a : st.pc = 24648
[320] open  a : (fun s => s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat (sp + 1)) ∧ s.mem sp = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat ret) ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.RET0 = Cryptix.CertiWHIR.Exec.Hop3Rom.u64AsWordCell w) st
[321] open  {Inv} : (ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5) → Cryptix.CertiFRI.P3.V7.V7Challenger → Prop
[322] open  {value} : Option Cryptix.CertiFRI.P3.Goldilocks
[323] open  stable : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStable Inv
[324] open  word : Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.WordStep prog pubIo memSize tape Inv
[325] open  cap : c.squeezeCtr.toNat + n < Cryptix.CertiFRI.P3.Goldilocks.order
[326] open  sample : Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux n c = (next, value)
[327] open  a : st.pc = 24633
[328] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.stack✝ s.mem sp ∧ Inv s.mem c ∧ 8 * (Cryptix.CertiWHIR.Exec.Hop3Rom.BaseCall.handle✝ s.mem + 52 * n) + 8 < Cryptix.CertiFRI.P3.Goldilocks.order) st
[329] open  {dst} : ℕ
[330] open  dest : dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.BLK_W + 1 ∨ dst = Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CH_WORDS
[331] open  code : Cryptix.CertiWHIR.Exec.Hop4AirSound.CodeAt prog 21561 Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.readState
[332] open  a : st.pc = 21561
[333] open  a : (fun s => s.r3 = Cryptix.CertiFRI.P3.Goldilocks.ofNat ret ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat sp) ∧ tape.b2Table (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG0).c0.toNat = d ∧ s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.ARG1 = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat dst)) st
[334] open  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[335] open  pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[336] open  d : Cryptix.CertiFRI.P3.Digest64
[337] open  {i} : ℕ
[338] open  {g} : Cryptix.CertiFRI.P3.V7.V7Challenger
[339] open  lookup : Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.installed c pins = (x, y, Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe { inner := g } (Cryptix.CertiFRI.Observation.ext y))
[340] open  small : i < Cryptix.CertiFRI.P3.Goldilocks.order
[341] open  {m} : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.Mem✝
[342] open  {u} : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.Mem✝
[343] open  p : Cryptix.CertiWHIR.Exec.Hop3Rom.Tables.First m start key claim fri count h xs n zs user ls last
[344] open  keep : Cryptix.CertiWHIR.Exec.Hop3Rom.MemAgreeOn Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.frame m u
[345] open  fit : Cryptix.CertiFRI.Stark.lookupGroups ls.size h.gsize * 5 ≤ Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.maxWidth
[346] open  checks : Cryptix.CertiWHIR.Exec.Hop3Rom.Widths.CheckedColumns u 0 xs.size (Cryptix.CertiFRI.Stark.lookupGroups ls.size h.gsize * 5)
[347] open  {vs} : List Cryptix.CertiFRI.P3.GoldilocksExt5
[348] open  alpha : Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt (Cryptix.CertiWHIR.Exec.Hop3Rom.Alpha.input c pins d vs) = (a, { inner := g })
[349] open  draw : Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt (Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.input c pins d vs q) = (zeta, { inner := next })
[350] open  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 IP CP
[351] open  a : p.stage2Commit = d
[352] open  a : p.intermediateAccumulators.toList = vs
[353] open  a : p.quotientCommit = q
[354] open  tier : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[355] open  preset : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[356] open  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[357] open  {D} : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[358] open  {dag4b} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[359] open  {dag4a} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[360] open  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[361] open  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[362] open  {env4b} : ByteArray
[363] open  hStatic4b : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag4b = true
[364] open  hStatic4a : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag4a = true
[365] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4ProdParams preset Cryptix.CertiWHIR.WhirMode.zk) innerVk claim hop3Vk env4b (some hop4aVk) = true
[366] open  hcfgValid : hop3Cfg.isValid = true
[367] open  hSem4b : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag4b (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs
[368] open  hSem4a : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag4a hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[369] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 2 (Cryptix.CertiWHIR.Exec.TraceExtract.shiftBatchInitialClaimM (Cryptix.CertiWHIR.Exec.TraceExtract.macroRowToModel wit.wCur) (Cryptix.CertiWHIR.Exec.TraceExtract.shiftInToModel wit.wShift) wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel wit.gammaSh.toModel) t_i
[370] open (local)  c : Fin 20
[371] open (local)  a : Cryptix.CertiWHIR.Sumcheck.scChecks 5 (wit.lamNum.toModel * wit.vNum.toModel + wit.lamDen.toModel * wit.vDen.toModel) t_i
[372] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig
[373] open  {p} : Cryptix.CertiWHIR.WhirParams
[374] open  {env} : ByteArray
[375] open  concrete : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle cfg p innerVk claim hop3Vk env = true
[376] open  rejected : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg p innerVk claim hop3Vk env = false
[377] open  {ctx4b} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[378] open  hctx4b : ctx4b.OK
[379] open  hmLe : ctx4b.p.logNumRows ≤ 27
[380] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx4b.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true tier preset) ctx4b.p innerVk claim hop3Vk env4b (some hop4aVk) = true
[381] open  hExtract4a : ∀ (hop4aEnv : ByteArray), Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith Cryptix.CertiWHIR.blake2bWhirOracle (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true → Nonempty (Cryptix.CertiWHIR.Exec.TraceExtract.ChronWhirVerAirTrace (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) dag4a)
[382] open  {tier} : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
[383] open  {preset} : Cryptix.CertiWHIR.Hop4Air.Hop4Preset
[384] open  {dag} : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[385] open  {regs} : ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5
[386] open  {vk} : Cryptix.CertiFRI.P3.Digest64
[387] open  {h3} : Cryptix.CertiFRI.P3.Digest64
[388] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag true tier preset dag = true
[389] open  hs : Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag regs
[390] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.BridgedRemaining dag (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams preset) vk claim h3 regs
[391] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkShift dag = true
[392] open  {ctx} : Cryptix.CertiWHIR.Qrom.WhirQromGenCtx
[393] open  hctx : ctx.OK
[394] open  hmLe : ctx.p.logNumRows ≤ 27
[395] open  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[396] open  hStatic : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[397] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[398] open  hSem : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.FsmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs → Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true → ¬Cryptix.CertiWHIR.Exec.WhirVerSchedule.ChStuckOnTape tape ∧ Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) innerVk claim tape.dagRegs
[399] open  {cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[400] open  checked : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.checkDag false tier preset dag = true
[401] open  air : Cryptix.CertiWHIR.Exec.TraceExtract.DagAir.DirectRemaining dag cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams tier) vk claim regs
[402] open  hAccept : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor ctx.numRounds D) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false tier preset) ctx.p innerVk claim hop3Vk env = true
[403] open  {W_aux} : Type u_1
[404] open  evalPointArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[405] open  targetsArr : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[406] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[407] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux)
[408] open  hNv : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv
[409] open  hN : Q + Nv ≤ 2 ^ 128
[410] open  proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux → ByteArray
[411] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[412] open (local)  s : Cryptix.CertiFRI.Qrom.COState (Cryptix.CertiFRI.Qrom.VerState Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY W_aux Nv) Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY
[413] open (local)  a : Forge s
[414] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J1ShB8Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[415] open (local)  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[416] open (local)  a : d.isWhir = true
[417] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[418] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J5ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[419] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[420] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop3V7J8ShB4Ctx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[421] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[422] open  em : Cryptix.CertiWHIR.ExtraMaskOpening
[423] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4Cdhz25M23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[424] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25M24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[425] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[426] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4Cdhz25ZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[427] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[428] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Cryptix.CertiWHIR.P3.WhirExt5Sound.hop4V7JM23ZkCtx evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[429] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JM24TransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[430] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Cryptix.CertiWHIR.Qrom.hop4V7JTransCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[431] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (Cryptix.CertiWHIR.Qrom.hop4V7JZkCtx evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[432] open  {RestView} : Type u_1
[433] open  [inst] : Fintype RestView
[434] open  {N_RO} : ℕ
[435] open  {Row} : Type
[436] open  {Digest} : Type
[437] open  [inst] : DecidableEq Row
[438] open  [inst] : DecidableEq Digest
[439] open  [inst] : Fintype Digest
[440] open  [inst] : Nonempty Digest
[441] open  hN : N_RO ≤ 2 ^ 128
[442] open  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[443] open  {xs} : Fin 513 → Cryptix.CertiFRI.P3.GoldilocksField
[444] open  hxs : Function.Injective xs
[445] open  hnz : ∀ (i : Fin 513), xs i ≠ 0
[446] open  {xsHalf} : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[447] open  hxsH : Function.Injective xsHalf
[448] open  hnzH : ∀ (i : Fin 256), xsHalf i ≠ 0
[449] open  hanti : ∀ (i j : Fin 256), xsHalf i ≠ -xsHalf j
[450] open  wTarget : Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[451] open  hwLo : ∀ (j : Fin (2 * 2 ^ 22)), 2 ^ 22 ≤ ↑j → wTarget j = 0
[452] open  tW : Cryptix.CertiFRI.P3.Fp5Model
[453] open  γ : Cryptix.CertiFRI.P3.Fp5Model
[454] open  htW : tW = ∑ c, γ ^ ↑c * ∑ a, wTarget ⟨↑a, ⋯⟩ * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[455] open  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[456] open  hρ : ρ ≠ 0
[457] open  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[458] open  depth : ℕ
[459] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[460] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[461] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[462] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[463] open (local)  evalPoint : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[464] open (local)  targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[465] open (local)  proof : ByteArray
[466] open (local)  a : Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof = true
[467] open (local)  f : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[468] open (local)  r : (Fin 22 → Bool) → Cryptix.CertiFRI.P3.Fp5Model
[469] open (local)  z : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[470] open (local)  y : Fin 256 → Cryptix.CertiFRI.P3.GoldilocksField
[471] open  {xs} : Fin 505 → Cryptix.CertiFRI.P3.GoldilocksField
[472] open  hnz : ∀ (i : Fin 505), xs i ≠ 0
[473] open  {xsHalf} : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[474] open  hnzH : ∀ (i : Fin 252), xsHalf i ≠ 0
[475] open  hanti : ∀ (i j : Fin 252), xsHalf i ≠ -xsHalf j
[476] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[477] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[478] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.SaltedMerkleAns (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[479] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[480] open (local)  y : Fin 252 → Cryptix.CertiFRI.P3.GoldilocksField
[481] open  {S} : ℕ
[482] open  hSb : S ≤ 2 ^ 11
[483] open  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[484] open  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[485] open  hnz : ∀ (i : Fin 520), xs i ≠ 0
[486] open  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[487] open  hmsb : msbCoord ≠ 0
[488] open  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[489] open  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[490] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[491] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[492] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[493] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[494] open (local)  em : Cryptix.CertiWHIR.ExtraMaskOpening
[495] open (local)  root0 : Cryptix.CertiFRI.P3.Digest64
[496] open (local)  maskTarget : Cryptix.CertiFRI.P3.GoldilocksExt5
[497] open (local)  a : Cryptix.CertiWHIR.verifyWhirZkWithWeightWith Cryptix.CertiWHIR.blake2bWhirOracle p evalPoint targets (some em) proof = some (root0, maskTarget)
[498] open (local)  evalPoint : Fin 23 → Cryptix.CertiFRI.P3.Fp5Model
[499] open (local)  a : Cryptix.CertiWHIR.WhirZkWithWeight.SuffixKerSurj Cryptix.CertiFRI.P3.Fp5Model.embedHom hSN xs (Cryptix.CertiWHIR.WhirZkWithWeight.eqWeights evalPoint)
[500] open  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[501] open  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[502] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[503] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[504] open  {source} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[505] open  {entry} : String
[506] open  {vkA} : ByteArray
[507] open  {vkV} : ByteArray
[508] open  {kA} : Cryptix.CertiFRI.P3.Wire.Key
[509] open  {kV} : Cryptix.CertiFRI.P3.Wire.Key
[510] open  {progA} : Aiur.Modules.Program Ix.Cert.MultiStark.Fp
[511] open  {TA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[512] open  {TV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[513] open  {sysA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[514] open  {sysV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[515] open  {idx} : ℕ
[516] open  {rowCap} : ℕ
[517] open  {argsOfV} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[518] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = Except.ok progA
[519] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry kV sysV TV idx argsOfV fun d => List.ofFn d
[520] open  {Qsem} : Ix.Cert.IxVMBridge.Digest16 → Ix.Cert.IxVMBridge.Digest16 → Prop
[521] open  hQsem : ∀ (dA dB : Ix.Cert.IxVMBridge.Digest16), Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dB → Ix.Cert.IxVMBridge.CompiledIxVMExecBounded L dA → Qsem dA dB
[522] open  hdecA : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[523] open  hchkA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[524] open  hsA : kA.toPinnedSystem = some sysA
[525] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV
[526] open  hchkV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false true = true
[527] open  hsV : kV.toPinnedSystem = some sysV
[528] open (local)  claimsBytes : ByteArray
[529] open (local)  proofBytes : ByteArray
[530] open (local)  maxLogDeg? : Option ℕ
[531] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true
[532] open (local)  preparedA : Aiur.Modules.Prepared progA
[533] open (local)  argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[534] open (local)  execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[535] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[536] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[537] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode
[538] open (local)  κ : ℕ → ℕ → ℝ
[539] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[540] open (local)  A : Type
[541] open (local)  adv : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[542] open (local)  Q : ℕ
[543] open (local)  a : ∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q
[544] open (local)  root : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode
[545] open (local)  a : Class A adv root
[546] open (local)  W : Bool → ℕ
[547] open (local)  a : Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV)) W A adv root
[548] open (local)  d : ℕ
[549] open (local)  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[550] open (local)  n : Ix.Cert.Aggr.Recursion.ByteNode
[551] open (local)  a : Valid l n
[552] open (local)  a : ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[553] open (local)  a : Ix.Cert.Aggr.Recursion.Accepts R.verifier l n
[554] open (local)  a : R.Good l n
[555] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n
[556] open (local)  a : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true
[557] open (local)  preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram
[558] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap rowCap kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[559] open  L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx
[560] open (local)  childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode
[561] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ
[562] open  h : Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk = true
[563] open  {Msg} : Type u_1
[564] open  {Chal} : ℕ → Type u_2
[565] open  [inst] : (i : ℕ) → Fintype (Chal i)
[566] open  {X} : Type u_3
[567] open  {W} : Type u_4
[568] open  {Y} : Type u_5
[569] open  [inst] : Fintype X
[570] open  [inst] : DecidableEq X
[571] open  [inst] : Fintype W
[572] open  [inst] : Fintype Y
[573] open  [inst] : Nonempty Y
[574] open  {Node} : Type
[575] open  {Witness} : Type
[576] open  {r} : ℕ
[577] open  {doomed} : (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript Msg Chal i → Prop
[578] open  {ε} : ℕ → ℝ
[579] open  {ε_rbr} : ℝ
[580] open  hsound : Cryptix.CertiFRI.Oracle.RbrSound r doomed ε
[581] open  hε : ∀ i < r, ε i ≤ ε_rbr
[582] open  hε0 : 0 ≤ ε_rbr
[583] open  hε_v7 : ε_rbr ≤ 3 / 4 / 2 ^ 261
[584] open  hnil : doomed 0 Cryptix.CertiFRI.Oracle.Transcript.nil
[585] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript Msg Chal i × Msg)
[586] open  extractChal : (i : ℕ) → Y → Chal i
[587] open  hExtract : ∀ (i : ℕ) (p : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[588] open  {V} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[589] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x u)
[590] open  alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y
[591] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V
[592] open  bq : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[593] open  hN : Q + bq.total ≤ 2 ^ 128
[594] open  extractNode : (X → Option Y) → Node → Option Witness
[595] open  childrenOf : (X → Option Y) → Node → List Node
[596] open  queriesOf : Node → List (X × Y)
[597] open  ValidW : Witness → Prop
[598] open  rootOf : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Node
[599] open  d : ℕ
[600] open  Accepts : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[601] open  hTreeAcc : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → Ix.Cert.Aggr.RelativizedQrom.DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d
[602] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true
[603] open  hval : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Accepts s → ∀ (n : Node) (w : Witness), extractNode s.2 n = some w → ¬ValidW w → ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬doomed i t
[604] open  [inst] : DecidablePred fun s => Accepts s ∧ ¬∃ t, Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid ValidW t
[605] open  {expectedInnerVkDigest64} : ByteArray
[606] open  {claimsBytes} : ByteArray
[607] open  {envelope} : ByteArray
[608] open  {hdr} : Ix.Cert.Whir.WhirEnvelopeHeaderV2
[609] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = Except.ok hdr
[610] open  hzkF : hdr.zk = false
[611] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[612] open (local)  hi : i < cfg.phaseTable.size
[613] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[614] open (local)  a : cfg.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[615] open (local)  D : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[616] open (local)  res : Ix.Cert.Whir.BoundVerifier.VerifiedWhirV2Envelope
[617] open (local)  a : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2With (Ix.Cert.Whir.BoundVerifierSound.qromWhirVerHop4Backend D) expectedInnerVkDigest64 claimsBytes envelope = Except.ok res
[618] open (local)  dag : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[619] open (local)  hop3Cfg : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[620] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag
[621] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag 16 349
[622] open (local)  a : cfg.dagLen = dag.size
[623] open (local)  a : cfg.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag
[624] open (local)  hi : i < dag.size
[625] open (local)  a : hop3Cfg.isValid = true
[626] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape.dagRegs
[627] open (local)  a : i < 8
[628] open (local)  j : ℕ
[629] open (local)  a : j < 7
[630] open (local)  viaBridge : Bool
[631] open (local)  t : Ix.Cert.Whir.Hop3Tier
[632] open (local)  p : Ix.Cert.Whir.Hop4Preset
[633] open (local)  hi : i < c.phaseTable.size
[634] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[635] open (local)  a : c.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[636] open  hzkT : hdr.zk = true
[637] open  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeZkWithWeightGen (Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader hdr evalPointArr targetsArr) em fun s => proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[638] open (local)  a : hdr.viaM24Bridge = false
[639] open (local)  a : hdr.viaM24Bridge = true
[640] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec cfg4a p4a vkC clC h3C tape.dagRegs
[641] open (local)  hi : i < cfg4a.phaseTable.size
[642] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChSplitU64
[643] open (local)  a : cfg4a.phaseTable[i].op = Cryptix.CertiWHIR.Hop4Air.opChMrkMergeSib1
[644] open (local)  D4a : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY
[645] open (local)  dag4a : Array Cryptix.CertiWHIR.Hop4Air.DagEntry
[646] open (local)  hop4aEnv : ByteArray
[647] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagEntriesSsa dag4a
[648] open (local)  a : Cryptix.CertiWHIR.Exec.TraceExtract.DagOutputsOutside dag4a 16 349
[649] open (local)  a : cfg4a.dagLen = dag4a.size
[650] open (local)  a : cfg4a.innerDagDigest64 = Cryptix.CertiWHIR.Hop4Air.dagDigest64With Cryptix.CertiWHIR.blake2bWhirOracle dag4a
[651] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D4a) cfg4a p4a vkC clC h3C hop4aEnv = true
[652] open (local)  hi : i < dag4a.size
[653] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg h3P vkC clC tape4a.dagRegs
[654] open (local)  {W_aux4a} : Type
[655] open (local)  [inst] : Fintype W_aux4a
[656] open (local)  eval4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[657] open (local)  targets4a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[658] open (local)  {advU4a} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[659] open (local)  _hAdvU4a : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU4a k)
[660] open (local)  {ψ04a} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a)
[661] open (local)  _hψ04a : Cryptix.CertiFRI.Qrom.IsUnitState ψ04a
[662] open (local)  {Q4a} : ℕ
[663] open (local)  {Nv4a} : ℕ
[664] open (local)  _hNv4a : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv4a
[665] open (local)  _hN4a : Q4a + Nv4a ≤ 2 ^ 128
[666] open (local)  proofOf4a : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W_aux4a → ByteArray
[667] open (local)  [inst] : DecidablePred (Cryptix.CertiWHIR.Qrom.WhirForgeTransparentGen (Ix.Cert.Aggr.RelativizedQrom.hop4aM24QromCtxForPreset hdr.preset eval4a targets4a) fun s => proofOf4a (Cryptix.CertiFRI.Qrom.verSavedAdv s))
[668] open (local)  {RestView} : Type
[669] open (local)  [inst] : Fintype RestView
[670] open (local)  {S} : ℕ
[671] open (local)  {N_RO} : ℕ
[672] open (local)  {Row} : Type
[673] open (local)  {Digest} : Type
[674] open (local)  [inst] : DecidableEq Row
[675] open (local)  [inst] : DecidableEq Digest
[676] open (local)  [inst] : Fintype Digest
[677] open (local)  [inst] : Nonempty Digest
[678] open (local)  hSb : S ≤ 2 ^ 11
[679] open (local)  _hN_RO : N_RO ≤ 2 ^ 128
[680] open (local)  fs : Fin 20 → Fin (2 ^ 23) → Cryptix.CertiFRI.P3.GoldilocksField
[681] open (local)  {xs} : Fin 520 → Cryptix.CertiFRI.P3.GoldilocksField
[682] open (local)  _hxs : Function.Injective xs
[683] open (local)  _hnz : ∀ (i : Fin 520), xs i ≠ 0
[684] open (local)  {msbCoord} : Cryptix.CertiFRI.P3.Fp5Model
[685] open (local)  _hmsb : msbCoord ≠ 0
[686] open (local)  msbWeights : Fin S → Cryptix.CertiFRI.P3.Fp5Model
[687] open (local)  γ : Cryptix.CertiFRI.P3.Fp5Model
[688] open (local)  {ρ} : Cryptix.CertiFRI.P3.Fp5Model
[689] open (local)  _hρ : ρ ≠ 0
[690] open (local)  round1ToR : (Fin (2 * 2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[691] open (local)  depth : ℕ
[692] open (local)  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[693] open (local)  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[694] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[695] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[696] open (local)  wEval : Fin (2 ^ 23) → Cryptix.CertiFRI.P3.Fp5Model
[697] open (local)  targets : Fin 20 → Cryptix.CertiFRI.P3.Fp5Model
[698] open (local)  _htargets : ∀ (c : Fin 20), targets c = ∑ a, wEval a * Cryptix.CertiFRI.P3.Fp5Model.embedHom (fs c a)
[699] open (local)  d1 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[700] open (local)  d2 : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[701] open (local)  a : d1.isV7 = true
[702] open (local)  a : d2.isV7Zk = true
[703] open (local)  {nRo} : ℕ
[704] open (local)  {unopened} : ℕ
[705] open (local)  a : nRo ≤ 2 ^ 128
[706] open (local)  a : unopened ≤ 2 ^ 64
[707] open (local)  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[708] open (local)  {L_total} : ℕ
[709] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[710] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[711] open (local)  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[712] open (local)  _hch : ch.Ok
[713] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[714] open (local)  opened : Finset (Fin L_total)
[715] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[716] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[717] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[718] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[719] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[720] open (local)  logTraceHeight : ℕ
[721] open (local)  _hlogN : 13 ≤ logTraceHeight
[722] open (local)  arities : List ℕ
[723] open (local)  numMainCols : ℕ
[724] open (local)  numLogupCols : ℕ
[725] open (local)  numCircuits : ℕ
[726] open (local)  halfQuotientSlices : ℕ
[727] open (local)  randomizerWidth : ℕ
[728] open (local)  hq1 : 1 ≤ halfQuotientSlices
[729] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[730] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[731] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[732] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[733] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[734] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[735] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[736] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[737] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb3Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[738] open (local)  a : N_RO ≤ 2 ^ 128
[739] open (local)  a : L_total ≤ 2 ^ 29
[740] open (local)  _hlogN : 12 ≤ logTraceHeight
[741] open (local)  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[742] open (local)  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)
[743] open (local)  _hopen : ch.numOpenings ≤ (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries * (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity
[744] open (local)  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch
[745] open (local)  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row
[746] open (local)  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch → ↥opened → Row
[747] open (local)  _hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth)) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[748] open (local)  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[749] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.P3.Exec.v7ZkLb4Ep1Params logTraceHeight arities numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[750] open (local)  _hN : N_RO ≤ 2 ^ 128
[751] open (local)  fs : Fin 20 → Fin (2 ^ 22) → Cryptix.CertiFRI.P3.GoldilocksField
[752] open (local)  {xs} : Fin 504 → Cryptix.CertiFRI.P3.GoldilocksField
[753] open (local)  _hnz : ∀ (i : Fin 504), xs i ≠ 0
[754] open (local)  round1ToR : (Fin (2 * 2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model) → RestView
[755] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) → Row
[756] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0))
[757] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[758] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[759] open (local)  evalPoint : Fin 22 → Cryptix.CertiFRI.P3.Fp5Model
[760] open (local)  wEval : Fin (2 ^ 22) → Cryptix.CertiFRI.P3.Fp5Model
[761] open (local)  {xs} : Fin 512 → Cryptix.CertiFRI.P3.GoldilocksField
[762] open (local)  _hnz : ∀ (i : Fin 512), xs i ≠ 0
[763] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) → Row
[764] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0))
[765] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[766] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25Params.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[767] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) → Row
[768] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0))
[769] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[770] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4V7JM23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[771] open (local)  rows : Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) → Row
[772] open (local)  opened : Finset (Fin (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0))
[773] open (local)  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[774] open (local)  _hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams.zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[775] open  {Msg} : Type
[776] open  {Chal} : ℕ → Type
[777] open  {X} : Type
[778] open  {W} : Type
[779] open  {Y} : Type
[780] open  hExtract : ∀ (i : ℕ) (P : Chal i → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE P e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => P (extractChal i y)) e
[781] open  {VU} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[782] open  hVU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (VU x u)
[783] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle VU
[784] open  hex : ∀ (D : X → Option Y) (n : Node), (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true
[785] open  {vkBytes} : ByteArray
[786] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = Except.ok ()
[787] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7Key
[788] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes = some k
[789] open  {pb} : Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof
[790] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes (envelope.extract 141 envelope.size) = some pb
[791] open  V : Cryptix.CertiFRI.Exec.Stark.Variant Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64
[792] open  hslots : k.sys.fri.numQueries + 1 ≤ slots
[793] open  r : ℕ
[794] open  {X} : Type u_1
[795] open  {W} : Type u_2
[796] open  {Y} : Type u_3
[797] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[798] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width
[799] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model fslots slots width → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[800] open  obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64
[801] open  hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiFRI.Oracle.FractionLE (fun y => obs x y = some z) (1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64))
[802] open  {V_u} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[803] open  hV : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V_u x u)
[804] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[805] open  Forge : Cryptix.CertiFRI.Qrom.COState (X × W) X Y → Prop
[806] open  [inst] : DecidablePred Forge
[807] open  hForge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Forge s → Cryptix.CertiFRI.Qrom.DbHasFlip r (Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble)) decodeChal extractChal s.2 ∨ Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2
[808] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = Except.ok ()
[809] open  {a} : Ix.Cert.Aggr.V7Child.BindingDischarge.Subject
[810] open  {before} : ByteArray
[811] open  {after} : ByteArray
[812] open  matchOk : Ix.Cert.Aggr.V7Child.BindingDischarge.matchesStatements a before after = true
[813] open  {s} : Ix.Cert.Aggr.V7Child.Checked
[814] open  {k} : Ix.Cert.Aggr.V7Child.WrapKeys
[815] open  {zk} : Bool
[816] open  {zkKey} : ByteArray
[817] open  {left} : Ix.Cert.Aggr.V7Child.ReceiptTree
[818] open  {rhs} : ByteArray
[819] open  {r} : Ix.Cert.Aggr.V7Child.EntryReceipt
[820] open  source : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[821] open  entry : r.observed s k
[822] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a left rhs r = true
[823] open (local)  i : Fin 16
[824] open  ok : a.wellFormed = true
[825] open (local)  assumed : Bool
[826] open  {h} : Aiur.Heap MultiStark.F
[827] open  {h'} : Aiur.Heap MultiStark.F
[828] open  {spec} : Ix.Cert.Aggr.V7Child.Val
[829] open  {binding} : Ix.Cert.Aggr.V7Child.Val
[830] open  {ax} : Ix.Cert.Aggr.V7Child.Val
[831] open  {validator} : Ix.Cert.Aggr.V7Child.Val
[832] open  {cls} : Ix.Cert.Aggr.V7Child.Val
[833] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.classOf s (Aiur.Value.tuple [spec, binding, ax, validator]) cls h h'
[834] open  {bytes} : Ix.Cert.Aggr.V7Child.Val
[835] open  {root} : Ix.Cert.Aggr.V7Child.Val
[836] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedCatalog s bytes root h h'
[837] open  {axioms} : Ix.Cert.Aggr.V7Child.Val
[838] open  {asm} : Ix.Cert.Aggr.V7Child.Val
[839] open  parsed : Ix.Cert.Aggr.V7Child.CatalogChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[840] open  {digest} : Ix.Cert.Aggr.V7Child.Val
[841] open  {leaves} : Ix.Cert.Aggr.V7Child.Val
[842] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[843] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.part s digest leaves h h'
[844] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.preimage s digest bytes h h'
[845] open  {os} : Ix.Cert.Aggr.V7Child.Val
[846] open  {ob} : Ix.Cert.Aggr.V7Child.Val
[847] open  {ox} : Ix.Cert.Aggr.V7Child.Val
[848] open  {ov} : Ix.Cert.Aggr.V7Child.Val
[849] open  ok : Ix.Cert.Aggr.V7Child.CatalogChecks.sameBase s (Aiur.Value.tuple [spec, binding, ax, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[850] open  loaded : Ix.Cert.Aggr.V7Child.CatalogChecks.tree s root leaves h h'
[851] open  {l} : Ix.Cert.Aggr.V7Child.PairChild
[852] open  {b} : Ix.Cert.Aggr.V7Child.PairChild
[853] open  {bind} : Ix.Cert.Aggr.ClaimsBindingV7
[854] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[855] open  {batchClaim} : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop
[856] open  {Valid} : Address → (Address → Prop) → Address → Prop
[857] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b true
[858] open  a : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[859] open  d : Ix.Cert.Aggr.V7Child.CatalogDerivation.Part
[860] open  ha : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) a.statement
[861] open  hd : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) d.statement
[862] open  ta : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim a.statement
[863] open  td : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim d.statement
[864] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.catalogStmt fun m => a.members m ∨ d.members m)
[865] open  rule : Ix.Cert.Aggr.V7Child.CatalogDerivation.LeafStep sem Valid
[866] open (local)  role : Address
[867] open (local)  S : Address → Prop
[868] open (local)  Ax : Address → Prop
[869] open (local)  a : a.members (role, S, Ax) ∨ d.members (role, S, Ax)
[870] open (local)  x : Address
[871] open (local)  a : S x
[872] open  obs : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b false
[873] open  {modeL} : Aggr.ValidatorMode Address
[874] open  {modeR} : Aggr.ValidatorMode Address
[875] open  {klass} : Address
[876] open  {SL} : Address → Prop
[877] open  {SR} : Address → Prop
[878] open  {AxL} : Address → Prop
[879] open  {AxR} : Address → Prop
[880] open  dl : modeL.isBindingDischarged = true
[881] open  dr : modeR.isBindingDischarged = true
[882] open  cl : modeL = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeL.bindingOf klass
[883] open  cr : modeR = Aggr.ValidatorMode.literalClass klass ∨ sem.LiteralClassOf modeR.bindingOf klass
[884] open  hl : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k l) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[885] open  hr : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k b) (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[886] open  tl : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeL dl SL AxL).statement
[887] open  tr : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Ix.Cert.Aggr.V7Child.CatalogDerivation.Part.member modeR dr SR AxR).statement
[888] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.literalClass klass) (fun x => SL x ∨ SR x) (fun x => False) (fun x => AxL x ∨ AxR x) (fun x => False) fun x => False)
[889] open (local)  a : SL x ∨ SR x
[890] open  {t} : Ix.Cert.Aggr.V7Child.ReceiptTree
[891] open  checked : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[892] open  {S} : Address → Prop
[893] open  {Ax} : Address → Prop
[894] open  left : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[895] open  right : bind.stmtClaimsBind (Ix.Cert.Aggr.V7Child.PairChild.wire k (Ix.Cert.Aggr.V7Child.PairChild.leaf a.role rhs)) (Aggr.AggrNodeStmt.bindingStmt a.binding)
[896] open  child : Ix.Cert.Aggr.AcceptedAggrTreeV7 Ix.Cert.Aggr.V7Child.InstalledChild bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.assumedBinding a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[897] open  valid : sem.BindingValid a.binding
[898] open  target : bind.stmtClaimsBind (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.validated a.binding) S (fun x => False) Ax (fun x => False) fun x => False)
[899] open  {catalog} : Bool
[900] open  h : Ix.Cert.Aggr.V7Child.CatalogReceipt.Observed s k zkKey zk r l b catalog
[901] open  dispatch : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[902] open  body : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[903] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k r.calls = true
[904] open  rows : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls l.envelope b.envelope = true
[905] open  left : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k l
[906] open  right : Ix.Cert.Aggr.V7Child.CatalogReceipt.childOk k b
[907] open  terminal : Ix.Cert.Aggr.V7Child.CatalogReceipt.rootOk k zkKey zk r
[908] open  ok : Ix.Cert.Aggr.V7Child.DischargeChecks.context s (Aiur.Value.tuple [spec, binding, axioms, validator]) (Aiur.Value.tuple [os, ob, ox, ov]) h h'
[909] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedBinding s bytes spec binding h h'
[910] open  parsed : Ix.Cert.Aggr.V7Child.DischargeChecks.parsedEnv s bytes (Aiur.Value.tuple [spec, binding, axioms, validator]) root asm h h'
[911] open  loaded : Ix.Cert.Aggr.V7Child.DischargeChecks.preimage s digest bytes h h'
[912] open  {vm} : Ix.Cert.Aggr.V7Child.Val
[913] open  {self} : Ix.Cert.Aggr.V7Child.Val
[914] open  {r} : Ix.Cert.Aggr.V7Child.Val
[915] open  {cs} : Ix.Cert.Aggr.V7Child.Calls
[916] open  {out} : Ix.Cert.IxVMBridge.Digest16
[917] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Links.program = true
[918] open  one : Ix.Cert.Aggr.V7Child.linkOne s.src = true
[919] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_dynamic_link" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[920] open  {calls} : Ix.Cert.Aggr.V7Child.Calls
[921] open  helpers : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Catalog.program = true
[922] open  left : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k l) (Ix.Cert.Aggr.V7Child.PairChild.wire k l) l.envelope = Except.ok ()
[923] open  right : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[924] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls l.envelope b.envelope = true
[925] open  sub : List.Sublist cs calls
[926] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_eval" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[927] open  {p} : Ix.Cert.Aggr.V7Child.EntryReceipt
[928] open  dispatchOk : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[929] open  entry : p.observed s k
[930] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dynamicLink
[931] open  terminal : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) p.statement) p.envelope = Except.ok ()
[932] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.dischargeEval
[933] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies p.calls l.envelope b.envelope = true
[934] open  {kind} : MultiStark.F
[935] open  {child} : ByteArray
[936] open  {statement} : ByteArray
[937] open  run : Ix.Cert.Aggr.V7Child.ObservedEntry s k kind child statement
[938] open  {c} : Ix.Cert.Aggr.V7Child.PairChild
[939] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[940] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Ranges.program = true
[941] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_join" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[942] open  variant : Ix.Cert.Aggr.V7Child.RangeChecks.Variant s
[943] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_leaf" [vm, self, IxVM.Refinement.digestValue out] h r h' cs
[944] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_output_range_v7" [IxVM.Refinement.digestValue out] h r h' cs
[945] open  checked : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[946] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_range_root" [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[947] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeJoin
[948] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeLeaf
[949] open  valid : Ix.Cert.Aggr.V7Child.canonicalDecoders p.calls = true
[950] open  identity : Ix.Cert.Aggr.V7Child.remainingSelection k p.statement p.calls = some Ix.Cert.Aggr.V7Child.RemainingShape.rangeRoot
[951] open  {A} : Type
[952] open  {Y} : Type u_2
[953] open  [inst] : DecidableEq Y
[954] open  {p} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[955] open  {db} : X → Option Y
[956] open  {n} : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A
[957] open  {w} : Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[958] open  read : p.read db n = some w
[959] open  {vm} : ByteArray → Prop
[960] open  {budget} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[961] open  {d} : ℕ
[962] open  {qs} : List (X × Y)
[963] open  {credit} : ℕ
[964] open  passed : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries budget db n d = some (qs, credit)
[965] open  valid : ∀ (m : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children n m → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm m.mode (p.layer m)
[966] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree (Bool × Ix.Cert.Aggr.V7Child.ReceiptTree.Layer)
[967] open  full : Ix.Cert.Aggr.V7Child.ReceiptTree.Full p.children n d
[968] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen p.read p.next db n d = some rose
[969] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Valid s k zkKey vm) rose
[970] open  {run} : ByteArray → Prop
[971] open  {x} : Ix.Cert.Aggr.V7Child.ReceiptTree
[972] open  source : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[973] open  ok : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey zk t = true
[974] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k run t
[975] open  {p} : List ℕ
[976] open  found : t.atPath p = some x
[977] open  t : Ix.Cert.Aggr.V7Child.ReceiptTree
[978] open  {N} : Type
[979] open  {read} : (X → Option Y) → N → Option W
[980] open  {next} : (X → Option Y) → N → List N
[981] open  {valid} : W → Prop
[982] open  {n} : N
[983] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree W
[984] open  key : N → Bool × Ix.Cert.Aggr.V7Child.PairChild
[985] open  project : W → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[986] open  localOk : ∀ (i : N) (w : W), read db i = some w → valid w → (project w).output = (key i).2 ∧ List.map key (next db i) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey vm (key i).1 (project w)
[987] open  depth : Ix.Cert.Aggr.V7Child.ReceiptTree.Full (next db) n d
[988] open  extracted : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[989] open  good : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree.AllValid valid rose
[990] open  {T} : Type
[991] open  {read} : (X → Option Y) → N → Option T
[992] open  {rose} : Ix.Cert.Aggr.RelativizedQrom.ExtractedTree T
[993] open  {valid} : T → Prop
[994] open  found : Ix.Cert.Aggr.RelativizedQrom.extractFromDbGen read next db n d = some rose
[995] open  localOk : ∀ (m : N), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached (next db) n m → ∀ (w : T), read db m = some w → valid w
[996] open  next : (X → Option Y) → N → List N
[997] open  queries : N → List (X × Y)
[998] open  budget : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[999] open  db : X → Option Y
[1000] open  n : N
[1001] open  {mode} : Bool
[1002] open  {key} : ByteArray
[1003] open  {wire} : ByteArray
[1004] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[1005] open  {leafEnv} : ByteArray
[1006] open  {rootEnv} : ByteArray
[1007] open  {claim} : Ix.Claim
[1008] open  path : Ix.Cert.Aggr.V7Child.WrapTrace s k leafEnv n statement
[1009] open  leafOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false k.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim) leafEnv = Except.ok ()
[1010] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[1011] open  {k} : Ix.Cert.Aggr.V7Child.Val
[1012] open  {vmVk} : Ix.Cert.Aggr.V7Child.Val
[1013] open  {selfVk} : Ix.Cert.Aggr.V7Child.Val
[1014] open  {slot} : MultiStark.F
[1015] open  {vi} : ℕ
[1016] open  {ai} : ℕ
[1017] open  {allowed} : Ix.Cert.IxVMBridge.Digest16
[1018] open  canon : Ix.Cert.Aggr.V7Child.canonicalDecoders calls = true
[1019] open  sub : ∀ c ∈ cs, c ∈ calls
[1020] open  child : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k, Aiur.Value.field slot, vmVk, selfVk, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h r h' cs
[1021] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[1022] open  entry : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) MultiStark.aggregateV7Entry [IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 statement))] [] (Aiur.Value.tuple []) h calls
[1023] open  identity : Ix.Cert.Aggr.V7Child.catalogIdentity k calls = true
[1024] open  {left} : Ix.Cert.Aggr.V7Child.PairChild
[1025] open  {right} : Ix.Cert.Aggr.V7Child.PairChild
[1026] open  leftOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left) (Ix.Cert.Aggr.V7Child.PairChild.wire k left) left.envelope = Except.ok ()
[1027] open  rightOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right) (Ix.Cert.Aggr.V7Child.PairChild.wire k right) right.envelope = Except.ok ()
[1028] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left.envelope right.envelope = true
[1029] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.catalogName catalog) [vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[1030] open  {vk} : ByteArray
[1031] open  {key} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1032] open  ok : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some key
[1033] open  {xs} : List MultiStark.F
[1034] open  {v} : Ix.Cert.Aggr.V7Child.Val
[1035] open  ok : Ix.Cert.Aggr.V7Child.decoderWords h v = some xs
[1036] open  identity : Ix.Cert.Aggr.V7Child.dischargeIdentity k calls = true
[1037] open  {kind} : Aggr.ChildKind
[1038] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Discharge.program = true
[1039] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_discharge_binding" [Ix.Cert.Aggr.V7Child.natV kind.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[1040] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk wire env = Except.ok ()
[1041] open  {vmAddr} : Ix.Cert.Aggr.V7Child.Val
[1042] open  {selfAddr} : Ix.Cert.Aggr.V7Child.Val
[1043] open  {vmKey} : ByteArray
[1044] open  {selfKey} : ByteArray
[1045] open  {childEnv} : ByteArray
[1046] open  {vmIdx} : ℕ
[1047] open  {aggrIdx} : ℕ
[1048] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) childEnv = Except.ok ()
[1049] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx statement) rootEnv = Except.ok ()
[1050] open  wire : Ix.Cert.Aggr.V7Child.carriesBody cs childEnv = true
[1051] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[1052] open  {ctx} : Ix.Cert.Aggr.V7Child.Checked
[1053] open  ok : Ix.Cert.Aggr.V7Child.linkOne ctx.src = true
[1054] open  {left'} : Ix.Cert.Aggr.V7Child.PairChild
[1055] open  {right'} : Ix.Cert.Aggr.V7Child.PairChild
[1056] open  leftOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k left') (Ix.Cert.Aggr.V7Child.PairChild.wire k left') left'.envelope = Except.ok ()
[1057] open  rightOk' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k right') (Ix.Cert.Aggr.V7Child.PairChild.wire k right') right'.envelope = Except.ok ()
[1058] open  wire' : Ix.Cert.Aggr.V7Child.carriesPairBodies calls left'.envelope right'.envelope = true
[1059] open  identity : Ix.Cert.Aggr.V7Child.pairIdentity k calls = true
[1060] open  {lk} : Aggr.ChildKind
[1061] open  {rk} : Aggr.ChildKind
[1062] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Pair.program = true
[1063] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName mode) [Ix.Cert.Aggr.V7Child.natV lk.code, Ix.Cert.Aggr.V7Child.natV rk.code, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed)), IxVM.Refinement.digestValue out] h r h' cs
[1064] open  {leftKind} : MultiStark.F
[1065] open  {rightKind} : MultiStark.F
[1066] open  {m} : Aiur.Heap MultiStark.F
[1067] open  {d} : Ix.Cert.Aggr.V7Child.Val
[1068] open  {e} : Ix.Cert.Aggr.V7Child.Val
[1069] open  {left} : List MultiStark.F
[1070] open  {right} : List MultiStark.F
[1071] open  {cs₀} : Ix.Cert.Aggr.V7Child.Calls
[1072] open  {cs₁} : Ix.Cert.Aggr.V7Child.Calls
[1073] open  rows : Ix.Cert.Aggr.V7Child.pairRows calls = some (left, right)
[1074] open  sub : List.Sublist (cs₀ ++ cs₁) calls
[1075] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field leftKind, Aiur.Value.field 0, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] h d m cs₀
[1076] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [Aiur.Value.field rightKind, Aiur.Value.field 1, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed] m e h' cs₁
[1077] open  {structural} : Bool
[1078] open  {lk} : MultiStark.F
[1079] open  {rk} : MultiStark.F
[1080] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.pairName structural) [Aiur.Value.field lk, Aiur.Value.field rk, vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[1081] open  {a} : Ix.Cert.Aggr.V7Child.PairChild
[1082] open  {d} : Ix.Cert.Aggr.V7Child.PairChild
[1083] open  {a'} : Ix.Cert.Aggr.V7Child.PairChild
[1084] open  {b'} : Ix.Cert.Aggr.V7Child.PairChild
[1085] open  {c'} : Ix.Cert.Aggr.V7Child.PairChild
[1086] open  {d'} : Ix.Cert.Aggr.V7Child.PairChild
[1087] open  okA : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a) (Ix.Cert.Aggr.V7Child.PairChild.wire k a) a.envelope = Except.ok ()
[1088] open  okB : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b) (Ix.Cert.Aggr.V7Child.PairChild.wire k b) b.envelope = Except.ok ()
[1089] open  okC : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c) (Ix.Cert.Aggr.V7Child.PairChild.wire k c) c.envelope = Except.ok ()
[1090] open  okD : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d) (Ix.Cert.Aggr.V7Child.PairChild.wire k d) d.envelope = Except.ok ()
[1091] open  wire : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true
[1092] open  okA' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k a') (Ix.Cert.Aggr.V7Child.PairChild.wire k a') a'.envelope = Except.ok ()
[1093] open  okB' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k b') (Ix.Cert.Aggr.V7Child.PairChild.wire k b') b'.envelope = Except.ok ()
[1094] open  okC' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k c') (Ix.Cert.Aggr.V7Child.PairChild.wire k c') c'.envelope = Except.ok ()
[1095] open  okD' : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false (Ix.Cert.Aggr.V7Child.PairChild.key k d') (Ix.Cert.Aggr.V7Child.PairChild.wire k d') d'.envelope = Except.ok ()
[1096] open  wire' : Ix.Cert.Aggr.V7Child.carriesQuadBodies calls a'.envelope b'.envelope c'.envelope d'.envelope = true
[1097] open  identity : Ix.Cert.Aggr.V7Child.quadIdentity k calls = true
[1098] open  {cs₂} : Ix.Cert.Aggr.V7Child.Calls
[1099] open  {cs₃} : Ix.Cert.Aggr.V7Child.Calls
[1100] open  {h₀} : Aiur.Heap MultiStark.F
[1101] open  {h₁} : Aiur.Heap MultiStark.F
[1102] open  {h₂} : Aiur.Heap MultiStark.F
[1103] open  {h₃} : Aiur.Heap MultiStark.F
[1104] open  {h₄} : Aiur.Heap MultiStark.F
[1105] open  {k₀} : Ix.Cert.Aggr.V7Child.Val
[1106] open  {k₁} : Ix.Cert.Aggr.V7Child.Val
[1107] open  {k₂} : Ix.Cert.Aggr.V7Child.Val
[1108] open  {k₃} : Ix.Cert.Aggr.V7Child.Val
[1109] open  {d₀} : Ix.Cert.Aggr.V7Child.Val
[1110] open  {d₁} : Ix.Cert.Aggr.V7Child.Val
[1111] open  {d₂} : Ix.Cert.Aggr.V7Child.Val
[1112] open  {d₃} : Ix.Cert.Aggr.V7Child.Val
[1113] open  sub : List.Sublist (cs₀ ++ (cs₁ ++ (cs₂ ++ cs₃))) calls
[1114] open  child₀ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₀, Aiur.Value.field 0, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₀ d₀ h₁ cs₀
[1115] open  child₁ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₁, Aiur.Value.field 1, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₁ d₁ h₂ cs₁
[1116] open  child₂ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₂, Aiur.Value.field 2, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₂ d₂ h₃ cs₂
[1117] open  child₃ : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) Ix.Cert.Aggr.V7Child.dispatch [k₃, Aiur.Value.field 3, vm, self, Ix.Cert.Aggr.V7Child.natV ↑k.vmIdx, Ix.Cert.Aggr.V7Child.natV ↑k.aggrIdx, IxVM.Refinement.digestValue (IxVM.Refinement.packDigest (Address.b2m16 k.allowed))] h₃ d₃ h₄ cs₃
[1118] open  checked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.Quad.program = true
[1119] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) (Ix.Cert.Aggr.V7Child.quadName structural) [vmAddr, selfAddr, Ix.Cert.Aggr.V7Child.natV vi, Ix.Cert.Aggr.V7Child.natV ai, IxVM.Refinement.digestValue allowed, IxVM.Refinement.digestValue out] h r h' cs
[1120] open  {childAllowed} : ByteArray
[1121] open  {childStatement} : ByteArray
[1122] open  childOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false selfKey (Ix.Cli.PureStarkVerifier.aggrClaimsBytes childAllowed aggrIdx childStatement) childEnv = Except.ok ()
[1123] open  ob : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 1 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[1124] open  identity : Ix.Cert.Aggr.V7Child.remainingIdentity k statement calls = true
[1125] open  {tag} : Ix.Cert.Aggr.V7Child.RemainingShape
[1126] open  selected : Ix.Cert.Aggr.V7Child.remainingSelection k statement calls = some tag
[1127] open  {zk'} : Bool
[1128] open  {key'} : ByteArray
[1129] open  {allowed'} : ByteArray
[1130] open  {statement'} : ByteArray
[1131] open  {idx'} : Ix.Cert.Aggr.V7Child.EntryIndex
[1132] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) rootEnv = Except.ok ()
[1133] open  other : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk' key' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed' (↑idx') statement') rootEnv = Except.ok ()
[1134] open  dispatchChecked : Ix.Cert.Aggr.V7Child.checkFns s.src Ix.Cert.Aggr.V7Child.PairDispatch.program = true
[1135] open  wire : Ix.Cert.Aggr.V7Child.carriesPairBodies r.calls left.envelope right.envelope = true
[1136] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) r.statement) r.envelope = Except.ok ()
[1137] open  rootOk : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else k.selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes k.allowed (↑k.aggrIdx) statement) env = Except.ok ()
[1138] open  controller : List.any calls (Ix.Cert.Aggr.V7Child.matchesQuad k structural statement) = true
[1139] open  identity : Ix.Cert.Aggr.V7Child.wrapIdentity k kind statement calls = true
[1140] open  wire : Ix.Cert.Aggr.V7Child.carriesBody calls child = true
[1141] open  {k} : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1142] open  key : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[1143] open  check : Ix.Cert.MultiStark.ConsumerKeyCheck.consumerKeyOnlyCheckAuto Ix.Cli.BatchVerifier.ixvmClaimLength vk = true
[1144] open  agree : Ix.Cert.Aggr.V7DirectKey.checkAgreement vk = true
[1145] open  k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key
[1146] open  a : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k
[1147] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim) env = Except.ok ()
[1148] open (local)  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[1149] open (local)  hi : i < pb.batch.proofs.size
[1150] open  n : ℕ
[1151] open  {p} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
[1152] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) p
[1153] open  {pb} : Ix.Cert.Aggr.V7DirectReceipt.Batch
[1154] open  pre : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble
[1155] open  count : pb.batch.proofs.size = pb.batch.preamble.headers.size
[1156] open  γ : Cryptix.CertiFRI.P3.GoldilocksExt5
[1157] open  hi : i < pb.batch.proofs.size
[1158] open  {row} : Array Cryptix.CertiFRI.P3.Goldilocks
[1159] open  capacity : 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[1160] open  fold : Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row]
[1161] open  size : row.size = 18
[1162] open  pre : Ix.Cert.MultiStark.V7PureVerifier.v7BatchPreambleOk false 0 0 k.sys pb = true
[1163] open  bounds : Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble
[1164] open  vk : ByteArray
[1165] open  idx : ℕ
[1166] open  out : X × W → Ix.Claim × ByteArray
[1167] open  Run : Ix.Claim → ByteArray → Prop
[1168] open  [inst] : DecidablePred (Ix.Cert.Aggr.V7DirectReceipt.Forged vk idx out Run)
[1169] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[1170] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → k.sys.fri.numQueries + 1 ≤ slots
[1171] open  {U} : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
[1172] open  hU : ∀ (x : X) (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (U x u)
[1173] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle U
[1174] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) (out s.1).2 = Except.ok () → ¬Run (out s.1).1 (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes idx (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp idx (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[1175] open  {ChildVerify} : ByteArray → ByteArray → Prop
[1176] open  hLeafStep : ∀ (b : Address) (Ax : Address → Prop) (leaf : Ix.Cert.Aggr.HashAcyclicity.OrderedLeaf Address), (∀ (x : Address), leaf.S x → sem.Checked b Ax (fun x => False) (fun x => False) x) → (∀ (x y : Address), leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) → (∀ (a : Address), leaf.A a → Valid b Ax a) → ∀ (s : Address), leaf.S s → Valid b Ax s
[1177] open  {members} : Address × (Address → Prop) × (Address → Prop) → Prop
[1178] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1179] open (local)  b : Address
[1180] open (local)  a : members (b, S, Ax)
[1181] open  {mode} : Aggr.ValidatorMode Address
[1182] open  hDis : mode.isBindingDischarged = true
[1183] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1184] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Cryptix.CertiFRI.P3.Fp5Model Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1185] open  t : Ix.Cert.Aggr.AcceptedAggrTreeV7 ChildVerify bind sem batchClaim rootStmt
[1186] open (local)  a : Ix.Cert.Aggr.stmtIsUnlinkedV7 rootStmt
[1187] open (local)  vp : Ix.Cert.Aggr.VerifiedChildProofV7 ChildVerify
[1188] open (local)  a : vp ∈ t.childProofs
[1189] open  {sem} : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1190] open  hWf : WellFounded fun y x => sem.Dep x y
[1191] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → Valid b Ax y) → Valid b Ax x
[1192] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.catalogStmt members)
[1193] open  b : Address
[1194] open  S : Address → Prop
[1195] open  Ax : Address → Prop
[1196] open  a : members (b, S, Ax)
[1197] open  x : Address
[1198] open  a : S x
[1199] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S (fun x => False) Ax (fun x => False) fun x => False)
[1200] open  {α} : Type
[1201] open  {β} : Type
[1202] open  {accepts} : Ix.DynamicLink.TraceRelation
[1203] open  {s} : Ix.DynamicLink.DynamicLinkStatement
[1204] open  hDLTrace : sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[1205] open  {encode} : α → β → Array UInt64
[1206] open  {R} : α → β → Prop
[1207] open  {x} : α
[1208] open  {y} : β
[1209] open  hEnc : encode x y = s.expectedMultiStarkClaim
[1210] open  hBridge : Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R
[1211] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.dynamicLinkStmt s)
[1212] open  {Valid} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[1213] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x
[1214] open  {b} : Address
[1215] open  {Linked} : Ix.DynamicLink.LinkedCircuitEntry → Prop
[1216] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim (Aggr.AggrNodeStmt.checkEnv (Aggr.ValidatorMode.linked b) S (fun x => False) Ax (fun x => False) Linked)
[1217] open  prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram
[1218] open  compiled : Aiur.Optimized.ModulesArtifact prepared
[1219] open  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
[1220] open  {cfg} : Aiur.Optimized.Depth.Config
[1221] open  certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg
[1222] open  bits : cfg.bits ≤ 24
[1223] open  {id} : String → Except String ℕ
[1224] open  plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id
[1225] open  activated : plan.WellFormedActivation
[1226] open  {entry} : Aiur.Modules.Selection MultiStark.aggregateProgram prepared.environment.assembly.instances
[1227] open  selected : prepared.find? Ix.Cert.Aggr.ixAggrEntry = some entry
[1228] open  {rom} : Aiur.WidthROM Ix.Cert.MultiStark.Fp
[1229] open  ivlsOf : ℕ → List (ℕ × ℕ)
[1230] open  hdisj : ∀ (w : ℕ), Ix.Cert.MultiStark.DisjointIntervals (ivlsOf w)
[1231] open  hrom_lt : ∀ (w : ℕ), ∑ x, (List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
[1232] open  hmemseg : ∀ (w : ℕ) (x : Ix.Cert.MultiStark.Fp), ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x)) rom.entries).length - ↑(List.filter (fun e => decide (e.2.length = w ∧ e.1 = x - 1)) rom.entries).length + Ix.Cert.MultiStark.memsegBoundary (ivlsOf w) x = 0
[1233] open  allowedDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1234] open  outClaimDig : Fin 8 → Ix.Cert.MultiStark.Fp
[1235] open  {result} : Aiur.Value Ix.Cert.MultiStark.Fp
[1236] open  {wires} : List (Aiur.WireValue Ix.Cert.MultiStark.Fp)
[1237] open  {output} : Aiur.WireValue Ix.Cert.MultiStark.Fp
[1238] open  signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1239] open  {root} : Aiur.Circuit.Message Ix.Cert.MultiStark.Fp
[1240] open  rooted : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[1241] open  outside : root.channel ∉ cfg.names
[1242] open  rows : List (Aiur.Circuit.Row Ix.Cert.MultiStark.Fp)
[1243] open  hrows_len : rows.length ≤ 2 ^ 39
[1244] open  inspected : List (Option (Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp)))
[1245] open  hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM rom) root = Except.ok ()
[1246] open  hinsp : List.mapM (plan.inspectRow (Aiur.Circuit.Erasure.rawROM rom)) rows = Except.ok inspected
[1247] open  hdem_lt : (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order
[1248] open  provWeight : Aiur.Circuit.RuleClaims (Aiur.Circuit.Message Ix.Cert.MultiStark.Fp) → Ix.Cert.MultiStark.Fp
[1249] open  hbal : ∀ claim ∈ Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected), (List.map provWeight (List.filter (fun r => decide (r.1 = claim)) (Aiur.Optimized.Grouping.activeRules inspected))).sum = ↑(List.countP (fun x => decide (x = claim)) (Aiur.Circuit.Balance.required (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c)) root (Aiur.Optimized.Grouping.activeRules inspected)))
[1250] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues [Ix.Cert.MultiStarkRefinement.digest8SourceValue allowedDig, Ix.Cert.MultiStarkRefinement.digest8SourceValue outClaimDig])
[1251] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some result
[1252] open  {rootStmt} : Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry
[1253] open  t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt
[1254] open (local)  c : Aiur.Generic.SourceSemantics.Call MultiStark.F
[1255] open (local)  a : c ∈ calls
[1256] open (local)  v : Aiur.SourceValue MultiStark.F
[1257] open (local)  a : v ∈ c.args
[1258] open (local)  n : ℕ
[1259] open (local)  a : 21 ≤ n
[1260] open  {γ} : Type
[1261] open  {δ} : Type
[1262] open  {ε} : Type
[1263] open  {κ} : Type
[1264] open  {ι} : Type
[1265] open  {sem} : Aggr.AggrSemantics α β γ δ ε κ ι
[1266] open  {batchClaim} : ℕ → Aggr.ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop
[1267] open  {mode} : Aggr.ValidatorMode δ
[1268] open  {S0} : α → Prop
[1269] open  {A0} : α → Prop
[1270] open  {Ax0} : β → Prop
[1271] open  {S1} : α → Prop
[1272] open  {A1} : α → Prop
[1273] open  {Ax1} : β → Prop
[1274] open  {S2} : α → Prop
[1275] open  {A2} : α → Prop
[1276] open  {Ax2} : β → Prop
[1277] open  {S3} : α → Prop
[1278] open  {A3} : α → Prop
[1279] open  {Ax3} : β → Prop
[1280] open  {Sout} : α → Prop
[1281] open  {Aout} : α → Prop
[1282] open  {AxOut} : β → Prop
[1283] open  hUnl : mode.isLinked = false
[1284] open  d0 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S0 A0 Ax0 (fun x => False) fun x => False)
[1285] open  d1 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S1 A1 Ax1 (fun x => False) fun x => False)
[1286] open  d2 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S2 A2 Ax2 (fun x => False) fun x => False)
[1287] open  d3 : Ix.Cert.Aggr.AggrDerivation21 sem batchClaim (Aggr.AggrNodeStmt.checkEnv mode S3 A3 Ax3 (fun x => False) fun x => False)
[1288] open  hFlat : Ix.Cert.Aggr.QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1289] open  hAx4 : Ix.Cert.Aggr.AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut
[1290] open (local)  a : β
[1291] open (local)  x : α
[1292] open (local)  a : A0 x ∨ A1 x ∨ A2 x ∨ A3 x
[1293] open (local)  a : ¬Aout x
[1294] open (local)  a : Aggr.ValidatorMode.bindingCond sem.BindingValid mode
[1295] open  hStruct : Ix.Cert.Aggr.QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout
[1296] open  {elabClaimBytes} : ByteArray
[1297] open  {targetClaimBytes} : ByteArray
[1298] open  {srcBytes} : ByteArray
[1299] open  {importBundle?} : Option Ix.Frontend.VerifyElabV1.ImportBundleV1
[1300] open  {targetConstName?} : Option Ix.Name
[1301] open  {surfaceMatches} : Array (Ix.Name × Array Ix.Frontend.ImportManifest.SurfaceMatchArm)
[1302] open  {adviceMap} : List (Ixon.Univ × Ixon.Univ)
[1303] open  {maxMinor?} : Option UInt8
[1304] open  {expectedBinding?} : Option AddressV1
[1305] open  {expectedSpec?} : Option AddressV1
[1306] open  {allowedAxiomSets} : Array AddressV1
[1307] open  {link} : Ix.Frontend.VerifyElabV1.PairedElabLinkV1
[1308] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? expectedBinding? expectedSpec? allowedAxiomSets = Except.ok link
[1309] open (local)  ax : AddressV1
[1310] open (local)  a : ctx.axioms = some ax
[1311] open (local)  rtDig : AddressV1
[1312] open (local)  a : link.elabResult.roleTableDigest? = some rtDig
[1313] open  {expectedSpec} : AddressV1
[1314] open  {expectedBinding} : AddressV1
[1315] open  h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1Pinned elabClaimBytes targetClaimBytes srcBytes expectedSpec expectedBinding importBundle? targetConstName? surfaceMatches adviceMap maxMinor? allowedAxiomSets = Except.ok link
[1316] open  {claimBytes} : ByteArray
[1317] open  {res} : Ix.Frontend.VerifyElabV1.VerifiedElabV1
[1318] open  h : Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1 claimBytes srcBytes importBundle? targetConstName? surfaceMatches adviceMap maxMinor? = Except.ok res
[1319] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk wire env = Except.ok ()
[1320] open  {a} : Ix.Claim
[1321] open  {b} : Ix.Claim
[1322] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx a) env = Except.ok ()
[1323] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx b) env = Except.ok ()
[1324] open  {vk'} : ByteArray
[1325] open  {a} : ByteArray
[1326] open  {x} : ByteArray
[1327] open  {c} : Ix.Claim
[1328] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes i c) env = Except.ok ()
[1329] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk' (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a j x) env = Except.ok ()
[1330] open  hLeaf : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) leafEnv = Except.ok ()
[1331] open  hRoot : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk (if zk = true then zkKey else selfKey) (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx claim.ser) rootEnv = Except.ok ()
[1332] open  {b} : ByteArray
[1333] open  {y} : ByteArray
[1334] open  ha : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a idx x) env = Except.ok ()
[1335] open  hb : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes b idx y) env = Except.ok ()
[1336] open  {allowed} : ByteArray
[1337] open  {narrow} : ByteArray
[1338] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) = Except.ok narrow
[1339] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk narrow env = Except.ok hdr
[1340] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) env = Except.ok hdr
[1341] open  {ys} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1342] open  hx : Cryptix.CertiFRI.P3.Wire.decodeClaims x = some xs
[1343] open  hy : Cryptix.CertiFRI.P3.Wire.decodeClaims y = some ys
[1344] open  h1 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 x = Except.ok narrow
[1345] open  h2 : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 y = Except.ok narrow
[1346] open  T : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1347] open  hshape : Ix.Cert.Security.IxVm2p23_4096ShShape sys B
[1348] open  hbal : Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order B sys = true
[1349] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true
[1350] open  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1351] open  hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[1352] open  hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[1353] open  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1354] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1355] open  key : Cryptix.CertiFRI.P3.Wire.Key
[1356] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk key = true
[1357] open  hsys : key.toPinnedSystem = some sys
[1358] open  hshape : Ix.Cert.Security.IxVmC2p23_4096ShShape sys B
[1359] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Ix.Cert.MultiStark.BatchLogDeg23.batchPinnedPrunedSpongeAcceptsLogDeg23 s₀ (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod B (attempt d a).batch.preamble
[1360] open  {proofBytes} : ByteArray
[1361] open  h : Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23 vkBytes claimsBytes proofBytes = true
[1362] open (local)  hdr : Cryptix.CertiFRI.Stark.ShardHeader Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1363] open (local)  a : hdr ∈ pb.batch.preamble.headers
[1364] open (local)  pos : ℕ
[1365] open (local)  a : pos < (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length
[1366] open (local)  a : k ∈ hdr.logDegrees
[1367] open (local)  p : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest) (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest)
[1368] open (local)  a : p ∈ pb.batch.proofs
[1369] open (local)  a : k ∈ p.logDegrees
[1370] open  {profile} : String
[1371] open  {claims} : ByteArray
[1372] open  {proof} : ByteArray
[1373] open  {fixed} : ByteArray
[1374] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile key claims proof = true
[1375] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile key fixed = true
[1376] open (local)  {A} : Type
[1377] open (local)  {Att} : Type
[1378] open (local)  verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[1379] open (local)  adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[1380] open (local)  attempt : Cryptix.CertiFRI.P3.Digest × A → Att
[1381] open (local)  out : (Cryptix.CertiFRI.P3.Digest × A) × Bool
[1382] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome [] out l
[1383] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.Encoding.keyedDigest x = y
[1384] open (local)  G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest
[1385] open (local)  compactBytes : ByteArray
[1386] open (local)  W : ℕ
[1387] open (local)  a : ∀ (vk : ByteArray), (adv vk).QueryBound Q
[1388] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) W
[1389] open (local)  output : A → ByteArray × ByteArray
[1390] open  h : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile key claims proof = true
[1391] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyChecks true profile key fixed = true
[1392] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv) attempt).Outcome [] out l
[1393] open (local)  a : ∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → Cryptix.CertiFRI.P3.keyedBlake3 x = y
[1394] open  {k} : Cryptix.CertiFRI.P3.Wire.ZkKey
[1395] open  {sys} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1396] open  {T} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1397] open  hk : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile key = true
[1398] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeZkKey key = some k
[1399] open  hsys : k.toSystem = some sys
[1400] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true
[1401] open  hRoot : k.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sys T]
[1402] open  bs : ByteArray
[1403] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[1404] open (local)  fixed : ByteArray
[1405] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced" vkBytes fixed = true
[1406] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned bs = true
[1407] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true
[1408] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true
[1409] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact" vkBytes fixed = true
[1410] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true
[1411] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "balanced-lb5" vkBytes = true
[1412] open (local)  k : Cryptix.CertiFRI.P3.Wire.Key
[1413] open (local)  sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[1414] open (local)  T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[1415] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some k
[1416] open (local)  a : k.toSystem = some sys
[1417] open (local)  a : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1418] open (local)  a : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1419] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "balanced-lb5" vkBytes fixed = true
[1420] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true
[1421] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk "compact-lb5" vkBytes = true
[1422] open (local)  a : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false "compact-lb5" vkBytes fixed = true
[1423] open  h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned bs = true
[1424] open  {key} : Cryptix.CertiFRI.P3.Wire.Key
[1425] open  hbase : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
[1426] open  hplain : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
[1427] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[1428] open  hs : (Ix.Cert.MultiStark.Pinned.templateKey key).toPinnedSystem = some sys
[1429] open  hbl : key.params.logBlowup = 2
[1430] open  hqn : 128 ≤ key.params.numQueries
[1431] open  hqpow : key.params.queryPowBits = 20
[1432] open (local)  d : Cryptix.CertiFRI.P3.Digest
[1433] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key d)) claimsBytes proofBytes maxLogDeg? = true
[1434] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk) W
[1435] open (local)  output : A → ByteArray × ByteArray × ByteArray
[1436] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes proofBytes = true
[1437] open  hpb : MultiStark.V7.PureVerifierV7.decodeV7ProofBytes proofBytes = some pb
[1438] open  hO : ∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V_u
[1439] open  hacc : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true
[1440] open  {k} : MultiStark.V7.PureVerifierV7.DecodedV7ZkKey
[1441] open  hvk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey vkBytes = some k
[1442] open  {P} : Cryptix.CertiFRI.P3.Exec.V6ZkParams
[1443] open  {L_total} : ℕ
[1444] open  pub : Cryptix.CertiFRI.P3.Exec.V6ZkPublic Cryptix.CertiFRI.P3.Fp5Model P
[1445] open  ch : Cryptix.CertiFRI.P3.Exec.V6ZkChallenges Cryptix.CertiFRI.P3.Fp5Model P
[1446] open  hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card
[1447] open  hch : ch.Ok
[1448] open  w : Cryptix.CertiFRI.P3.Exec.V6ZkWitness Cryptix.CertiFRI.P3.Fp5Model P pub ch
[1449] open  opened : Finset (Fin L_total)
[1450] open  leafRows : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P → Fin L_total → Row
[1451] open  openedRowsOf : Cryptix.CertiFRI.P3.Exec.V6ZkAlgView Cryptix.CertiFRI.P3.Fp5Model P ch → ↥opened → Row
[1452] open  hOpenedMatch : ∀ (rand : Cryptix.CertiFRI.P3.Exec.V6ZkProverRand Cryptix.CertiFRI.P3.Fp5Model P) (i : ↥opened), leafRows rand ↑i = openedRowsOf (Cryptix.CertiFRI.P3.Exec.v6ZkRealAlgProver pub ch w rand) i
[1453] open  D : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64) Bool
[1454] open  hD : ∀ (v : Cryptix.CertiFRI.P3.Exec.V6ZkView Cryptix.CertiFRI.P3.Fp5Model P ch L_total Row Cryptix.Merkle.Blake2b8Way.Salt64 Cryptix.CertiFRI.P3.Digest64 opened), (D v).QueryBound N_RO
[1455] open  {Pf} : Cryptix.CertiFRI.Stark.Profile
[1456] open  {pre} : Cryptix.CertiFRI.Stark.Preset
[1457] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfileStrict false profile = some Pf
[1458] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre
[1459] open  L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[1460] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key
[1461] open  hsys : key.toSystem = some sys
[1462] open  hk : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
[1463] open  hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true
[1464] open  hRoot : key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]
[1465] open  L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T
[1466] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytes claims proof = true
[1467] open  hk : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytes fixed = true
[1468] open  hfixed : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some T
[1469] open  env : Ix.Environment
[1470] open  roots : List Ix.Name
[1471] open  sub : Ix.Environment
[1472] open  ixe : Ixon.Env
[1473] open  failures : Ix.Cert.Failures
[1474] open  t : Ix.Kernel.RoleTable
[1475] open  envQ : Ix.Kernel.Env Ix.Kernel.Mode.source
[1476] open  a : Ix.Kernel.Reader.defaultTable = Except.ok t
[1477] open  a : Ix.Cert.SourceAcceptsQ Ix.Cert.blocksOf env roots sub ixe t envQ
[1478] open  a : Ix.Cert.compileReport env = Except.ok (ixe, failures)
[1479] open  a : Ix.Cert.NoFailure failures sub
[1480] open  a : Ix.Cert.PublishedRolesBound t ixe
[1481] open  a : Ix.Cert.PublishedAgree ixe
[1482] open  a : Ix.Cert.EvidenceCheck.EvidenceAgrees t ixe
[1483] open  a : Ix.Cert.RoleClosure.RoleEvidenceChecks
[1484] open (local)  n : Ix.Name
[1485] open (local)  ci : Ix.ConstantInfo
[1486] open (local)  a : sub.consts.get? n = some ci
[1487] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.source
[1488] open (local)  a : c ∈ envQ.consts
[1489] open (local)  e : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1490] open (local)  a : Ix.Cert.readingAt ixe t cx c = some e
[1491] open (local)  V : Type w
[1492] open (local)  [inst] : Ix.Kernel.SetTheory V
[1493] open (local)  M : Ix.Kernel.Cached.StrongModel V envA
[1494] open (local)  t : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[1495] open (local)  a : Ix.Cert.readingAt ixe t✝ cx c = some t
[1496] open (local)  φ : Ix.Kernel.LevelParam → ℕ
[1497] open (local)  ρ : Ix.Kernel.BVarIdx → V
[1498] open (local)  a : (n, ci) ∈ sub.consts.toList
[1499] open (local)  a : Ix.Cert.quotientKey ixe t n ≠ Ix.Kernel.sorryAxName
[1500] open (local)  a : (Ix.Cert.quotientKey ixe t n).isCompilerTrust = false
[1501] open  {k₀} : Cryptix.CertiFRI.P3.Wire.Key
[1502] open  hk₀ : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k₀
[1503] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k₀ = true
[1504] open  hfix : Ix.Cert.MultiStark.Pinned.noFixedOk k₀ = false
[1505] open  hsh : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB k₀ = true
[1506] open  hks : (Ix.Cert.MultiStark.Pinned.templateKey k₀).toPinnedSystem = some sys
[1507] open  hw : Cryptix.CertiFRI.Stark.Model.keyWeight sys ≤ 32768
[1508] open  {Pub} : Type
[1509] open  {argsOf} : Pub → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[1510] open  {wordsOf} : Pub → List Ix.Cert.MultiStark.Fp
[1511] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry k₀ sys T idx argsOf wordsOf
[1512] open  {advU} : ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1513] open  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[1514] open  hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123
[1515] open  hNv : (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds 32 ≤ Nv
[1516] open  attempt : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[1517] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) → DecidablePred fun a => Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds H) (attempt a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds.toBounds (attempt a) ∧ ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (attempt a)
[1518] open  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) false (Cryptix.CertiFRI.Qrom.pinnedSpongeOracle sys B.toBounds H) (attempt d a) = true ∧ Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit d) B.toBounds (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ Cryptix.CertiFRI.Stark.Model.statementOk sys (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt d a).batch.preamble) (attempt d a).batch.preamble.messages = true ∧ ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T B (attempt d a).batch.preamble
[1519] open  p : Ix.Cert.V7.V7Params
[1520] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1521] open  viaBridge : Bool
[1522] open  t : Ix.Cert.Whir.Hop3Tier
[1523] open  p : Ix.Cert.Whir.Hop4Preset
[1524] open (local)  {hop3Cfg} : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig
[1525] open (local)  {innerVk} : Cryptix.CertiFRI.P3.Digest64
[1526] open (local)  {claim} : Cryptix.CertiFRI.P3.Digest64
[1527] open (local)  {hop3Vk} : Cryptix.CertiFRI.P3.Digest64
[1528] open (local)  {tape} : Cryptix.CertiWHIR.Hop4Air.FsmTape
[1529] open (local)  {maxSteps} : ℕ
[1530] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t)) innerVk claim tape.dagRegs
[1531] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMap innerVk claim hop3Vk) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1532] open (local)  {hop4aVk} : Cryptix.CertiFRI.P3.Digest64
[1533] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)) innerVk claim hop3Vk tape.dagRegs
[1534] open (local)  a : Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).phaseTable (Cryptix.CertiWHIR.Hop4Air.hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor true (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier t) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset p)).memSize maxSteps tape = some true
[1535] open  {busCode} : UInt64
[1536] open  {innerClaimsBytes} : ByteArray
[1537] open  {narrowClaimsBytes} : ByteArray
[1538] open  hHop25 : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode innerClaimsBytes = Except.ok narrowClaimsBytes
[1539] open  hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = Except.ok hdr
[1540] open (local)  a : prog.isHop25 = true
[1541] open (local)  c2 : ByteArray
[1542] open (local)  a : Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode c2 = Except.ok narrowClaimsBytes
[1543] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody = true
[1544] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.DirectHop3DagSpec hop3Cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs
[1545] open  rows : Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row
[1546] open  opened : Finset (Fin (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0))
[1547] open  D : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened → Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Zk.UnindexedSaltedAns Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool
[1548] open  hD : ∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView (2 ^ (Ix.Cert.Whir.BoundVerifier.hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened), (D v).QueryBound N_RO
[1549] open (local)  a : Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) cfg hop4Params vkC clC h3C innerBody h4aC? = true
[1550] open (local)  a : Cryptix.CertiWHIR.Exec.WhirVerSchedule.BridgedHop4aDagSpec (Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor false (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier) (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) (Cryptix.CertiWHIR.Hop4Air.hop4M24TransParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs
[1551] open  {s} : Aiur.Generic.Source MultiStark.F
[1552] open  {a} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1553] open  {b} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1554] open  {calls} : Ix.Cert.Whir.FixedHopV7FullSound.Calls
[1555] open  checked : Ix.Cert.Aggr.V7Child.checkFns s Ix.Cert.Whir.FixedHopV7FullSound.Decls.program = true
[1556] open  body : Ix.Cert.Whir.FixedHopV7Claims.checkEq s = true
[1557] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "UInt64::eq" [a, b] h (Aiur.Value.field 1) h' calls
[1558] open  {innerVk} : ByteArray
[1559] open  {d} : ByteArray
[1560] open  {outer} : Array Cryptix.CertiFRI.P3.Goldilocks
[1561] open  prepared : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1562] open  row : Cryptix.CertiFRI.P3.Wire.decodeClaims narrow = some #[outer]
[1563] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [Ix.Cert.Whir.FixedHopV7FullSound.payload outer] [] (Aiur.Value.tuple []) h' calls
[1564] open  observed : Ix.Cert.Whir.FixedHopV7FullSound.recorded calls d = true
[1565] open (local)  v : Ix.Cert.Aggr.V7Child.Val
[1566] open (local)  a : Ix.Cert.Aggr.V7Child.SoleRow h₂ claims v
[1567] open (local)  a : Ix.Cert.Aggr.V7Child.checkRow h₂ (List.map Ix.Cert.MultiStark.baseToFp claim.toList) v = true
[1568] open  {input} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1569] open  {hash} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1570] open  path : Ix.Cert.Whir.FixedHopV7FullSound.RootChecks s input h calls hash
[1571] open (local)  v : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1572] open (local)  xs : List MultiStark.F
[1573] open (local)  a : Ix.Cert.Aggr.V7Child.Row h₂ xs v
[1574] open  {r} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1575] open  {v} : Ix.Cert.Whir.FixedHopV7FullSound.Val
[1576] open  single : Ix.Cert.Aggr.V7Child.SoleRow h b v
[1577] open  expected : Ix.Cert.Aggr.V7Child.Row h xs v
[1578] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_claims" [a, b] h r h' calls
[1579] open  expected : Ix.Cert.Aggr.V7Child.Row h xs b
[1580] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "BatchVerifierV7::assert_same_limbs" [a, b] h r h' calls
[1581] open  ok : Ix.Cert.Whir.FixedHopV7FullSound.checkedSource innerVk = Except.ok s
[1582] open  d : ByteArray
[1583] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) "FixedHopV7Full::pack_digest64" [Ix.Cert.Whir.FixedHopV7FullSound.digest64 d] h r h' calls
[1584] open  run : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Whir.FixedHopV7FullSound.W s) MultiStark.V7.FixedHopV7Full.rootEntry [v] h r h' calls
[1585] open  {H} : Ix.Cert.Whir.SingleDigest.Oracle
[1586] open  ok : Ix.Cert.Whir.SingleDigest.Direct.verify H true vk wire env = Except.ok ()
[1587] open (local)  proof : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs.MultiProof Cryptix.Merkle.Blake2b8Way.v7ZkInputMmcs.MultiProof
[1588] open (local)  a : proof ∈ pb.batch.proofs
[1589] open (local)  a : k.sys.fri.commitPowBits = 0
[1590] open (local)  w : Cryptix.CertiFRI.P3.Goldilocks
[1591] open (local)  a : w ∈ proof.openingProof.commitPowWitnesses
[1592] open (local)  a : k.sys.fri.queryPowBits = 0
[1593] open (local)  wire : ByteArray
[1594] open (local)  c : Cryptix.CertiFRI.P3.Digest64
[1595] open (local)  a : k.sys.preprocessedCommit = some c
[1596] open (local)  hi : i < pb.batch.proofs[i✝].openingProof.commitPhaseCommits.size
[1597] open  ok : Ix.Cert.Whir.SingleDigest.Direct.verify H false vk wire env = Except.ok ()
[1598] open (local)  proof : Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Ix.Cert.Whir.SingleDigest.Direct.TransparentPath Ix.Cert.Whir.SingleDigest.Direct.TransparentPath
[1599] open  ok : Ix.Cert.Whir.SingleDigest.Direct.verify H zk vk wire env = Except.ok ()
[1600] open  {ids} : ByteArray
[1601] open  ok : Ix.Cert.Whir.SingleDigest.Direct.verify H zk vk (Ix.Cert.Whir.SingleDigest.aggregateWire H ids idx statement) env = Except.ok ()
[1602] open  ok : Ix.Cert.Whir.SingleDigest.Direct.verify H zk vk (Ix.Cert.Whir.SingleDigest.vmWire H idx c) env = Except.ok ()
[1603] open  x : Ix.Cert.Whir.SingleDigest.Input
[1604] open  y : Ix.Cert.Whir.SingleDigest.Input
[1605] open  select : Cryptix.CertiFRI.P3.Digest64 → Ix.Cert.Whir.SingleDigest.Input
[1606] open  key : ι → ByteArray
[1607] open  wire : ι → ByteArray
[1608] open  envelope : ι → ByteArray
[1609] open  i : ι
[1610] open  H : Ix.Cert.Whir.SingleDigest.Oracle
[1611] open (local)  e : Ix.Cert.Whir.SingleDigest.Footprint.Entry
[1612] open (local)  a : e ∈ log
[1613] open (local)  G : Ix.Cert.Whir.SingleDigest.Oracle
[1614] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G log
[1615] open  {A} : ι → Type
[1616] open  jobs : (i : ι) → Ix.Cert.Whir.SingleDigest.Footprint.Job (A i)
[1617] open  L : Ix.Cert.Whir.SingleDigest.Footprint.Domain.Site jobs → Cryptix.CertiFRI.P3.Digest64
[1618] open (local)  x : Ix.Cert.Whir.SingleDigest.Footprint.Domain.Site jobs
[1619] open (local)  i : ι
[1620] open  {job} : Ix.Cert.Whir.SingleDigest.Footprint.Job α
[1621] open  bound : Cryptix.CertiFRI.Oracle.OracleComp.QueryBound job n
[1622] open  job : Ix.Cert.Whir.SingleDigest.Footprint.Job α
[1623] open  [inst] : Fintype ι
[1624] open  n : ι → ℕ
[1625] open  h : ∀ (i : ι), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (jobs i) (n i)
[1626] open  vmKey : ByteArray
[1627] open  vmIdx : ℕ
[1628] open  selfKey : ByteArray
[1629] open  statement : ByteArray
[1630] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.calls H (Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregateJob vmKey vmIdx selfKey idx statement)
[1631] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.calls H (Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregateJob vmKey vmIdx selfKey idx statement))
[1632] open  {G} : Ix.Cert.Whir.SingleDigest.Oracle
[1633] open  same : Ix.Cert.Whir.SingleDigest.aggregateWire G a i x = Ix.Cert.Whir.SingleDigest.aggregateWire H b j y
[1634] open  c : Ix.Claim
[1635] open  oldIdx : ℕ
[1636] open  d : Ix.Cert.IxVMBridge.Digest8
[1637] open  same : Ix.Cert.Whir.SingleDigest.vmWire G i a = Ix.Cert.Whir.SingleDigest.vmWire H j b
[1638] open  zk : Bool
[1639] open  env : ByteArray
[1640] open  wire : ByteArray
[1641] open  outputs : ι → Ix.Cert.Whir.SingleDigest.Footprint.Routes.Request
[1642] open  extra : κ → Ix.Cert.Whir.SingleDigest.Input
[1643] open  D : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Site outputs extra → Option Cryptix.CertiFRI.P3.Digest64
[1644] open (local)  x : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Site outputs extra
[1645] open (local)  y : Cryptix.CertiFRI.P3.Digest64
[1646] open (local)  a : D x = some y
[1647] open  pick : Ix.Cert.Whir.SingleDigest.Footprint.Recording.Register outputs extra W → ι
[1648] open  valid : (i : ι) → Ix.Cert.Whir.SingleDigest.Footprint.Routes.Result (outputs i) → Prop
[1649] open  a : Ix.Cert.Whir.SingleDigest.Footprint.Recording.Register outputs extra W
[1650] open  u : Cryptix.CertiFRI.P3.Digest64
[1651] open  L : Ix.Cert.Whir.SingleDigest.Footprint.Recording.Replies outputs extra
[1652] open  s : Ix.Cert.Whir.SingleDigest.Footprint.Recording.Compressed outputs extra W
[1653] open  h : Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded outputs extra pick valid s
[1654] open (local)  a : s.2 x = some y
[1655] open (local)  H : Ix.Cert.Whir.SingleDigest.Oracle
[1656] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Recording.Extends outputs extra s.2 H
[1657] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.calls H (Ix.Cert.Whir.SingleDigest.Footprint.Routes.job (outputs i))
[1658] open  [inst] : Fintype κ
[1659] open  x₀ : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Site outputs extra
[1660] open  Q : ℕ
[1661] open  {adv} : ℕ → Cryptix.CertiFRI.Qrom.QState (Ix.Cert.Whir.SingleDigest.Footprint.Recording.Register outputs extra W) → Cryptix.CertiFRI.Qrom.QState (Ix.Cert.Whir.SingleDigest.Footprint.Recording.Register outputs extra W)
[1662] open  unitary : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (adv k)
[1663] open  {initial} : Cryptix.CertiFRI.Qrom.QState (Ix.Cert.Whir.SingleDigest.Footprint.Recording.Register outputs extra W)
[1664] open  unit : Cryptix.CertiFRI.Qrom.IsUnitState initial
[1665] open  k : κ
[1666] open  l : κ
[1667] open  which : Cryptix.CertiFRI.P3.Digest64 → ι
[1668] open  F : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Site outputs extra → Cryptix.CertiFRI.P3.Digest64
[1669] open (local)  s : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Site outputs extra
[1670] open (local)  k : κ
[1671] open  r : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Request
[1672] open  {pick} : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Computation outputs extra ι
[1673] open  h : Cryptix.CertiFRI.Oracle.OracleComp.QueryBound pick n
[1674] open  pick : Ix.Cert.Whir.SingleDigest.Footprint.Routes.Computation outputs extra ι
[1675] open  {P} : Type
[1676] open  s : Ix.Cert.Whir.SingleDigest.Footprint.State
[1677] open  p : Cryptix.CertiFRI.FriParams
[1678] open  shape : Cryptix.CertiFRI.Fri.ClaimShape
[1679] open  arities : List ℕ
[1680] open  values : Array Cryptix.CertiFRI.P3.GoldilocksExt5
[1681] open  proof : Cryptix.CertiFRI.FriProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 P P
[1682] open  floor : MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 p = true
[1683] open  ok : (Cryptix.CertiFRI.Fri.transcriptFromTensorMulti (Ix.Cert.Whir.SingleDigest.Direct.challenger H) s p shape arities values proof).powOk = true
[1684] open  witness : Cryptix.CertiFRI.P3.Goldilocks
[1685] open  width : ℕ
[1686] open  ok : Ix.Cert.Whir.SingleDigest.Footprint.stateOk s = true
[1687] open  pin : ByteArray
[1688] open  fixed : Bool
[1689] open  key : ByteArray
[1690] open  envelope : ByteArray
[1691] open  hdr : Ix.Cert.Whir.SingleDigest.Footprint.WHIR.Header
[1692] open  ok : Ix.Cert.Whir.SingleDigest.Direct.verify H zk vk (Ix.Cert.Whir.SingleDigest.aggregateWire H (Ix.Cert.Whir.SingleDigest.allowed H vmKey vmIdx selfKey idx) idx statement) env = Except.ok ()
[1693] open  ok : Ix.Cert.Whir.SingleDigest.Direct.authKey H vk = Except.ok d
[1694] open (local)  a : e ∈ [(Ix.Cert.Whir.SingleDigest.query Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey msg, k.vkDigest64), (Ix.Cert.Whir.SingleDigest.query Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VkAuth (Ix.Cert.Whir.SingleDigest.Footprint.authInput k), d)]
[1695] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G [(Ix.Cert.Whir.SingleDigest.query Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey msg, k.vkDigest64), (Ix.Cert.Whir.SingleDigest.query Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VkAuth (Ix.Cert.Whir.SingleDigest.Footprint.authInput k), d)]
[1696] open  k : MultiStark.V7.PureVerifierV7.DecodedV7Key
[1697] open  body : ByteArray
[1698] open  floor : MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true
[1699] open  k : MultiStark.V7.PureVerifierV7.DecodedV7ZkKey
[1700] open  {rows} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1701] open  {body} : ByteArray
[1702] open  ok : Ix.Cert.Whir.SingleDigest.Direct.check H k rows body = true
[1703] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.checkCalls H k body
[1704] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.checkCalls H k body)
[1705] open  ok : Ix.Cert.Whir.SingleDigest.Direct.checkZk H k rows body = true
[1706] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.checkZkCalls H k body
[1707] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.checkZkCalls H k body)
[1708] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkVerifyingKey wire msg ++ Ix.Cert.Whir.SingleDigest.Footprint.checkZkCalls H k (env.extract 141 env.size)
[1709] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkVerifyingKey wire msg ++ Ix.Cert.Whir.SingleDigest.Footprint.checkZkCalls H k (env.extract 141 env.size))
[1710] open  leaf : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1711] open  node : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1712] open  encodeSalt : Array (T ⊕ Cryptix.Merkle.Blake2b8Way.Salt64) → ByteArray
[1713] open  root : Cryptix.CertiFRI.P3.Digest64
[1714] open  dims : Array Cryptix.CertiFRI.Dimensions
[1715] open  indices : Array ℕ
[1716] open  rows : Ix.Cert.Whir.SingleDigest.Direct.Openings.Rows T
[1717] open  p : Ix.Cert.Whir.SingleDigest.Direct.HiddenPath
[1718] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkVerifyingKey wire msg
[1719] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7ZkVerifyingKey wire msg)
[1720] open  decoded : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some rows
[1721] open  hk : Ix.Cert.Whir.SingleDigest.Direct.zkKey H vk = some k
[1722] open  head : (Ix.Cert.Whir.SingleDigest.Direct.zkKey G vk, Ix.Cert.Whir.SingleDigest.Direct.digest G rows) = (Ix.Cert.Whir.SingleDigest.Direct.zkKey H vk, Ix.Cert.Whir.SingleDigest.Direct.digest H rows)
[1723] open  body : Ix.Cert.Whir.SingleDigest.Direct.checkZk G k rows (env.extract 141 env.size) = Ix.Cert.Whir.SingleDigest.Direct.checkZk H k rows (env.extract 141 env.size)
[1724] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement) env = Except.ok ()
[1725] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx c) env = Except.ok ()
[1726] open  input : Ix.Cert.Whir.SingleDigest.Footprint.Reading Cryptix.CertiFRI.P3.Goldilocks P
[1727] open  fri : Ix.Cert.Whir.SingleDigest.Footprint.Reading Cryptix.CertiFRI.P3.GoldilocksExt5 P
[1728] open  claims : Ix.Cert.Whir.SingleDigest.Direct.Openings.Claims
[1729] open  ch : Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt5
[1730] open  bits : ℕ
[1731] open  nz : bits ≠ 0
[1732] open  encode : Array T → ByteArray
[1733] open  proof : Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64
[1734] open  {p} : Cryptix.CertiFRI.FriParams
[1735] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey wire msg ++ Ix.Cert.Whir.SingleDigest.Footprint.checkCalls H k (env.extract 141 env.size)
[1736] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey wire msg ++ Ix.Cert.Whir.SingleDigest.Footprint.checkCalls H k (env.extract 141 env.size))
[1737] open (local)  a : e ∈ Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey wire msg
[1738] open (local)  a : Ix.Cert.Whir.SingleDigest.Footprint.Agrees G (Ix.Cert.Whir.SingleDigest.Footprint.headerCalls H Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey wire msg)
[1739] open  hk : Ix.Cert.Whir.SingleDigest.Direct.key H vk = some k
[1740] open  head : (Ix.Cert.Whir.SingleDigest.Direct.key G vk, Ix.Cert.Whir.SingleDigest.Direct.digest G rows) = (Ix.Cert.Whir.SingleDigest.Direct.key H vk, Ix.Cert.Whir.SingleDigest.Direct.digest H rows)
[1741] open  body : Ix.Cert.Whir.SingleDigest.Direct.check G k rows (env.extract 141 env.size) = Ix.Cert.Whir.SingleDigest.Direct.check H k rows (env.extract 141 env.size)
[1742] open  ok : Ix.Cert.Whir.SingleDigest.verify H key wire envelope = Except.ok hdr
[1743] open  {fixed} : Bool
[1744] open  {pin} : ByteArray
[1745] open  ok : Ix.Cert.Whir.SingleDigest.verifyAggregate H fixed pin vmKey vmIdx selfKey idx statement env = Except.ok hdr
[1746] open  ok : Ix.Cert.Whir.SingleDigest.verifyFixed H key wire env = Except.ok hdr
[1747] open  ids : ByteArray
[1748] open  ok : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes key wire envelope = Except.ok hdr
[1749] open  {i} : UInt64
[1750] open  {j} : UInt64
[1751] open  {r} : Bool
[1752] open  {s} : Bool
[1753] open  chunk : ByteArray
[1754] open  idx : UInt64
[1755] open  left : Cryptix.CertiBlake2b.Digest64
[1756] open  right : Cryptix.CertiBlake2b.Digest64
[1757] open  r : Bool
[1758] open  s : Bool
[1759] open  isRoot : Bool
[1760] open  d : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1761] open  msg : ByteArray
[1762] open  {a} : Cryptix.CertiBlake2b.Digest64
[1763] open  {b} : Cryptix.CertiBlake2b.Digest64
[1764] open  {c} : Cryptix.CertiBlake2b.Digest64
[1765] open  {d} : Cryptix.CertiBlake2b.Digest64
[1766] open  l : Cryptix.CertiFRI.P3.Digest64
[1767] open  r : Cryptix.CertiFRI.P3.Digest64
[1768] open  {a} : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1769] open  {b} : Cryptix.CertiFRI.P3.V7.Blake2bDomain
[1770] open  hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2
[1771] open  {pb} : Ix.Cert.Whir.V7ClaimLink.Batch
[1772] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes body = some pb
[1773] open  accepted : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes key wire body = true
[1774] open  {actual} : Array Cryptix.CertiFRI.P3.Goldilocks
[1775] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[actual]
[1776] open  bad : Ix.Cert.Whir.V7ClaimLink.ClaimMismatch (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb) row
[1777] open  single : Ix.Cert.MultiStark.V7PureVerifier.bodyClaims false body = some #[actual]
[1778] open  ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) env = Except.ok hdr
[1779] open  core : Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys key (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1780] open  tree : Ix.Cert.Aggr.V7Child.ReceiptTree.checkReceipts k zkKey false t = true
[1781] open  read : Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes (t.output.envelope.extract 141 t.output.envelope.size) = some pb
[1782] open  {observed} : ByteArray
[1783] open  {narrowKey} : ByteArray
[1784] open  hn : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑k.aggrIdx) statement) = Except.ok narrow
[1785] open  ho : Ix.Cli.PureStarkVerifierKernel.v7Backend.hop25NarrowClaimsBytes 1 (Ix.Cert.Aggr.V7Child.PairChild.wire k t.output) = Except.ok observed
[1786] open  raw : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes narrowKey observed body = true
[1787] open  one : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1788] open  wrong : (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb).size ≠ 1
[1789] open  {hop3Env} : ByteArray
[1790] open  ok : Ix.Cert.Whir.V7Circuit.check prog = true
[1791] open  installed : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyWhirV2Envelope vk wire env = Except.ok hdr
[1792] open  hrow : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some #[row]
[1793] open  accept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1794] open  tail : Ix.Cert.Whir.V7Circuit.DecoderRest prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1795] open  tail : Ix.Cert.Whir.V7Circuit.DecoderRest prog key claim
[1796] open  t : Cryptix.CertiWHIR.Hop4Air.VmTape
[1797] open  fri : Cryptix.CertiFRI.FriParams
[1798] open  a : (fun s => Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3StartupRamInv s.mem Ix.Cert.Whir.V7Rom.startHandle key claim fri) st
[1799] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize t fuel st = some true
[1800] open  accepted : Ix.Cert.Whir.V7Circuit.Scanned prog key claim
[1801] open  input : Ix.Cert.Whir.V7Rom.Started prog key claim
[1802] open  fixed : ∀ (outer : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = #[outer] → ∃ wire body digest, Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Bytes innerVk wire body = true ∧ Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes wire = Except.ok digest ∧ List.map Ix.Cert.MultiStark.baseToFp (List.take 16 (List.drop 1 outer.toList)) = List.ofFn (IxVM.Refinement.packDigest { hash := digest })
[1803] open  {expected} : Array (Array Cryptix.CertiFRI.P3.Goldilocks)
[1804] open  read : Cryptix.CertiFRI.P3.Wire.decodeClaims wire = some expected
[1805] open  eq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 expected
[1806] open  prog : Array Cryptix.CertiWHIR.Hop4Air.VmInstr
[1807] open  hprog : Cryptix.CertiWHIR.Exec.TraceExtract.coreProgOk prog
[1808] open  hlen : cfg.romLen = prog.size
[1809] open  hdig : cfg.progRomDigest64 = Cryptix.CertiWHIR.Hop4Air.progRomDigest64 prog
[1810] open  haccept : Cryptix.CertiWHIR.Hop3Air.verifyBoundHop3TransparentForProgWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor (Ix.Cert.Whir.V7ClaimLink.hop3Ctx hdr.hop3Tier).numRounds D) cfg (Cryptix.CertiWHIR.Hop4Air.hop3TierParams (Ix.Cert.Whir.BoundVerifier.toCryptixHop3Tier hdr.hop3Tier)) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) hop3Env = true
[1811] open  hrom : ∀ (tape : Cryptix.CertiWHIR.Hop4Air.VmTape) (maxSteps : ℕ), Cryptix.CertiWHIR.Hop4Air.runMicroVm prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)) cfg.memSize maxSteps tape = some true → ∃ sys vkMeta pb, Cryptix.CertiWHIR.Hop3Air.v7VkAuthDigest64 sys vkMeta = Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64 ∧ Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64) pb = true
[1812] open  heq : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 rows = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1813] open  ok : Ix.Cert.Whir.V7FirstDraw.check prog = true
[1814] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1815] open  tail : Ix.Cert.Whir.V7FirstDraw.DecoderTail prog key claim
[1816] open  pc : s.pc = 7263
[1817] open  stack : s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)
[1818] open  tables : Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables s.mem sys vkMeta pre
[1819] open  state : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase3Absorbing tape s.mem sys.fri (Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.beforeSample sys pre (Cryptix.CertiWHIR.Hop3Air.v7VkDigest64 sys vkMeta)).inner.pending.data.toList
[1820] open  bound : (s.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H).c0.toNat ≤ Ix.Cert.Whir.V7Rom.startHandle + Cryptix.CertiWHIR.Exec.Hop3Rom.First.handleBudget sys.circuits.size
[1821] open  cont : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel s = some true
[1822] open  input : Ix.Cert.Whir.V7Rom.Observed prog key claim wire row
[1823] open  ok : Ix.Cert.Whir.V7Pinned.check prog = true
[1824] open  start : Ix.Cert.Whir.V7Rom.Started prog key claim
[1825] open  claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]
[1826] open  ok : Ix.Cert.Whir.V7Rom.check prog = true
[1827] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.innerVkDigest64) (Ix.Cert.Whir.BoundVerifier.toCryptixDigest64 hdr.claimDigest64)
[1828] open (local)  a : prog[i].op = 6
[1829] open (local)  a : prog[i].op = 25
[1830] open (local)  hk : k < Ix.Cert.Whir.V7Rom.startup.length
[1831] open  parse : Ix.Cert.Whir.V7Rom.Decoder prog key claim
[1832] open  startOk : Ix.Cert.Whir.V7Rom.Started prog key claim
[1833] open  {t} : Cryptix.CertiWHIR.Hop4Air.VmTape
[1834] open  {g} : ℕ
[1835] open  {u} : Cryptix.CertiWHIR.Hop4Air.VmState
[1836] open  run : Cryptix.CertiWHIR.Hop4Air.runMicroVm prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize (n + 1) t = some true
[1837] open  hg : g < n + 1
[1838] open  hu : Cryptix.CertiWHIR.Hop4Air.VmState.init.step < u.step
[1839] open  pu : u.pc = 3624
[1840] open  input : Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase1MemInv u.mem sys vkMeta
[1841] open  sp : u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.SP = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.CALL_STACK_BASE)
[1842] open  counter : u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Ram.B2_NEXT_H = Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiFRI.P3.Goldilocks.ofNat Ix.Cert.Whir.V7Rom.startHandle)
[1843] open  iv : Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubInnerVk key
[1844] open  cv : Cryptix.CertiWHIR.Exec.Hop3Rom.DigestLimbsAt u.mem Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3ProdRam.pubClaimDig claim
[1845] open  ru : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize t g u = some true
[1846] open  a : st.pc = 0
[1847] open  a : (fun x => True) st
[1848] open  a : Cryptix.CertiWHIR.Hop4Air.runMicroVmFuel prog (Cryptix.CertiWHIR.Hop3Air.hop3PubIoMap key claim) Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize tape fuel st = some true
[1849] open  ok : Ix.Cert.Whir.V7System.check prog = true
[1850] open  V : Type w
[1851] open  [inst] : Ix.Kernel.SetTheory V
[1852] open  {source} : Environment
[1853] open  {constants} : List (Name × ConstantInfo)
[1854] open  {workers} : ℕ
[1855] open  {log} : String → IO Unit
[1856] open  {certSource} : IO Environment
[1857] open  {strip} : Ixon.Env → Ixon.Env
[1858] open  {prefetch} : Bool
[1859] open  {onBinders} : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit
[1860] open  {modeCheck} : Ix.CompileM.ModeChecker
[1861] open  {limits} : Ix.Kernel.Admission.Limits
[1862] open  {circuitMeta} : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)
[1863] open  {allowedAliases} : Option (List (Ix.Name × Ix.Name))
[1864] open  {rw} : ST.Internal.Void IO.RealWorld
[1865] open  {rw'} : ST.Internal.Void IO.RealWorld
[1866] open  {out} : Ix.CompileM.CertifiedOut
[1867] open  {artifact} : Ixon.Env
[1868] open  {bytes} : ByteArray
[1869] open  hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource strip true prefetch Ix.CompileM.BinderDataMode.inline onBinders modeCheck limits circuitMeta allowedAliases rw = EST.Out.ok (Except.ok (out, Ix.CompileM.Finalization.done artifact bytes)) rw'
[1870] open (local)  allowed : List (Ix.Name × Ix.Name)
[1871] open (local)  a : allowedAliases = some allowed
[1872] open (local)  n₁ : Ix.Name
[1873] open (local)  n₂ : Ix.Name
[1874] open (local)  a : Ix.Cert.AliasFiberCollapsed preStrip sub n₁ n₂
[1875] open (local)  p : Ix.Name × Ix.Name
[1876] open (local)  a : p ∈ allowed
[1877] open (local)  a : Ix.Cert.readingAt preStrip t cx c = some e
[1878] open (local)  a : Ix.Cert.readingAt preStrip t✝ cx c = some t
[1879] open (local)  a : Ix.Cert.quotientKey preStrip t n ≠ Ix.Kernel.sorryAxName
[1880] open (local)  a : (Ix.Cert.quotientKey preStrip t n).isCompilerTrust = false
[1881] open (local)  a : Address
[1882] open (local)  a : a ∈ order
[1883] open (local)  b : ByteArray
[1884] open (local)  a : (a, b) ∈ Ix.Cert.blobsOf out.env order
[1885] open (local)  a : Ix.Cert.readingAt out.env t cx c = some e
[1886] open (local)  a : Ix.Cert.readingAt out.env t✝ cx c = some t
[1887] open (local)  a : Ix.Cert.quotientKey out.env t n ≠ Ix.Kernel.sorryAxName
[1888] open (local)  a : (Ix.Cert.quotientKey out.env t n).isCompilerTrust = false
[1889] open (local)  members : List (Ix.Name × Ix.ConstantInfo)
[1890] open (local)  p : Ix.Name × Ix.ConstantInfo
[1891] open (local)  a : p ∈ members
[1892] open (local)  a : p ∈ sub.consts.toList
[1893] open (local)  a : Ix.Cert.quotientKey preStrip t p.1 ≠ Ix.Kernel.sorryAxName
[1894] open (local)  a : (Ix.Cert.quotientKey preStrip t p.1).isCompilerTrust = false
[1895] open (local)  a : out.annotated = true
[1896] open  V : Type u
[1897] open  {statement} : Ix.HostAdmission.Statement
[1898] open  checked : Ix.HostAdmission.Checked statement artifact limits
[1899] open (local)  ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[1900] open (local)  a : ci ∈ checked.run.logicalEnv.consts
[1901] open (local)  T : V
[1902] open (local)  a : Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T
[1903] open  checker : Address
[1904] open  expected : Address
[1905] open  raw : ByteArray
[1906] open  artifact : Ixon.Env
[1907] open  limits : Ix.Kernel.Admission.Limits
[1908] open  statement : Ix.HostAdmission.Statement
[1909] open  h : Ix.HostAdmission.V2.verifyAddressed checker expected raw artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1910] open (local)  entry : Address × ByteArray
[1911] open (local)  a : entry ∈ checked.run.prepared.records
[1912] open (local)  a : entry ∈ checked.run.prepared.blobs
[1913] open (local)  r : Ix.Kernel.Role
[1914] open (local)  a : r ∈ Ix.Kernel.Role.trustAnchorsPinned
[1915] open (local)  a : r ∈ Ix.Kernel.preludeShape.flatten
[1916] open  address : Address
[1917] open  bytes : ByteArray
[1918] open  settings : Ix.Kernel.Host.Resolved
[1919] open  allowCustom : Bool
[1920] open  checker? : Option Address
[1921] open  h : (Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0
[1922] open  {checked} : Ix.HostAdmission.Checked statement artifact limits
[1923] open  h : Ix.HostAdmission.certify artifact limits Ix.Kernel.Admission.RolePins.trustAnchors = Except.ok ⟨statement, checked⟩
[1924] open  V : Type v
[1925] open  {pins} : Ix.Kernel.Admission.RolePins
[1926] open  {hash} : ByteArray → Address
[1927] open  {binding} : Ix.Kernel.Admission.Binding
[1928] open  {records} : Ix.Kernel.Admission.Records
[1929] open  {blobs} : Ix.Kernel.Ingress.Blobs
[1930] open  {hint} : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint
[1931] open  {env} : Ix.Kernel.Env Ix.Kernel.Mode.anon
[1932] open  h : Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env
[1933] open (local)  a : ci ∈ env.consts
[1934] open (local)  a : Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T
[1935] open  {pre} : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon
[1936] open  h : Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env
[1937] open  {md} : Ix.Kernel.Mode
[1938] open  ev : Ix.Kernel.Evidences md
[1939] open  ds : Array (Ix.Kernel.Declaration md)
[1940] open  env : Ix.Kernel.Env md
[1941] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env
[1942] open  cfg : Ix.Kernel.Cached.FoldConfig
[1943] open  accepted : Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds cfg = Except.ok env
[1944] open  {cfg} : IxCC.Recheck.Config
[1945] open  {c} : IxCC.Recheck.Cert
[1946] open  {f} : IxCC.Recheck.FrontFir
[1947] open  {g} : IxCC.Fir.FunId
[1948] open  {view} : IxCC.Correct.View
[1949] open  {target} : IxCC.Ixon.Address
[1950] open  {rootC} : IxCC.Src.CId
[1951] open  {abi} : IxCC.Correct.Abi
[1952] open  {shapes} : IxCC.SrcShape.Cert
[1953] open  {shapeCert} : IxCC.Fir.Shape.ShapeCert
[1954] open  {sched} : IxCC.AiurBackend.Schedule.CircuitSchedule
[1955] open  {lp} : IxCC.AiurBackend.TypedLower.LoweredProgram
[1956] open  {modProg} : Aiur.Modules.Program IxCC.AiurBackend.BidirectionalClaim.GF
[1957] open  {prepared} : Aiur.Modules.Prepared modProg
[1958] open  {retR} : IxCC.AiurBackend.TypedRep.Rep
[1959] open  {ns} : List ℕ
[1960] open  hΩ : Ix.Kernel.VSet.OmegaUniverses
[1961] open  {env} : IxCC.Ixon.V3.Env
[1962] open  {inp} : IxCC.Recheck.Input
[1963] open  hacc : IxCC.Src.KernelFront.accept env limits = Except.ok inp.kernel.acc
[1964] open  hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = Except.ok inp.kernel.rd
[1965] open  hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true
[1966] open  frontH : IxCC.AiurBackend.BidirectionalClaim.Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes
[1967] open  tcert : IxCC.AiurBackend.CompiledCert.TypedCert prepared 0
[1968] open  hkind : tcert.artifactKind = IxCC.AiurBackend.CompiledCert.ArtifactKind.program
[1969] open  tH : IxCC.AiurBackend.BidirectionalClaim.Sq3ToSq7TypedCertHyps tcert retR ns
[1970] open  hlen : ns.length = abi.arity
[1971] open  hns : ∀ x ∈ ns, x < IxCC.AiurBackend.Lower.natLimit
[1972] open  hn : n < IxCC.AiurBackend.Lower.natLimit
[1973] open  hterm : IxCC.Grounding.ReturnsNat f.src rootC (List.map IxCC.Src.Value.lit ns)
[1974] open  {profileRows} : Std.HashMap String ℕ
[1975] open  {equations} : Json
[1976] open  {roots} : List String
[1977] open  {noInlineAddrs} : List IxCC.Ixon.Address
[1978] open  {frontOpts} : IxCC.AiurBackend.Driver.FrontOptions
[1979] open  {fr} : IxCC.AiurBackend.Driver.Front
[1980] open  hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = Except.ok fr
[1981] open  {env?} : Option IxCC.Ixon.V3.Env
[1982] open  {rootIdx} : ℕ
[1983] open  {compression} : IxCC.AiurBackend.Driver.CompressionOptions
[1984] open  {fuelErase} : Bool
[1985] open  {deadFieldErase} : Bool
[1986] open  {partialEvalTargeted} : Bool
[1987] open  {l} : IxCC.AiurBackend.Driver.TypedLinked
[1988] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[1989] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[1990] open  hPtrEq : IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  true
[1991] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  1
[1992] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack
    (have __src := l.firWork;
    { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
    l.lowered.cert l.resolvedSched l.bigNatPlan =
  54
[1993] open  {manifestRoot} : IxCC.Src.CId
[1994] open  {transCIds} : IxCC.AiurBackend.Translate.PureVerifyCIds
[1995] open  hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true
[1996] open  hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run fr.levels.src k manifestRoot [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[1997] open  {compCfg} : Aiur.Optimized.Config
[1998] open  {perChipDegreeBudget} : Bool
[1999] open  {logBlowup} : ℕ
[2000] open  {extDegree} : ℕ
[2001] open  {isZk} : Bool
[2002] open  hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk).isOk = true
[2003] open  hFnCount : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length = 1706
[2004] open  hExpand : (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth = 5
[2005] open  {finalGroups} : List (String × List String)
[2006] open  {replays} : Option (List (Except String (Aiur.Trace.Replay IxCC.AiurBackend.BoundHookBelow.GF)))
[2007] open  {vectorize} : IxCC.AiurBackend.Driver.VectorizeOptions
[2008] open  {exp} : Aiur.Execution.Export IxCC.AiurBackend.BoundHookBelow.GF
[2009] open  {trace} : ByteArray
[2010] open  hExport : IxCC.AiurBackend.Driver.exportCertifiedTracePlan l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) finalGroups replays vectorize = Except.ok (exp, trace)
[2011] open  {bindings} : List (IxCC.Fir.FunId × String)
[2012] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst bindings
[2013] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 0 137 IxCC.AiurBackend.Lower.natLimit
[2014] open  {rom} : Aiur.WidthROM IxCC.AiurBackend.BoundHookBelow.GF
[2015] open  valid : rom.Valid
[2016] open  hRom : 1 * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) rom) ≤ 1 * 29279994647674880
[2017] open  {d0} : IxCC.AiurBackend.BoundHookBelow.GF
[2018] open  {d1} : IxCC.AiurBackend.BoundHookBelow.GF
[2019] open  {d2} : IxCC.AiurBackend.BoundHookBelow.GF
[2020] open  {d3} : IxCC.AiurBackend.BoundHookBelow.GF
[2021] open  {d4} : IxCC.AiurBackend.BoundHookBelow.GF
[2022] open  {d5} : IxCC.AiurBackend.BoundHookBelow.GF
[2023] open  {d6} : IxCC.AiurBackend.BoundHookBelow.GF
[2024] open  {d7} : IxCC.AiurBackend.BoundHookBelow.GF
[2025] open  {d8} : IxCC.AiurBackend.BoundHookBelow.GF
[2026] open  {d9} : IxCC.AiurBackend.BoundHookBelow.GF
[2027] open  {d10} : IxCC.AiurBackend.BoundHookBelow.GF
[2028] open  {d11} : IxCC.AiurBackend.BoundHookBelow.GF
[2029] open  {d12} : IxCC.AiurBackend.BoundHookBelow.GF
[2030] open  {d13} : IxCC.AiurBackend.BoundHookBelow.GF
[2031] open  {d14} : IxCC.AiurBackend.BoundHookBelow.GF
[2032] open  {d15} : IxCC.AiurBackend.BoundHookBelow.GF
[2033] open  {wires} : List (Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF)
[2034] open  {output} : Aiur.WireValue IxCC.AiurBackend.BoundHookBelow.GF
[2035] open  signed : Aiur.Circuit.Erasure.Signed (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system { channel := l.entry, args := wires, result := output }
[2036] open  hTrace : IxCC.AiurBackend.IxVMCert.ExportedTraceAccepted l (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp) exp rom wires output (2 ^ 39)
[2037] open  arguments : Aiur.DecodesValues (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[2038] open  decoded : Aiur.WireValue.decode (IxCC.AiurBackend.IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[2039] open  {refClaim} : ByteArray
[2040] open  {refRoleBytes} : ByteArray
[2041] open  {refConstBytes} : ByteArray
[2042] open  {rt} : IxCCAiur.IxVM.IxonWire.WRoleTable
[2043] open  {falseAddr} : IxCCAiur.IxVM.Wire.Addr64
[2044] open  hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) = IxCC.AiurBackend.IxVMCertChain.goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
[2045] open  hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[2046] open  hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)
[2047] open  hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refRoleBytes) = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
[2048] open  hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt
[2049] open  hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refConstBytes) = (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
[2050] open  hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr
[2051] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin deadFieldErase true partialEvalTargeted true true false profileRows = Except.ok l
[2052] open  hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true).mandatoryOk = true
[2053] open  hBound : l.bigNatPlan.isEmpty = false →
  ∀ (g : IxCC.Fir.FunId) (chip : String),
    (g, chip) ∈ bindings →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow
        (have __src := l.firWork;
        { funs := __src.funs, size := __src.size, exports := [], ctors := __src.ctors, known := __src.known })
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world g chip 63 256 IxCC.AiurBackend.Lower.natLimit
[2054] open  {K} : Type
[2055] open  [inst] : Field K
[2056] open  embed : IxCC.AiurBackend.BoundHookBelow.GF →+* K
[2057] open  β : K
[2058] open  γ : K
[2059] open  {P0} : IxCC.Fir.Program
[2060] open  {P1} : IxCC.Fir.Program
[2061] open  {P2} : IxCC.Fir.Program
[2062] open  {P3} : IxCC.Fir.Program
[2063] open  {P4} : IxCC.Fir.Program
[2064] open  {fuelPlan} : IxCC.AiurBackend.FuelErase.FuelPlan
[2065] open  {minFuel} : ℕ
[2066] open  {isDead} : IxCC.Key.CtorKey → ℕ → Bool
[2067] open  {origOf} : Array IxCC.Fir.FunId
[2068] open  hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
[2069] open  {cert} : IxCC.Fir.Shape.ShapeCert
[2070] open  {bigPlan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[2071] open  {moduleProg} : Aiur.Modules.Program IxCC.AiurBackend.BoundHookBelow.GF
[2072] open  prepared : Aiur.Modules.Prepared moduleProg
[2073] open  lw : IxCC.AiurBackend.BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world (List.map Prod.fst bindings)
[2074] open  hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true
[2075] open  hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world
[2076] open  {measures} : Aiur.Optimized.Depth.Structural.Plan
[2077] open  certOK : Aiur.Optimized.Physical.Prepared.checkDepthPlan compiled.circuit.inlined.program physical cfg measures plan = true
[2078] open  {external} : String
[2079] open  {entryNm} : String
[2080] open  {entry} : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
[2081] open  selected : prepared.find? external = some entry
[2082] open  hname : entry.resolved.name = IxCC.AiurBackend.Lower.qualified entryNm
[2083] open  {root} : IxCC.Fir.FunId
[2084] open  {fd} : IxCC.Fir.Fun
[2085] open  hfun : P4.fun? root = some fd
[2086] open  hsz : root < P4.size
[2087] open  hplan : IxCC.Src.NatMap.get? fuelPlan root = none
[2088] open  hexp0 : root ∈ P0.exports
[2089] open  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[2090] open  hdesc : desc.matches P4 cert root = true
[2091] open  hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true
[2092] open  hentry : IxCC.AiurBackend.Gadgets.WorldHasFn prepared.environment.source.world (IxCC.AiurBackend.Lower.qualified entryNm) IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF IxCC.AiurBackend.BoundHookBelow.GF (IxCC.AiurBackend.ParamsEntry.paramsEntryBody desc (IxCC.AiurBackend.Lower.funName root)))
[2093] open  hreaders : IxCC.AiurBackend.ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc
[2094] open  {recheckCfg} : IxCC.Recheck.Config
[2095] open  {Psrc} : IxCC.Src.Program
[2096] open  {recheckCert} : IxCC.Recheck.Cert
[2097] open  {front} : IxCC.Recheck.FrontFir
[2098] open  {rootAddr} : IxCC.Ixon.Address
[2099] open  {srcRoot} : IxCC.Src.CId
[2100] open  hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = Except.ok front
[2101] open  hP0 : front.fir = P0
[2102] open  hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot)
[2103] open  hexpFront : front.fir.exports[rootIdx]? = some root
[2104] open  hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4
[2105] open  {rootMsg} : Aiur.Circuit.Message IxCC.AiurBackend.BoundHookBelow.GF
[2106] open  rooted : Aiur.Optimized.Depth.erase cfg rootMsg = Aiur.Circuit.Erasure.message compiled.circuit.system { channel := entry.resolved.name, args := wires, result := output }
[2107] open  outside : rootMsg.channel ∉ cfg.names
[2108] open  arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]))
[2109] open  decoded : Aiur.WireValue.decode compiled.specialized.program.enums output = some (Aiur.Value.tuple IxCC.AiurBackend.BoundHookBelow.GF [])
[2110] open  callableId : String → ℕ
[2111] open  idOk : ∀ (x : String) (n : ℕ), id x = Except.ok n → n = callableId x
[2112] open  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
[2113] open  fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta
[2114] open  romWidths : List ℕ
[2115] open  hndRom : romWidths.Nodup
[2116] open  logBlowup : ℕ
[2117] open  extDegree : ℕ
[2118] open  romLayout : Aiur.MultiStarkSpec.RomLayout
[2119] open  hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w)
[2120] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace IxCC.AiurBackend.BoundHookBelow.GF)
[2121] open  airOk : List.Forall₂ Aiur.MultiStarkBridge.CircuitAirSatisfied (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces
[2122] open  fixedValid : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system) callableId (Aiur.MultiStarkSpec.lowerFixedTables fixedMaps logBlowup) (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces)
[2123] open  enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
[2124] open  acc : ℕ → ℕ → ℕ → K
[2125] open  accInitial : ℕ → K
[2126] open  accFinal : ℕ → K
[2127] open  hstage2 : ∀ (j : ℕ) (hj : j < (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length), Aiur.MultiStarkBridge.CircuitStage2Satisfied embed β γ (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)[j] traces[j] (acc j) (accInitial j) (accFinal j)
[2128] open  hclose : (List.map (fun j => accFinal j - accInitial j) (List.range (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout).length)).sum + (Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) (Aiur.Tiling.Bridge.encode callableId rootMsg)))⁻¹ + Aiur.MultiStarkBridge.ledgerLogUpSum embed β γ (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) = 0
[2129] open  hden : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, Aiur.MultiStarkSpec.fingerprint β γ (List.map (⇑embed) k) ≠ 0
[2130] open  hsep : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k') ≠ Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)
[2131] open  hnonroot : have L := Finsupp.mapDomain Aiur.Tiling.trimZeros (((List.zipWith Aiur.MultiStarkBridge.circuitLedger (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces).sum + fun₀ | Aiur.Tiling.Bridge.encode callableId rootMsg => 1) + Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf);
have Q := Aiur.MultiStarkBridge.logupClearedPoly L.support (fun k => Aiur.MultiStarkBridge.rlcEval γ (List.map (⇑embed) k)) fun k => embed (L k);
Q ≠ 0 → Polynomial.eval β Q ≠ 0
[2132] open  {bindSlope} : ℕ
[2133] open  {bindSlack} : ℕ
[2134] open  {ptrSlope} : ℕ
[2135] open  {ptrSlack} : ℕ
[2136] open  {romDepth} : ℕ
[2137] open  hrowsCap : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ rowCap
[2138] open  hRowCap : rowCap ≤ 2 ^ 39
[2139] open  hrowsBound : Aiur.MultiStarkBridge.totalRows (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows
[2140] open  hbudget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout) traces < Aiur.Library.U32.Goldilocks.modulus
[2141] open  hromCnt : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
[2142] open  hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus
[2143] open  hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[2144] open  hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system) (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true
[2145] open  hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) rootMsg = Except.ok ()
[2146] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
[2147] open  hBound : bigPlan.isEmpty = false → ∀ (g : IxCC.Fir.FunId) (chip : String), (g, chip) ∈ bindings → IxCC.AiurBackend.CodecBytesBoundSound.BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip bindSlope bindSlack IxCC.AiurBackend.Lower.natLimit
[2148] open  hEmpty : bigPlan.isEmpty = true → bindings = []
[2149] open  hFuelCap : minFuel < (bindSlope + 1) * IxCC.AiurBackend.Lower.natLimit
[2150] open  hParam : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel compiled.circuit.inlined.program.functions.length compiled.circuit.inlined.maxExpandDepth bindSlope bindSlack ptrSlope ptrSlack romDepth = true
[2151] open  hRom : have rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces);
ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) ≤ ptrSlope * romDepth
[2152] open (local)  a : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[2153] open (local)  a : a ∈ rom.entries
[2154] open (local)  b : IxCC.AiurBackend.BoundHookBelow.GF × List IxCC.AiurBackend.BoundHookBelow.GF
[2155] open (local)  a : b ∈ rom.entries
[2156] open (local)  a : a.1 = b.1
[2157] open (local)  a : a.2.length = b.2.length
[2158] open  {pB} : IxCCAiur.IxVM.VerifyParams
[2159] open  {shards} : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput
[2160] open  hTopo : IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered V pB b shards
[2161] open  rtB : IxCCAiur.IxVM.IxonWire.WRoleTable
[2162] open  stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv
[2163] open  dsB : List (Ix.Kernel.Declaration Ix.Kernel.Mode.anon)
[2164] open  evB : Ix.Kernel.Evidences Ix.Kernel.Mode.anon
[2165] open  preB : Bool
[2166] open  resB : Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon
[2167] open  execs : List (IxCCAiur.IxVM.ClaimVerify.LoadedEnv × List IxCCAiur.IxVM.Wire.Addr64 × Ix.Kernel.FinalEnv Ix.Kernel.Mode.anon × Ix.Kernel.Env Ix.Kernel.Mode.anon)
[2168] open  a : IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pB b rtB stB dsB evB preB resB
[2169] open  a : List.Forall₂ (fun s ex => IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs
[2170] open  {F} : Type
[2171] open  [inst] : Field F
[2172] open  [inst] : DecidableEq F
[2173] open  {encoder} : IxCC.Fir.FunId
[2174] open  {P} : IxCC.Fir.Program
[2175] open  {plan} : IxCC.AiurBackend.BigNatLower.BigNatPlan
[2176] open  {s} : Aiur.Generic.Source F
[2177] open  {skip} : List String
[2178] open  {fns} : List IxCC.AiurBackend.Lower.Fn
[2179] open  {d} : IxCC.AiurBackend.WitnessIO.DataByteListDesc
[2180] open  {ids} : List IxCC.Fir.FunId
[2181] open  {spec?} : Option IxCC.AiurBackend.StreamElimBridge.F13StageASpec
[2182] open  {codecs} : List IxCC.AiurBackend.StreamElimStageB.StageBSpec
[2183] open  {closed} : List String
[2184] open  {extSet} : List String
[2185] open  {sub} : List String
[2186] open  {ret} : List (String × IxCC.AiurBackend.StreamElimBridge.RetSafety)
[2187] open  {slope} : ℕ
[2188] open  {slack} : ℕ
[2189] open  {cap} : ℕ
[2190] open  impl : IxCC.AiurBackend.StreamBindings.GuardedImplementations encoder P cert plan s skip lp fns d ids spec? codecs
[2191] open  fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F
[2192] open  lib : IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true
[2193] open  hk : IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld s = true
[2194] open  hb : IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld s = true
[2195] open  h3 : IxCC.AiurBackend.Blake3Spec.checkBlake3World s = true
[2196] open  stage : IxCC.AiurBackend.StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d (List.map IxCC.AiurBackend.Lower.funName ids) closed extSet sub ret spec? codecs = true
[2197] open  hs : 63 ≤ slope
[2198] open  ht : 139 ≤ slack
[2199] open  hc : cap ≤ IxCC.AiurBackend.Lower.natLimit
[2200] open  g : IxCC.Fir.FunId
[2201] open  a : g ∈ ids
[2202] open  fd : IxCC.Fir.Fun
[2203] open  a : P.fun? g = some fd
[2204] open  a : g < P.size
[2205] open  a : n < cap
[2206] open  vs : List IxCC.Fir.Val
[2207] open  ws : List (Aiur.SourceValue F)
[2208] open  h : Aiur.Heap F
[2209] open  r : Aiur.SourceValue F
[2210] open  h' : Aiur.Heap F
[2211] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[2212] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn g).params vs
[2213] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[2214] open  a : IxCC.AiurBackend.ScalarGuard.Allowed encoder g vs
[2215] open  {front} : Option IxCC.AiurBackend.Driver.Front
[2216] open  {fold} : Bool
[2217] open  impl : IxCC.AiurBackend.StreamBindings.GuardedLinked l
[2218] open  cut : IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold
[2219] open  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[2220] open  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[2221] open  a : l.loweredRaw? = some lp
[2222] open  a : l.loweredPreFuse? = some run
[2223] open  a : l.paramsDesc? = some desc
[2224] open  a : l.bigNatPlan.isEmpty = false
[2225] open (local)  f : IxCC.Fir.FunId
[2226] open (local)  a : f ∉ l.boundFunIds
[2227] open (local)  vs : List IxCC.Fir.Val
[2228] open (local)  a : f ∈ l.boundFunIds
[2229] open (local)  fd : IxCC.Fir.Fun
[2230] open (local)  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[2231] open (local)  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[2232] open (local)  d' : ℕ
[2233] open (local)  a : d' < cap
[2234] open (local)  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[2235] open (local)  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[2236] open (local)  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[2237] open (local)  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[2238] open (local)  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[2239] open (local)  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[2240] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2241] open (local)  a : guard.allowed f vs
[2242] open  impl : IxCC.AiurBackend.StreamBindings.Implementations P cert plan s skip lp fns d ids spec? codecs
[2243] open  f : IxCC.Fir.FunId
[2244] open  a : f ∈ ids
[2245] open  a : P.fun? f = some fd
[2246] open  a : f < P.size
[2247] open  d' : ℕ
[2248] open  a : d' < cap
[2249] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) f fd) vs ws
[2250] open  a : IxCC.Fir.Shape.ValsOk cert IxCC.AiurBackend.TypedBackward.dummyEnc (cert.fn f).params vs
[2251] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) lp d (List.map IxCC.AiurBackend.Lower.funName ids) spec? codecs) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2252] open  impl : IxCC.AiurBackend.StreamBindings.Linked l
[2253] open (local)  lp : IxCC.AiurBackend.TypedLower.LoweredProgram
[2254] open (local)  run : IxCC.AiurBackend.TypedLower.LoweredProgram
[2255] open (local)  desc : IxCC.AiurBackend.ParamsEntry.ParamsDesc
[2256] open (local)  a : l.loweredRaw? = some lp
[2257] open (local)  a : l.loweredPreFuse? = some run
[2258] open (local)  a : l.paramsDesc? = some desc
[2259] open (local)  a : l.bigNatPlan.isEmpty = false
[2260] open (local)  sp : IxCC.AiurBackend.StreamElimStageB.StageBSpec
[2261] open (local)  a : sp ∈ w.2.2.2.2.2
[2262] open (local)  g : IxCC.Fir.FunId
[2263] open (local)  a : g ∈ l.boundFunIds
[2264] open (local)  a : IxCC.AiurBackend.Lower.funName g = sp.fnName
[2265] open (local)  a : IxCC.AiurBackend.Lower.funName g ≠ spec.fnName
[2266] open (local)  a : ∀ sp ∈ w.2.2.2.2.2, IxCC.AiurBackend.Lower.funName g ≠ sp.fnName
[2267] open  a : f ∈ l.boundFunIds
[2268] open  a : (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).fun? f = some fd
[2269] open  a : f < (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork).size
[2270] open  ws : List (Aiur.SourceValue IxCC.AiurBackend.Driver.F)
[2271] open  h : Aiur.Heap IxCC.AiurBackend.Driver.F
[2272] open  r : Aiur.SourceValue IxCC.AiurBackend.Driver.F
[2273] open  h' : Aiur.Heap IxCC.AiurBackend.Driver.F
[2274] open  a : IxCC.AiurBackend.BigNatWholeProof.BTVRs (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps l.lowered.cert l.bigNatPlan (IxCC.AiurBackend.BigNatWholeProof.bigFast (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert) f fd) vs ws
[2275] open  a : IxCC.Fir.Shape.ValsOk l.lowered.cert IxCC.AiurBackend.TypedBackward.dummyEnc (l.lowered.cert.fn f).params vs
[2276] open  a : IxCC.AiurBackend.Backward.EvalFnN (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry] l.prepared.environment.source.world run.program.functions) lp desc.byteListDesc (List.map IxCC.AiurBackend.Lower.funName l.boundFunIds) w.2.2.2.2.1 w.2.2.2.2.2) d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2277] open  {src} : IxCC.Src.Program
[2278] open  ok : IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29 src l = true
[2279] open  room : 1 ≤ slack
[2280] open (local)  j : IxCC.Fir.FunId
[2281] open (local)  a : j ∈ l.boundFunIds
[2282] open (local)  a : f ∈ [g]
[2283] open (local)  a : IxCC.AiurBackend.Backward.EvalFnN world d' (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName f)) ws h r h'
[2284] open  {w} : Aiur.Generic.SourceSemantics.World F
[2285] open  {vs} : List IxCC.Fir.Val
[2286] open  {ws} : List (Aiur.SourceValue F)
[2287] open  {h} : Aiur.Heap F
[2288] open  {h'} : Aiur.Heap F
[2289] open  {r} : Aiur.SourceValue F
[2290] open  enc : IxCC.AiurBackend.StreamBindings.ScalarEncoder P cert plan w g
[2291] open  fc : IxCC.AiurBackend.Gadgets.FieldCompatible F
[2292] open  kw : IxCC.AiurBackend.KernelPrimSpec.KernelPrimWorld w
[2293] open  hf : P.fun? g = some fd
[2294] open  args : IxCC.AiurBackend.BigNatWholeProof.BTVRs P cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) h (IxCC.AiurBackend.BigNatWholeProof.paramBigReps cert plan (IxCC.AiurBackend.BigNatWholeProof.bigFast P cert) g fd) vs ws
[2295] open  ev : IxCC.AiurBackend.Backward.EvalFnN w n (IxCC.AiurBackend.Lower.qualified (IxCC.AiurBackend.Lower.funName g)) ws h r h'
[2296] open  valid : IxCC.AiurBackend.ScalarGuard.Allowed g g vs
[2297] open (local)  k : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingKind
[2298] open (local)  a : k ∈ IxCC.AiurBackend.StreamBindings.shipped29B2M16Bindings
[2299] open  h : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2300] open  V₀ : Type w
[2301] open  [inst] : Ix.Kernel.SetTheory V₀
[2302] open  {pins} : IxCC.Correct.Ep1Bridge.Pins
[2303] open  {exe} : ByteArray
[2304] open  {bin} : ByteArray
[2305] open  {thm} : ByteArray
[2306] open  {eqs} : Option ByteArray
[2307] open  {theoremLimits} : Ix.Kernel.Admission.Limits
[2308] open  {out} : IxCC.Correct.Ep1Bridge.Cells.Checked
[2309] open  h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out
[2310] open (local)  args : List (List ℕ)
[2311] open (local)  a : IxCC.X86.Exe.Process.ArgsOk args
[2312] open (local)  s₀ : IxCC.X86.ByteEval.State
[2313] open (local)  a : IxCC.Correct.LoadedFile exe args s₀
[2314] open (local)  σ : List IxCC.X86.Exe.Process.Sys
[2315] open (local)  a : IxCC.Correct.FileTrace exe s₀ σ
[2316] open (local)  e : IxCC.X86.Exe.Process.Sys
[2317] open (local)  a : e ∈ σ
[2318] open (local)  s : IxCC.X86.ByteEval.State
[2319] open (local)  a : IxCC.Correct.FileRun exe s₀ σ s
[2320] open (local)  a : IxCC.X86.Word
[2321] open (local)  a : ¬IxCC.Correct.Writable exe a
[2322] open (local)  a : IxCC.Correct.exitStatus σ = some 0
[2323] open (local)  a : IxCC.Correct.stdout σ = [35, 49, 10]
[2324] open (local)  fd : IxCC.X86.Word
[2325] open (local)  b : List UInt8
[2326] open (local)  r : IxCC.X86.Word
[2327] open (local)  a : IxCC.X86.Exe.Process.Sys.read fd b r ∈ σ₂
[2328] open (local)  N : Ix.Kernel.Model V out.t.kenv
[2329] open  {externTable} : IxCC.X86.ExternTable
[2330] open  {extractAddrNames} : IxCC.Ixon.V3.Env → Std.HashMap IxCC.Ixon.Address (List String)
[2331] open  {extEnv?} : Option ByteArray
[2332] open  {extEq?} : Option ByteArray
[2333] open  {ll} : IxCC.Rt.Rc.Array.ListLayout
[2334] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedV4
[2335] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames exe extEnv? extEq? limits ll = Except.ok vg
[2336] open (local)  a : extEnv? = some b
[2337] open (local)  V : Type u
[2338] open (local)  a : 64 ≤ i
[2339] open (local)  a : i < ce.checked.bytes.size
[2340] open (local)  a : IxCC.Ixon.Address.blake3Pure ce.checked.bytes = claim.exeCore
[2341] open (local)  M : Ix.Kernel.Model V (IxCC.Correct.EnvReading.ofAccepted acc).kenv
[2342] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = Except.ok vg
[2343] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGrounded
[2344] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = Except.ok vg
[2345] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4
[2346] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = Except.ok vg
[2347] open (local)  M : Ix.Kernel.Model V r.kenv
[2348] open  {vg} : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes
[2349] open  h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = Except.ok vg
[2350] open  {front} : IxCC.AiurBackend.Driver.Front
[2351] open  c : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure front idx fun d => List.map Aiur.Value.field (List.ofFn d)
[2352] open  hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack
[2353] open  {groups} : List (String × List String)
[2354] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id
[2355] open  {ex} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2356] open  {entryIdx} : ℕ
[2357] open  {packageBytes} : ByteArray
[2358] open  {sourceBytes} : ByteArray
[2359] open  {pinnedPkgDigest} : ByteArray
[2360] open  {pinnedVkDigest} : ByteArray
[2361] open  hb : Ix.Cert.ProgramBridge.buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = Except.ok ⟨id, cert⟩
[2362] open  hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = Except.ok ex
[2363] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertOf cert ex entryIdx = Except.ok key
[2364] open  hfixed : Ix.Cert.MultiStark.Pinned.noFixedOk key = false
[2365] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true
[2366] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2367] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)).fixedTables) = true
[2368] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[2369] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39)) = true
[2370] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (prof.bounds.shards + 1)) (adv vk) W
[2371] open (local)  out : A → ByteArray × ByteArray × ByteArray
[2372] open (local)  a : work ≤ 2 ^ 60
[2373] open (local)  a : work ≤ 2 ^ 80
[2374] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth
[2375] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap) = true
[2376] open  {frontF} : IxCC.AiurBackend.Driver.Front
[2377] open  {idxF} : ℕ
[2378] open  cF : IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow IxCCAiur.Frontend.verifyElabIxonLitePure frontF idxF fun d => List.map Aiur.Value.field (List.ofFn d)
[2379] open  {ptrSlopeF} : ℕ
[2380] open  {ptrSlackF} : ℕ
[2381] open  hbudF : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly cF.P4) cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF
[2382] open  {groupsF} : List (String × List String)
[2383] open  {idF} : String → Except String ℕ
[2384] open  {certF} : Ix.Cert.ProgramBridge.CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF
[2385] open  {exF} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2386] open  {entryIdxF} : ℕ
[2387] open  {keyF} : Cryptix.CertiFRI.P3.Wire.Key
[2388] open  {sysF} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[2389] open  {packageBytesF} : ByteArray
[2390] open  {vkBytesF} : ByteArray
[2391] open  {sourceBytesF} : ByteArray
[2392] open  {pinnedPkgDigestF} : ByteArray
[2393] open  {pinnedVkDigestF} : ByteArray
[2394] open  hbF : Ix.Cert.ProgramBridge.buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = Except.ok ⟨idF, certF⟩
[2395] open  hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = Except.ok exF
[2396] open  hkF : Ix.Cert.ProgramBridge.formalKeyOfCertOf certF exF entryIdxF = Except.ok keyF
[2397] open  hsysF : keyF.toPinnedSystem = some sysF
[2398] open  hdecF : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesF = some keyF
[2399] open  hkeyF : Ix.Cert.MultiStark.Pinned.keyOk keyF = true
[2400] open  hbaseF : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyF = true
[2401] open  hplainF : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyF = true
[2402] open  hfixedF : Ix.Cert.MultiStark.Pinned.noFixedOk keyF = false
[2403] open  hrootF : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certF (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)) entryIdxF = true
[2404] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF = true
[2405] open  hTF : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[2406] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2407] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39)) = true
[2408] open  hblF : keyF.params.logBlowup = 2
[2409] open  hqnF : 128 ≤ keyF.params.numQueries
[2410] open  hqpowF : keyF.params.queryPowBits = 20
[2411] open  {frontV} : IxCC.AiurBackend.Driver.Front
[2412] open  {idxV} : ℕ
[2413] open  cV : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow frontV idxV fun d => List.map Aiur.Value.field (List.ofFn d)
[2414] open  {ptrSlopeV} : ℕ
[2415] open  {ptrSlackV} : ℕ
[2416] open  hbudV : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative (IxCC.AiurBackend.StructuredEntry.functionsOnly (cV.P4 1 0)) (cV.shape 1 0) (cV.sched 1 0) (cV.linked 1 0).bigNatPlan ptrSlopeV ptrSlackV
[2417] open  {groupsV} : List (String × List String)
[2418] open  {idV} : String → Except String ℕ
[2419] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) idV
[2420] open  {exV} : Aiur.Execution.Export Ix.Cert.MultiStark.Fp
[2421] open  {entryIdxV} : ℕ
[2422] open  {keyV} : Cryptix.CertiFRI.P3.Wire.Key
[2423] open  {packageBytesV} : ByteArray
[2424] open  {vkBytesV} : ByteArray
[2425] open  {sourceBytesV} : ByteArray
[2426] open  {pinnedPkgDigestV} : ByteArray
[2427] open  {pinnedVkDigestV} : ByteArray
[2428] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf (cV.linked 1 0).prepared.environment.source (cV.publicEntry 1 0) groupsV = Except.ok ⟨idV, certV⟩
[2429] open  hexV : (cV.linked 1 0).prepared.environment.source.exportExecution [cV.publicEntry 1 0] = Except.ok exV
[2430] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV entryIdxV = Except.ok keyV
[2431] open  hsysV : keyV.toPinnedSystem = some sysV
[2432] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesV = some keyV
[2433] open  hkeyV : Ix.Cert.MultiStark.Pinned.keyOk keyV = true
[2434] open  hbaseV : Ix.Cert.MultiStark.Pinned.keyedBaseOk keyV = true
[2435] open  hplainV : Ix.Cert.MultiStark.Pinned.keyedPlainOk keyV = true
[2436] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk keyV = false
[2437] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) entryIdxV = true
[2438] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[2439] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)).fixedTables) = true
[2440] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2441] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39)) = true
[2442] open  hblV : keyV.params.logBlowup = 2
[2443] open  hqnV : 128 ≤ keyV.params.numQueries
[2444] open  hqpowV : keyV.params.queryPowBits = 20
[2445] open (local)  adv : ByteArray × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[2446] open (local)  a : ∀ (vks : ByteArray × ByteArray), (adv vks).QueryBound Q
[2447] open (local)  a : ∀ (vks : ByteArray × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) (adv vks) W
[2448] open (local)  outF : A → ByteArray × ByteArray × ByteArray
[2449] open (local)  outV : A → ByteArray × ByteArray × ByteArray
[2450] open (local)  a : work2 ≤ 2 ^ 60
[2451] open (local)  a : work2 ≤ 2 ^ 80
[2452] open  {rowCapF} : ℕ
[2453] open  {rowCapV} : ℕ
[2454] open  hDepthCapF : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth
[2455] open  hHfuelF : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF) = true
[2456] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth 1 0
[2457] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV (cV.minFuel 1 0) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth (cV.bindSlope 1 0) (cV.bindSlack 1 0) ptrSlopeV ptrSlackV (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV) = true
[2458] open  {fuelEraseMin} : ℕ
[2459] open  {constFold} : Bool
[2460] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched true false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true true profileRows = Except.ok l
[2461] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true
[2462] CI  hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true
[2463] open  {pCfg} : Ix.Cert.ProgramBridge.PerChipConfig
[2464] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id
[2465] open  hb : Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = Except.ok ⟨id, pc⟩
[2466] open  hex : l.prepared.environment.source.exportExecution [l.entry] = Except.ok ex
[2467] open  hk : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx = Except.ok key
[2468] open  hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)) entryIdx = true
[2469] open  hpin : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest = true
[2470] open  hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex)).fixedTables) = true
[2471] open  hCount : pc.cert.compiled.inlined.program.functions.length = 1706
[2472] open  hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5
[2473] open  hFuel : fuelEraseMin = 4611686018427387903
[2474] open  hFold : constFold = true
[2475] open  hPtrSlope : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1
[2476] open  hPtrSlack : IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54
[2477] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[2478] open (local)  outB : A → ByteArray × ByteArray × ByteArray
[2479] open (local)  outA : A → ByteArray × ByteArray × ByteArray
[2480] open  {u32D} : ℕ
[2481] open  c : IxCCAiur.IxVM.CompiledVerifyBridge.CertifiedIxVMLinkedBelow front idx (fun d => List.map Aiur.Value.field (List.ofFn d)) 8 (15 * u32D + 22)
[2482] open  hentries : c.linked.prepared.entries = [c.publicEntry]
[2483] open  {pc} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id
[2484] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg = Except.ok ⟨id, pc⟩
[2485] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth
[2486] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth c.bindSlope c.bindSlack ptrSlope ptrSlack (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap) u32D c.constFoldFlag = true
[2487] open  {vcert} : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2488] open  {callableId} : String → ℕ
[2489] open  h : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[2490] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId idx = true
[2491] open  limit : cap ≤ 2 ^ 39
[2492] open (local)  a : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2493] open (local)  b : Ix.Cert.MultiStark.Fp × List Ix.Cert.MultiStark.Fp
[2494] open (local)  a : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2495] open (local)  a : a ∈ (vcert.base.compiled.traceROM rom).entries
[2496] open (local)  b : Ix.Cert.MultiStark.Fp × Aiur.Value Ix.Cert.MultiStark.Fp
[2497] open (local)  a : b ∈ (vcert.base.compiled.traceROM rom).entries
[2498] open (local)  a : a.2.type = b.2.type
[2499] open  {row} : List Ix.Cert.MultiStark.Fp
[2500] open  verified : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2501] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑k.vmIdx = true
[2502] open  vcert : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf source entry id
[2503] open  {args} : List Ix.Cert.MultiStark.Fp
[2504] open  {vrows} : List (Aiur.Optimized.Vectorize.VecPlanRow Ix.Cert.MultiStark.Fp)
[2505] open  romBound : rom.entries.length ≤ cap
[2506] open  signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2507] open  rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root = Aiur.Circuit.Erasure.message vcert.base.compiled.system { channel := entry, args := wires, result := output }
[2508] open  outside : root.channel ∉ vcert.base.cfg.names
[2509] open  rowBound : vcert.vplan.weightedRowCount vrows ≤ cap
[2510] open  capBound : cap ≤ 2 ^ 39
[2511] open  checked : vcert.vplan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root vrows = Except.ok ()
[2512] open  arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires (Aiur.entryValues (List.map Aiur.Value.field args))
[2513] open  decoded : Aiur.WireValue.decode vcert.base.specialized.program.enums output = some (Aiur.Value.tuple Ix.Cert.MultiStark.Fp [])
[2514] open  names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup
[2515] open  widths : List ℕ
[2516] open  nodup : widths.Nodup
[2517] open  layout : Aiur.MultiStarkSpec.RomLayout
[2518] open  isZk : Bool
[2519] open  numQueries : ℕ
[2520] open  intervals : ℕ → List (ℕ × ℕ)
[2521] open  disjoint : ∀ w ∈ widths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (intervals w)
[2522] open  traces : List (Aiur.MultiStarkBridge.CircuitTrace Ix.Cert.MultiStark.Fp)
[2523] open  satisfied : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries Aiur.MultiStarkSpec.LookupGroupPolicy.friAware root (Aiur.MultiStarkBridge.memsegPreambleLedger widths intervals) traces
[2524] open  rowBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ cap
[2525] open  romBound : (Aiur.MultiStarkBridge.extractWidthROM widths layout (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ cap
[2526] open  budget : Aiur.MultiStarkBridge.systemLookupBudget (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps widths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree layout isZk numQueries) traces < Aiur.Library.U32.Goldilocks.modulus
[2527] open  romCount : List.Forall₂ (fun w tr => (Aiur.MultiStarkBridge.extractRomEntries w layout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus) widths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
[2528] open  widthBound : ∀ w ∈ widths, w < Aiur.Library.U32.Goldilocks.modulus
[2529] open  memBound : ∀ c ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base, ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus
[2530] open  shaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system) (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true
[2531] open  initial : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext (Aiur.Circuit.Erasure.rawROM { entries := [] }) root = Except.ok ()
[2532] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf source entry id
[2533] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert
[2534] open  {rows} : List (Aiur.Circuit.WeightedRow Ix.Cert.MultiStark.Fp)
[2535] open  {heap} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2536] open  rowBound : rows.length ≤ cap
[2537] open  cells : Aiur.HeapInROM (cert.compiled.traceROM rom) heap
[2538] open  trace : (cert.compiled.traceROM rom).Valid
[2539] open  vm : Aiur.Generic.OpenSource.EvalFnBounded source.world (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) entry (List.map Aiur.Value.field (List.ofFn (IxVM.Refinement.packDigest (Address.b2m16 claim.ser)))) [] (Aiur.Value.tuple []) heap
[2540] open (local)  kv : IxCCAiur.IxVM.Wire.DigestWords × IxCCAiur.IxVM.Wire.ByteList
[2541] open (local)  a : kv ∈ p.consts
[2542] open (local)  a : kv ∈ p.blobs
[2543] open (local)  a : kv ∈ p.roles
[2544] open (local)  a : kv ∈ p.trees
[2545] open (local)  a : kv ∈ p.advice
[2546] open (local)  z : Bool
[2547] open (local)  key : ByteArray
[2548] open (local)  allowed : ByteArray
[2549] open (local)  other : ByteArray
[2550] open (local)  idx : Ix.Cert.Aggr.V7Child.EntryIndex
[2551] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope z key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) rootEnv = Except.ok ()
[2552] open  ok : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted k claim env
[2553] open (local)  old : Ix.Cert.IxVMBridge.Digest8
[2554] open  execution : IxCCAiur.IxVM.V7VerifiedLeaf.Applied cap cert env
[2555] open  {idx} : Ix.Cert.Aggr.V7Child.EntryIndex
[2556] open  {d} : Ix.Cert.IxVMBridge.Digest16
[2557] open  h : Ix.Cert.IxVMBridge.ClaimsFor (↑idx) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[2558] open  {h} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2559] open  {h'} : Aiur.Heap Ix.Cert.MultiStark.Fp
[2560] open  wrap : Aiur.Generic.SourceSemantics.ObsFn (Ix.Cert.Aggr.V7Child.W s) "AggregationV7::aggr_wrap" (Ix.Cert.Aggr.V7Child.wrapArgs 0 vmAddr selfAddr vmIdx aggrIdx (IxVM.Refinement.packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) (IxVM.Refinement.packDigest (Address.b2m16 statement))) h r h' cs
[2561] open  a : Address
[2562] open  size : a.hash.size = 64
[2563] open  {specialized} : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim]
[2564] open  compiled : Aiur.Optimized.GenericArtifact specialized
[2565] open  physical : Aiur.Optimized.Physical.Prepared compiled.artifact
[2566] open  a : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg
[2567] open  a : cfg.bits ≤ 24
[2568] open  a : plan.WellFormedActivation
[2569] open  {rom} : Aiur.WidthROM IxVM_A.F
[2570] open  a : rom.Valid
[2571] open  a : rom.entries.length ≤ 2 ^ 39
[2572] open  d : IxVM.Refinement.Digest
[2573] open  {wires} : List (Aiur.WireValue IxVM_A.F)
[2574] open  {output} : Aiur.WireValue IxVM_A.F
[2575] open  {result} : Aiur.Value IxVM_A.F
[2576] open  a : Aiur.Circuit.Erasure.Signed compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2577] open  {root} : Aiur.Circuit.Message IxVM_A.F
[2578] open  a : Aiur.Optimized.Depth.erase cfg root = Aiur.Circuit.Erasure.message compiled.system { channel := IxVM.Refinement.verifyClaim, args := wires, result := output }
[2579] open  a : root.channel ∉ cfg.names
[2580] open  {rows} : List (Aiur.Circuit.WeightedRow IxVM_A.F)
[2581] open  a : rows.length ≤ 2 ^ 39
[2582] open  a : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok ()
[2583] open  a : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues [IxVM.Refinement.digestValue d])
[2584] open  a : Aiur.WireValue.decode specialized.program.enums output = some result
[2585] open (local)  c : Aiur.Generic.SourceSemantics.Call IxVM_A.F
[2586] open (local)  v : Aiur.SourceValue IxVM_A.F
[2587] open  {kb} : ByteArray
[2588] open  {r} : Aiur.SourceValue MultiStark.F
[2589] open  seen : Refine.Aggr.ChildObserved fuel kb h r
[2590] open (local)  c : StarkWire.U64List
[2591] open (local)  a : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[2592] open (local)  a : StarkWire.u64ListLen c ≤ 18
[2593] open  {tbl} : MultiStark.FixedIxvmKey.FlatIxvmTables
[2594] open  {C} : StarkWire.SysCircuitList
[2595] open  {I} : StarkWire.OptIdxList
[2596] open  {A} : StarkWire.NatList
[2597] open  {av} : Aiur.SourceValue MultiStark.F
[2598] open  {idv} : Aiur.SourceValue MultiStark.F
[2599] open  {prv} : Aiur.SourceValue MultiStark.F
[2600] open  {t} : Aiur.Heap MultiStark.F
[2601] open  {cs} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2602] open  checked : Refine.Aggr.FixedActive.check s tbl C I = true
[2603] open  ha : Refine.RepNatList h A av
[2604] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::select_active_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av] h (Aiur.Value.tuple [idv, prv]) t cs
[2605] open  {vi} : Aiur.SourceValue MultiStark.F
[2606] open  {ai} : Aiur.SourceValue MultiStark.F
[2607] open  {aidx} : Aiur.SourceValue MultiStark.F
[2608] open  {vb} : Aiur.SourceValue MultiStark.F
[2609] open  {dh} : Aiur.SourceValue MultiStark.F
[2610] open  {vpd} : Aiur.SourceValue MultiStark.F
[2611] open  {addr1} : Aiur.SourceValue MultiStark.F
[2612] open  {as1} : Aiur.SourceValue MultiStark.F
[2613] open  {w1} : Aiur.SourceValue MultiStark.F
[2614] open  {as2} : Aiur.SourceValue MultiStark.F
[2615] open  {addr2} : Aiur.SourceValue MultiStark.F
[2616] open  {as3} : Aiur.SourceValue MultiStark.F
[2617] open  {w2} : Aiur.SourceValue MultiStark.F
[2618] open  {astop} : Aiur.SourceValue MultiStark.F
[2619] open  {mV} : Aiur.Heap MultiStark.F
[2620] open  {mA} : Aiur.Heap MultiStark.F
[2621] open  {m1} : Aiur.Heap MultiStark.F
[2622] open  {mh} : Aiur.Heap MultiStark.F
[2623] open  {mpd} : Aiur.Heap MultiStark.F
[2624] open  {m2} : Aiur.Heap MultiStark.F
[2625] open  {m3} : Aiur.Heap MultiStark.F
[2626] open  {m4} : Aiur.Heap MultiStark.F
[2627] open  {m5} : Aiur.Heap MultiStark.F
[2628] open  {cV} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2629] open  {cA} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2630] open  {cs1} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2631] open  {csh} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2632] open  {cspd} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2633] open  {c2} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2634] open  {c3} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2635] open  {c4} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2636] open  {c5} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2637] open  ev1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream" [Aiur.Value.field 3, aidx, Aiur.Value.field 144] h vb m1 cs1
[2638] open  evh : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::hash" [vb] m1 dh mh csh
[2639] open  evp : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "B2M16::pack_digest" [dh] mh vpd mpd cspd
[2640] open  era1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [vb] mpd (Aiur.Value.tuple [addr1, as1]) m2 c2
[2641] open  eu1 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as1] m2 (Aiur.Value.tuple [w1, as2]) m3 c3
[2642] open  era2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_read_address" [as2] m3 (Aiur.Value.tuple [addr2, as3]) m4 c4
[2643] open  eu2 : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64" [as3] m4 (Aiur.Value.tuple [w2, astop]) m5 c5
[2644] open  evi : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w1] m5 vi mV cV
[2645] open  eai : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "UInt64::to_field" [w2] mV ai mA cA
[2646] open  {B} : StarkWire.BatchProof
[2647] open  {bv} : Aiur.SourceValue MultiStark.F
[2648] open  {found} : Aiur.SourceValue MultiStark.F
[2649] open  checked : Refine.Aggr.FixedBatch.check s = true
[2650] open  shared : Refine.StarkVerifier.FixedSource.check s = true
[2651] open  lengths : Refine.Aggr.FixedBatch.lengthCheck s = true
[2652] open  rep : Refine.RepBatch h B bv
[2653] open  ok : Refine.ProofDes.BatchProofOk 1 B
[2654] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_batch_fixed" [bv] h found h' cs
[2655] open  steps : Refine.Aggr.FixedBatch.Steps s B h t cs
[2656] open  fixed : Refine.Aggr.FixedBatch.FixedCalls s kb B cs
[2657] open  {cb} : ByteArray
[2658] open  key : WireBridge.FixedChild.checkKey kb = true
[2659] open  hk : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2660] open  r : Refine.Aggr.FixedBatch.ReadFacts cb B
[2661] open  steps : Refine.Aggr.FixedBatch.Calculations kb B
[2662] open  {pb} : ByteArray
[2663] open  enc : WireBridge.ofBytes pb.data.toList = StarkWire.encodeBatchProof 1 B
[2664] open  {dv} : Aiur.SourceValue MultiStark.F
[2665] open  ob : Refine.Aggr.FixedDispatch.BatchObs s dv cb r h h' cs
[2666] open (local)  name : String
[2667] open (local)  a : name ∈ Refine.retainedNames
[2668] open (local)  X : StarkWire.U64ListList
[2669] open (local)  a : Refine.RepU64ListList t X found
[2670] open  {d} : Refine.Aggr.B2M16.Addr64
[2671] open  {key} : Aiur.SourceValue MultiStark.F
[2672] open  {da} : Aiur.SourceValue MultiStark.F
[2673] open  {ad} : Aiur.SourceValue MultiStark.F
[2674] open  {out} : Aiur.SourceValue MultiStark.F
[2675] open  checks : Refine.Aggr.FixedBatch.sourceChecks s (Refine.Aggr.B2M16.b2m16Addr kb.data.toList) = true
[2676] open  hdv : Refine.Aggr.B2M16.RepAddr64 h d dv
[2677] open  index : Refine.Canon idx
[2678] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 0, key, dv, da, Refine.natV idx, ai, ad] h out h' cs
[2679] open  bound : Refine.FieldArgsBounded cs Refine.callBound
[2680] open (local)  a : WireBridge.FixedChild.checkKey kb = true
[2681] open (local)  a : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2682] open (local)  a : Refine.Aggr.FixedBatch.Calculations kb B
[2683] open (local)  tbl : MultiStark.FixedIxvmKey.FlatIxvmTables
[2684] open (local)  a : WireBridge.FixedChild.tableFor kb = some tbl
[2685] open (local)  a : Refine.Aggr.FixedBatch.TableFacts tbl B
[2686] open (local)  a : kb.size < 2 ^ 40
[2687] open (local)  a : Refine.ProofDes.szBatch 1 B < 2 ^ 40
[2688] open  table : WireBridge.FixedChild.tableFor kb = some tbl
[2689] open  charges : Refine.Aggr.FixedBatch.TableFacts tbl B
[2690] open  klen : kb.size < 2 ^ 40
[2691] open  plen : (Refine.Aggr.FixedBatch.encoded B).size < 2 ^ 40
[2692] open  ht : WireBridge.FixedChild.tableFor kb = some tbl
[2693] open  {spec} : Aiur.SourceValue MultiStark.F
[2694] open  {binding} : Aiur.SourceValue MultiStark.F
[2695] open  {cert} : Aiur.SourceValue MultiStark.F
[2696] open  ok : Refine.Aggr.FixedBinding.check s = true
[2697] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_bridge_cert" [spec, binding, cert, dv, da, vi, ai, ad] h r t cs
[2698] open  {od} : Aiur.SourceValue MultiStark.F
[2699] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r t cs
[2700] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r t cs
[2701] open  {kind} : Aiur.SourceValue MultiStark.F
[2702] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_binding" [kind, dv, da, vi, ai, ad, od] h r t cs
[2703] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r t cs
[2704] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r t cs
[2705] open  checks : Refine.Aggr.FixedBudget.programChecks s kb tbl = true
[2706] open  valid : WireBridge.FixedChild.checkKey kb = true
[2707] open (local)  a : Refine.Aggr.FixedBatch.TranscriptAndShards s kb B vc
[2708] open  {hv} : Aiur.SourceValue MultiStark.F
[2709] open  ck : Refine.Aggr.FixedBudget.check s tbl (WireBridge.FixedChild.sys kb) = true
[2710] open  maps : Refine.Aggr.FixedMaps.check s tbl = true
[2711] open  sys : (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1
[2712] open  facts : Refine.Aggr.FixedBatch.TableFacts tbl B
[2713] open  hh : Refine.RepShardHeaderList h B.headers hv
[2714] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (Aiur.Value.field 1) t cs
[2715] open  ok : Refine.Aggr.FixedChallenge.check s = true
[2716] open  pin : (WireBridge.FixedChild.sys kb).params.pinning = 1
[2717] open  literal : s.world.constant "FixedIxvmKey::TLIMBS" (Aiur.Generic.Ty.subst [] Aiur.Generic.Ty.field) = Except.ok (Aiur.Generic.Pattern.literal ↑(WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length)
[2718] open  pins : ∀ {h t : Aiur.Heap MultiStark.F} {hv nv : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Refine.StarkVerifier.RepHeaders h B.headers hv → Refine.StarkVerifier.RepRound h B.pinned nv → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (Aiur.Value.field 1) t calls → CompressWrapPure.pinsOk (WireBridge.FixedChild.sys kb).circuits (WireBridge.FixedChild.sys kb).prepIndices B.headers B.pinned = 1
[2719] open  limbs : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV (WireBridge.FixedChild.sys kb).transcriptLimbs.toL.length] h v t calls → Refine.RepU64List t (WireBridge.FixedChild.sys kb).transcriptLimbs v
[2720] open  cap : ∀ {h t : Aiur.Heap MultiStark.F} {v : Aiur.SourceValue MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls → Refine.StarkVerifier.RepDigestList t (CompressWrapPure.optCommitCap (WireBridge.FixedChild.sys kb).prepCommit) v
[2721] open  {mv} : Aiur.SourceValue MultiStark.F
[2722] open  {nv} : Aiur.SourceValue MultiStark.F
[2723] open  {z} : Aiur.SourceValue MultiStark.F
[2724] open  {l} : Aiur.SourceValue MultiStark.F
[2725] open  {f} : Aiur.SourceValue MultiStark.F
[2726] open  {input} : Aiur.SourceValue MultiStark.F
[2727] open  {calls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2728] open  bound : Refine.FieldArgsBounded calls Refine.callBound
[2729] open  sample : Refine.Lenient.SampleBound 64 calls
[2730] open  hm : Refine.RepBatchMessageList h B.messages mv
[2731] open  hn : Refine.RepOpenedRound h B.pinned nv
[2732] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h (Aiur.Value.tuple [z, l, f, input]) t calls
[2733] open  {NA} : ℕ
[2734] open  {NV} : ℕ
[2735] open  {vA} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2736] open  {vV} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool
[2737] open  {hvA} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[2738] open  {hvV} : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[2739] open  {d₀} : Cryptix.CertiFRI.P3.Digest
[2740] open  {dA} : Cryptix.CertiFRI.P3.Digest
[2741] open  {l} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[2742] open  {node} : Ix.Cert.Aggr.Recursion.ByteNode
[2743] open  hrA : kA.preprocessedCommit = some #[d₀]
[2744] open  hwA : kA.wireOk = true
[2745] open  hckA : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true
[2746] open  hkey : node.1 = vkA
[2747] open  haggr : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node
[2748] open  hroot : ∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest), (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) → Cryptix.CertiFRI.Merkle.root (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf Cryptix.CertiFRI.P3.DomainSep.v6Batch G) (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA
[2749] open  hne : dA ≠ d₀
[2750] open  {ap} : Refine.Aggr.B2M16.AllowedParams64
[2751] open  {ad} : StarkWire.Digest32Words
[2752] open  {od} : StarkWire.Digest32Words
[2753] open  {rootV} : Cryptix.CertiFRI.P3.Digest
[2754] open  pins : Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys kA kV = true
[2755] open  hdecV : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some kV
[2756] open  hrV : kV.preprocessedCommit = some #[rootV]
[2757] open  hidxV : ap.verifyIdx = idxV
[2758] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad false od
[2759] open (local)  a : WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2760] open  {rootA} : Cryptix.CertiFRI.P3.Digest
[2761] open  {idxA} : ℕ
[2762] open  hrA : kA.preprocessedCommit = some #[rootA]
[2763] open  hpinA : ap.selfVkAddr = Refine.Aggr.B2M16.b2m16Addr vkA.data.toList
[2764] open  hidxA : ap.aggrIdx = idxA
[2765] open  hkSize : vkA.size < 2 ^ 40
[2766] open  hchkA : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey vkA 18 = true
[2767] open  hchild : Refine.Aggr.FixedParent.Child kb ap ad true od
[2768] open (local)  a : node.2.2.size < 2 ^ 40
[2769] open (local)  a : WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 node.2.2 = true
[2770] open  hgates : Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node
[2771] open  hsize : node.2.2.size < 2 ^ 40
[2772] open  hacc : Ix.Cert.Aggr.Recursion.Accepts (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node
[2773] open  hgood : Ix.Cert.Aggr.RecursionPinned.twoKeyGood (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node
[2774] open  {k} : Cryptix.CertiFRI.P3.Wire.Key
[2775] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey vk = some k
[2776] open  hweak : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk cb pb = true
[2777] open  hdom : WireBridge.batchQuotientDomainOk k pb = true
[2778] open  hdeg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[2779] open  {n} : Aiur.Heap MultiStark.F
[2780] open  {ls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2781] open  {v} : Aiur.SourceValue MultiStark.F
[2782] open  {a} : Aiur.Heap MultiStark.F
[2783] open  {b} : Aiur.Heap MultiStark.F
[2784] open  {chCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2785] open  {entryCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2786] open  {outCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2787] open  claims : Refine.Aggr.FixedClaims.check s = true
[2788] open  bound : cb.size ≤ 8 * Refine.callBound + 7
[2789] open  ok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1
[2790] open  rest : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = StarkWire.ByteList.nil
[2791] open  rows : Refine.RepU64ListList h (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).val r
[2792] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs
[2793] open  channel : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 0] m (Refine.natV 1) n chCalls
[2794] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 10) a ls
[2795] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV idx) b entryCalls
[2796] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b out h' outCalls
[2797] open  {sys} : Aiur.SourceValue MultiStark.F
[2798] open  {allowed} : Aiur.SourceValue MultiStark.F
[2799] open  {unit} : Aiur.SourceValue MultiStark.F
[2800] open  {mid} : Aiur.Heap MultiStark.F
[2801] open  {child} : Aiur.Heap MultiStark.F
[2802] open  {d} : Aiur.Heap MultiStark.F
[2803] open  {e} : Aiur.Heap MultiStark.F
[2804] open  {loadCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2805] open  {childCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2806] open  {digestCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2807] open  {assertCalls} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[2808] open  hda : Refine.Aggr.B2M16.RepAddr64 h ap.selfVkAddr da
[2809] open  idx : Refine.Canon ap.aggrIdx
[2810] open  adOk : Refine.Aggr.WordsCanon ad
[2811] open  load : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h sys mid loadCalls
[2812] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r child childCalls
[2813] open  one : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_only_claim" [r] child v m cs
[2814] open  len : Aiur.Generic.SourceSemantics.ObsFn s.world MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>» [v] n (Refine.natV 18) a ls
[2815] open  entry : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_field" [v, Refine.natV 1] a (Refine.natV ap.aggrIdx) b entryCalls
[2816] open  allowedRead : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 2] b allowed d digestCalls
[2817] open  compare : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_assert_digest" [allowed, Refine.Aggr.wordsV ad] d unit e assertCalls
[2818] open  output : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_claim_digest" [v, Refine.natV 10] e out h' outCalls
[2819] open  loads : Refine.FieldArgsBounded loadCalls Refine.callBound
[2820] open  calls : Refine.FieldArgsBounded childCalls Refine.callBound
[2821] open  sample : Refine.Lenient.SampleBound 64 childCalls
[2822] open (local)  a : pb.size < 2 ^ 40
[2823] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey kb 18 = true
[2824] open  ok : Refine.Aggr.FixedComp.check s = true
[2825] open  steps : Refine.Aggr.FixedComp.Steps s
[2826] open  {c} : StarkWire.SysCircuit
[2827] open  {row} : Array ℕ
[2828] open  nodes : Refine.Aggr.FixedNode.Facts s row c
[2829] open  roots : Refine.Aggr.FixedRoots.Facts s row c
[2830] open  hw : Refine.StarkVerifier.CircuitWf c
[2831] open  {ctx} : CompressWrapPure.EvalCtx
[2832] open  {lch} : StarkWire.ExtGl
[2833] open  {fch} : StarkWire.ExtGl
[2834] open  {accp} : StarkWire.ExtGl
[2835] open  {naccp} : StarkWire.ExtGl
[2836] open  {alpha} : StarkWire.ExtGl
[2837] open  {inorm} : ℕ
[2838] open  {vm} : Aiur.SourceValue MultiStark.F
[2839] open  {vmn} : Aiur.SourceValue MultiStark.F
[2840] open  {vp} : Aiur.SourceValue MultiStark.F
[2841] open  {vpn} : Aiur.SourceValue MultiStark.F
[2842] open  {vs2} : Aiur.SourceValue MultiStark.F
[2843] open  {vs2n} : Aiur.SourceValue MultiStark.F
[2844] open  {vpub} : Aiur.SourceValue MultiStark.F
[2845] open  {vf} : Aiur.SourceValue MultiStark.F
[2846] open  {vl} : Aiur.SourceValue MultiStark.F
[2847] open  {vt} : Aiur.SourceValue MultiStark.F
[2848] open  hc : Refine.StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
[2849] open  hfch : Refine.ExtOk fch
[2850] open  halpha : Refine.ExtOk alpha
[2851] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_composition_fixed" [Refine.natV (row.getD 0 0), Refine.natV (row.getD 2 0), Refine.natV (StarkWire.natListLen c.zeros), Refine.natV (row.getD 5 0), Refine.natV (StarkWire.sysLookupListLen c.lookups), Refine.natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, Refine.extV lch, Refine.extV fch, Refine.extV accp, Refine.extV naccp, vf, vl, vt, Refine.extV alpha, Refine.natV inorm] h r h' cs
[2852] open  code : Refine.Aggr.FixedDispatch.check s = true
[2853] open  shared : Refine.Aggr.FixedDispatch.checkLeaf s = true
[2854] open  hb : Refine.FieldArgsBounded cs Refine.callBound
[2855] open  obs : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Aiur.Value.field 1, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out h' cs
[2856] open  args : Refine.FieldArgsBounded cs Refine.callBound
[2857] open  sample : Refine.Lenient.SampleBound 64 cs
[2858] open  {blob} : List UInt8
[2859] open  P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob
[2860] open  hbind : Refine.Aggr.FixedParent.BindingResult s kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od cs 17
[2861] open  hlink : Refine.Aggr.FixedParent.Linked s kb ap ad od cs
[2862] open  hnotNo : ∀ (opt : Aiur.SourceValue MultiStark.F), Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs opt → opt ≠ Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2863] open  hev : Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs Refine.Aggr.FixedDynamicBridge.noBridgeVal
[2864] open  {ExtStmt} : StarkWire.Digest32Words → Prop
[2865] open  hfalse : ¬ExtStmt od
[2866] open (local)  kind : Bool
[2867] open (local)  d : StarkWire.Digest32Words
[2868] open  {shape} : ℕ
[2869] open  hlo : 2 ≤ shape
[2870] open  hhi : shape ≤ 9
[2871] open  hwhole : Refine.Aggr.FixedParent.Whole kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od shape
[2872] open  ok : Refine.Aggr.FixedEntry.check s = true
[2873] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [ad, od] h r t cs
[2874] open  {ns} : StarkWire.SysNodeList
[2875] open  {vctx} : List (Aiur.SourceValue MultiStark.F)
[2876] open  ok : Refine.Aggr.FixedEval.check s = true
[2877] open  reads : Refine.Aggr.FixedNode.Reads s base ns
[2878] open  {f} : ℕ
[2879] open  hi : i < StarkWire.sysNodeListLen ns
[2880] open  hf : StarkWire.sysNodeListLen ns ≤ f ∨ i < f
[2881] open  hc : Refine.StarkVerifier.RepCtx h ctx vctx
[2882] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h r h' cs
[2883] open  checks : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[2884] open  read : Refine.Aggr.FixedBatch.ReadFacts cb B
[2885] open  samples : Refine.Lenient.SampleBound 64 cs
[2886] open  leaf : Refine.Aggr.FixedShardLoop.Leaf s kb B cs
[2887] open (local)  a : Refine.Lenient.SampleBound 64 vc
[2888] open (local)  a : Refine.Aggr.FixedShardLoop.Leaf s kb B vc
[2889] open  {args} : StarkWire.NatList
[2890] open  {gv} : CompressWrapPure.ExtTriple
[2891] open  {vg0} : Aiur.SourceValue MultiStark.F
[2892] open  {vg1} : Aiur.SourceValue MultiStark.F
[2893] open  {vg2} : Aiur.SourceValue MultiStark.F
[2894] open  ok : Refine.Aggr.FixedFingerprint.check s = true
[2895] open  sl : Refine.Canon (start + StarkWire.natListLen args) ∧ ∀ {j i : ℕ} {u v : Aiur.Heap MultiStark.F} {out : Aiur.SourceValue MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, args.toL[j]? = some i → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_id" [Refine.natV (start + j)] u out v trace → v = u ∧ out = Refine.natV i
[2896] open  below : StarkWire.vkIdsBelow args (StarkWire.sysNodeListLen ns) = true
[2897] open  eval : ∀ (i : ℕ) {out : Aiur.SourceValue MultiStark.F} {v : Aiur.Heap MultiStark.F} {trace : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, i < StarkWire.sysNodeListLen ns → Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::eval_at_fixed" (Refine.natV base :: Refine.natV i :: vctx) h out v trace → v = h ∧ Refine.RepExt h (CompressWrapPure.evalAtFuel ns ctx fuel i) out
[2898] open  hg0 : Refine.StarkVerifier.RepExt h gv.e0 vg0
[2899] open  hg1 : Refine.StarkVerifier.RepExt h gv.e1 vg1
[2900] open  hg2 : Refine.StarkVerifier.RepExt h gv.e2 vg2
[2901] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_fingerprint_fixed" (Refine.natV start :: Refine.natV (StarkWire.natListLen args) :: vg0 :: vg1 :: vg2 :: Refine.natV base :: vctx) h r t cs
[2902] open  ok : Refine.Aggr.FixedInputs.check s tbl = true
[2903] open  code : Refine.Aggr.FixedInputs.callCheck s = true
[2904] open  hb : base < 2 ^ 32
[2905] open  hi : Refine.Canon i
[2906] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_is_call_pull_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2907] open  {a} : Refine.Aggr.B2M16.Addr64
[2908] open  {expected} : Refine.Aggr.B2M16.Addr64
[2909] open  ok : Refine.Aggr.FixedKeyDigest.check s expected = true
[2910] open  ha : Refine.Aggr.B2M16.RepAddr64 h a v
[2911] open  ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r h' calls
[2912] open  {tl} : StarkWire.U64List
[2913] open  checked : Refine.Aggr.FixedLimbs.check s tl = true
[2914] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_tlimbs" [Aiur.Value.field 0, Refine.natV tl.toL.length] h out t cs
[2915] open  {aA} : Refine.Aggr.B2M16.Addr64
[2916] open  hda : Refine.Aggr.B2M16.RepAddr64 h aA da
[2917] open  ob : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [Aiur.Value.field 1, dv, da] h r h' cs
[2918] open  {lcount} : ℕ
[2919] open  {k} : ℕ
[2920] open  {inj} : CompressWrapPure.ExtTriple
[2921] open  {bv} : CompressWrapPure.ExtTriple
[2922] open  ok : Refine.Aggr.FixedLogup.check s = true
[2923] open  hfuel : StarkWire.sysNodeListLen ns ≤ fuel
[2924] open  hlc : lcount < 2 ^ 16
[2925] open  hk1 : 1 ≤ k
[2926] open  hk : k ≤ 8
[2927] open  hgv : Refine.StarkVerifier.TripOk gv
[2928] open  lks : StarkWire.SysLookupList
[2929] open  {acc} : StarkWire.ExtGl
[2930] open  {rem} : ℕ
[2931] open  {p0} : StarkWire.ExtGl
[2932] open  {p1} : StarkWire.ExtGl
[2933] open  {p2} : StarkWire.ExtGl
[2934] open  {r0} : StarkWire.ExtGl
[2935] open  {r1} : StarkWire.ExtGl
[2936] open  {r2} : StarkWire.ExtGl
[2937] open  hacc : Refine.ExtOk acc
[2938] open  mapped : Refine.Aggr.FixedRoots.Lookups s (start + j) lks
[2939] open  below : StarkWire.vkLookupsCovered lks (StarkWire.sysNodeListLen ns) = true
[2940] open  hj : j + StarkWire.sysLookupListLen lks = lcount
[2941] open  hg : g ≤ j
[2942] open  hr1 : 1 ≤ rem
[2943] open  hrk : rem ≤ k
[2944] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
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
[2945] open  ok : Refine.Aggr.FixedLookup.check s tbl = true
[2946] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_memseg_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[2947] open  ok : Refine.Aggr.FixedMaps.check s tbl = true
[2948] open  hi : i < tbl.circuits.size
[2949] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_circuit" [Refine.natV i] h out t cs
[2950] open  {base} : Aiur.SourceValue MultiStark.F
[2951] open  {zeros} : Aiur.SourceValue MultiStark.F
[2952] open  {nzeros} : Aiur.SourceValue MultiStark.F
[2953] open  {md} : Aiur.SourceValue MultiStark.F
[2954] open  {lookup} : Aiur.SourceValue MultiStark.F
[2955] open  {nlk} : Aiur.SourceValue MultiStark.F
[2956] open  {k} : Aiur.SourceValue MultiStark.F
[2957] open  {mw} : Aiur.SourceValue MultiStark.F
[2958] open  {pw} : Aiur.SourceValue MultiStark.F
[2959] open  {ph} : Aiur.SourceValue MultiStark.F
[2960] open  {s2w} : Aiur.SourceValue MultiStark.F
[2961] open  ok : Refine.Aggr.FixedMeta.check s tbl C = true
[2962] open  atCircuit : C.toL[i]? = some c
[2963] open  p0 : Aiur.projectValue out 0 = Except.ok base
[2964] open  p2 : Aiur.projectValue out 2 = Except.ok zeros
[2965] open  p3 : Aiur.projectValue out 3 = Except.ok nzeros
[2966] open  p4 : Aiur.projectValue out 4 = Except.ok md
[2967] open  p5 : Aiur.projectValue out 5 = Except.ok lookup
[2968] open  p6 : Aiur.projectValue out 6 = Except.ok nlk
[2969] open  p7 : Aiur.projectValue out 7 = Except.ok k
[2970] open  p8 : Aiur.projectValue out 8 = Except.ok mw
[2971] open  p9 : Aiur.projectValue out 9 = Except.ok pw
[2972] open  p10 : Aiur.projectValue out 10 = Except.ok ph
[2973] open  p11 : Aiur.projectValue out 11 = Except.ok s2w
[2974] open  ok : Refine.Aggr.FixedNode.checkCircuits s tbl C = true
[2975] open  map : Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (Refine.sysNodeV ∘ Refine.Aggr.FixedNode.ofNode) = true
[2976] open  ok : Refine.Aggr.FixedNode.checkNodes tbl base ns = true
[2977] open  a : i < StarkWire.sysNodeListLen ns
[2978] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::key_node" [Refine.natV (base + i)] h out t cs
[2979] open  {S} : StarkWire.SysKey
[2980] open  ok : Refine.Aggr.FixedOodLoop.check s = true
[2981] open  metadata : Refine.Aggr.FixedMeta.check s tbl S.circuits = true
[2982] open  comp : Refine.Aggr.FixedOodLoop.Composition s tbl S.circuits
[2983] open  {ids} : StarkWire.NatList
[2984] open  {circs} : StarkWire.SysCircuitList
[2985] open  {pis} : StarkWire.OptIdxList
[2986] open  {lds} : StarkWire.NatList
[2987] open  {accs} : StarkWire.ExtGlList
[2988] open  {s1} : StarkWire.OpenedRound
[2989] open  {s2} : StarkWire.OpenedRound
[2990] open  {q} : StarkWire.OpenedRound
[2991] open  {po} : StarkWire.PreprocessedOpt
[2992] open  {zeta} : StarkWire.ExtGl
[2993] open  {vc} : Aiur.SourceValue MultiStark.F
[2994] open  {va} : Aiur.SourceValue MultiStark.F
[2995] open  {v1} : Aiur.SourceValue MultiStark.F
[2996] open  {v2} : Aiur.SourceValue MultiStark.F
[2997] open  {vpo} : Aiur.SourceValue MultiStark.F
[2998] open  {vq} : Aiur.SourceValue MultiStark.F
[2999] open  {vaccp} : Aiur.SourceValue MultiStark.F
[3000] open  {vlch} : Aiur.SourceValue MultiStark.F
[3001] open  {vfch} : Aiur.SourceValue MultiStark.F
[3002] open  {valpha} : Aiur.SourceValue MultiStark.F
[3003] open  {vzeta} : Aiur.SourceValue MultiStark.F
[3004] open  a : WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL
[3005] open  _hc : Refine.RepNatList h ids vc
[3006] open  _hp : Refine.RepOptIdxList h pis vp
[3007] open  _hl : Refine.RepNatList h lds vl
[3008] open  _ha : Refine.RepExtList h accs va
[3009] open  _h1 : Refine.RepOpenedRound h s1 v1
[3010] open  _h2 : Refine.RepOpenedRound h s2 v2
[3011] open  _hpo : Refine.RepPrepOpt h po vpo
[3012] open  _hq : Refine.RepOpenedRound h q vq
[3013] open  _haccp : Refine.RepExt h accp vaccp
[3014] open  _hlch : Refine.RepExt h lch vlch
[3015] open  _hfch : Refine.RepExt h fch vfch
[3016] open  _halpha : Refine.RepExt h alpha valpha
[3017] open  _hzeta : Refine.RepExt h zeta vzeta
[3018] open  _key : Refine.StarkVerifier.OodKeyOk circs pis
[3019] open  _short : Refine.StarkVerifier.RoundShort s1 ∧ Refine.StarkVerifier.RoundShort s2 ∧ Refine.StarkVerifier.RoundShort q ∧ Refine.StarkVerifier.PrepShort po
[3020] open  _ev : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::ood_loop_fixed" [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h' calls
[3021] open  {lk} : Aiur.SourceValue MultiStark.F
[3022] open  {rk} : Aiur.SourceValue MultiStark.F
[3023] open  ok : Refine.Aggr.FixedPair.check s = true
[3024] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[3025] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r t cs
[3026] open  {out} : StarkWire.Digest32Words
[3027] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_wrap" [kind, dv, da, vi, ai, ad, Refine.Aggr.wordsV out] h r t cs
[3028] open (local)  a : child = Refine.Aggr.wordsV d
[3029] open (local)  a : Refine.Aggr.WordsCanon d
[3030] open (local)  a : Refine.Aggr.WordsCanon out
[3031] open  checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[3032] open  hdv : Refine.Aggr.B2M16.RepAddr64 h ap.ixvmVkAddr dv
[3033] open  vi : Refine.Canon ap.verifyIdx
[3034] open  ai : Refine.Canon ap.aggrIdx
[3035] open  auth : Refine.Aggr.WordsCanon ad
[3036] open  recursive : Bool
[3037] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_check_env_digest" [Refine.Aggr.FixedParent.tag recursive, key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h out t cs
[3038] open  {c} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α
[3039] open  hc : c.QueryBound Q
[3040] open  code : Refine.Aggr.FixedParent.check s = true
[3041] open  output : Refine.Aggr.WordsCanon od
[3042] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] h r t cs
[3043] open (local)  a : shape < 10
[3044] open (local)  a : 10 ≤ shape
[3045] open (local)  a : shape ≤ 12
[3046] open (local)  a : 13 ≤ shape
[3047] open  run : Refine.Aggr.FixedParent.Execution s kb tbl ad od h r t cs
[3048] open  samples : Refine.Aggr.FixedSamples.check cs = true
[3049] open  {H} : StarkWire.ShardHeaderList
[3050] open  {P} : StarkWire.OpenedRound
[3051] open  {pv} : Aiur.SourceValue MultiStark.F
[3052] open  ok : Refine.Aggr.FixedPinLoop.check s C = true
[3053] open  leaf : Refine.Aggr.FixedPinLoop.Shard s C I
[3054] open  hH : Refine.StarkVerifier.RepHeaders h H hv
[3055] open  hP : Refine.StarkVerifier.RepRound h P pv
[3056] open  wf : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound P
[3057] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, pv] h r t cs
[3058] open  checked : Refine.Aggr.FixedPinRows.check s tbl C I = true
[3059] open  {pins} : StarkWire.ExtGlListList
[3060] open  a : Refine.RepNatList h A av
[3061] open  a : Refine.StarkVerifier.RepExtListList h pins nv
[3062] open  a : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[3063] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed" [Aiur.Value.field 0, Refine.natV (StarkWire.sysCircuitListLen C), av, nv] h (Aiur.Value.field 1) t cs
[3064] open  checks : Refine.Aggr.FixedPolicy.programChecks s tbl = true
[3065] open (local)  a : Refine.Aggr.FixedBatch.FixedCalls s kb B vc
[3066] open  checked : Refine.Aggr.FixedPolicy.sourceChecks s tbl = true
[3067] open  valid : Refine.ProofDes.BatchProofOk 1 B
[3068] open  checked : Refine.Aggr.FixedPolicy.check s tbl = true
[3069] open  {c} : StarkWire.DigestBytesList
[3070] open  ok : Refine.Aggr.FixedPrep.check s c = true
[3071] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t cs
[3072] open  ok : Refine.Aggr.FixedRangeEntry.check s = true
[3073] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_child_range" [key, dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad] h r t cs
[3074] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_join" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[3075] open  {vk} : Refine.Aggr.B2M16.Addr64
[3076] open  pin : Refine.Aggr.FixedKeyDigest.check s expected = true
[3077] open  hdv : Refine.Aggr.B2M16.RepAddr64 h vk dv
[3078] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_leaf" [dv, da, od] h r t cs
[3079] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_output_range" [od] h r t cs
[3080] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_range_root" [dv, da, Refine.natV ap.verifyIdx, Refine.natV ap.aggrIdx, Refine.Aggr.wordsV ad, od] h r t cs
[3081] open  code : Refine.Aggr.FixedRangeExecution.check s = true
[3082] open  {out} : StarkWire.ByteList
[3083] open  {pb} : StarkWire.ByteList
[3084] open  {pre} : Refine.Range.Preamble
[3085] open  {c} : Aiur.Heap MultiStark.F
[3086] open  code : Refine.Aggr.FixedRangeLeaf.check s = true
[3087] open  program : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true
[3088] open  stmt : (Refine.Aggr.B2M16.parseRange64 out).ok = 1
[3089] open  addr : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[3090] open  parsed : Refine.Range.readPreambleLax 1 pb = some pre
[3091] open  hh : Refine.RepShardHeaderList b pre.headers hv
[3092] open  hm : Refine.RepBatchMessageList b pre.messages mv
[3093] open  hp : Refine.RepOpenedRound b pre.pinned pv
[3094] open  challenge : Refine.Aggr.FixedRangeEntry.Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b (Aiur.Value.tuple [z, l, f, input]) c
[3095] open  slice : Refine.Aggr.FixedLeafSlice.Calls s cs (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).lo) (Refine.u64V (Refine.Aggr.B2M16.parseRange64 out).hi) (Refine.extV (Refine.Aggr.B2M16.parseRange64 out).residual) hv pv z l f input c t
[3096] open (local)  a : Refine.Aggr.FixedRangeChallenge.Inputs tbl pre
[3097] open (local)  a : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) ≤ 65536
[3098] open (local)  a : Refine.ProofDes.szProofs P < 2 ^ 40
[3099] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 11
[3100] open (local)  {l} : StarkWire.ByteList
[3101] open (local)  {r} : StarkWire.ByteList
[3102] open (local)  {ls} : List StarkWire.ByteList
[3103] open (local)  {rs} : List StarkWire.ByteList
[3104] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes = Refine.Aggr.B2M16.b2m16StmtDigest l
[3105] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes = Refine.Aggr.B2M16.b2m16StmtDigest r
[3106] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad l ls
[3107] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad r rs
[3108] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 10
[3109] open  {bytes} : List StarkWire.ByteList
[3110] open  {xs} : List StarkWire.ByteList
[3111] open  linked : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[3112] open  nc : ¬Refine.Range.Collision64 xs
[3113] open  sub : bytes ⊆ xs
[3114] open (local)  {pb} : StarkWire.ByteList
[3115] open (local)  {pre} : Refine.Range.Preamble
[3116] open (local)  a : pb ∈ xs
[3117] open (local)  a : Refine.Aggr.B2M16.b2m16BytesToAddr pb = (Refine.Aggr.B2M16.parseRange64 out).batchDigest
[3118] open (local)  a : Refine.Range.readPreambleLax 1 pb = some pre
[3119] open  observed : Refine.Aggr.FixedRangeExecution.Result kb tbl ap ad od 12
[3120] open (local)  {out} : StarkWire.ByteList
[3121] open (local)  {bytes} : List StarkWire.ByteList
[3122] open (local)  a : Refine.Aggr.B2M16.b2m16StmtDigest bs = Refine.Aggr.B2M16.b2m16StmtDigest out
[3123] open (local)  a : Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out bytes
[3124] open  {c} : StarkWire.U64List
[3125] open  verify : Aiur.Generic.SourceSemantics.ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' childCalls
[3126] open  row : Refine.RepU64ListList h' (StarkWire.U64ListList.cons c StarkWire.U64ListList.nil) r
[3127] open  width : StarkWire.u64ListLen c = 18
[3128] open  channel : AggregatePure.aggrClaimField c 0 = 1
[3129] open  entry : AggregatePure.aggrClaimField c 1 = ap.aggrIdx
[3130] open  allowed : AggregatePure.aggrClaimDigest c 2 = ad
[3131] open  ok : Refine.Aggr.FixedRomPull.check s = true
[3132] open  bound : Refine.Aggr.FixedRomPull.bounds tbl = true
[3133] open  reads : Refine.Aggr.FixedRomPull.Reads s tbl
[3134] open  baseOk : base < 2 ^ 32
[3135] open  canon : Refine.Canon i
[3136] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::lookup_rom_pull_width_fixed" [Refine.natV base, Refine.natV i] h out t cs
[3137] open  ok : Refine.Aggr.FixedRoots.checkCircuits s tbl C = true
[3138] open  hit : tbl.circuits[i]? = some row
[3139] open  {zs} : StarkWire.NatList
[3140] open  ok : Refine.Aggr.FixedRoots.check s = true
[3141] open  eval : Refine.Aggr.FixedRoots.Eval s base ns
[3142] open  sl : Refine.Aggr.FixedRoots.Slice s start zs
[3143] open  valid : StarkWire.vkIdsBelow zs (StarkWire.sysNodeListLen ns) = true
[3144] open  hacc : Refine.RepExt h acc va
[3145] open  halpha : Refine.RepExt h alpha valpha
[3146] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::fold_roots_fixed" (va :: valpha :: Refine.natV start :: Refine.natV (StarkWire.natListLen zs) :: Refine.natV base :: vctx) h r t cs
[3147] open  ok : Refine.Aggr.FixedSamples.check cs = true
[3148] open  {st} : CompressWrapPure.ChallengerState
[3149] open  {ip} : Aiur.SourceValue MultiStark.F
[3150] open  {op} : Aiur.SourceValue MultiStark.F
[3151] open  {cs'} : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[3152] open  a : ∀ c ∈ cs', c ∈ cs
[3153] open  a : Refine.Transcript.ChRep h st ip op
[3154] open  a : Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' cs'
[3155] open  failed : ¬Refine.Lenient.SampleBound 64 cs
[3156] open (local)  a : j < k
[3157] open (local)  a : j ≤ k
[3158] open  cover : Refine.Aggr.FixedSamples.Covered l cs
[3159] open  {hd} : StarkWire.ShardHeader
[3160] open  {shard} : ℕ
[3161] open  {q} : StarkWire.ShardProof
[3162] open  {inp} : StarkWire.ByteList
[3163] open  {z0} : StarkWire.ExtGl
[3164] open  {qv} : Aiur.SourceValue MultiStark.F
[3165] open  {iv} : Aiur.SourceValue MultiStark.F
[3166] open  {lv} : Aiur.SourceValue MultiStark.F
[3167] open  {fv} : Aiur.SourceValue MultiStark.F
[3168] open  {zv} : Aiur.SourceValue MultiStark.F
[3169] open  ok : Refine.Aggr.FixedShard.check s tbl S = true
[3170] open  ood : Refine.Aggr.FixedShard.Ood s S
[3171] open  hSok : Refine.StarkVerifier.SysOk S
[3172] open  hOod : Refine.StarkVerifier.OodKeyOk S.circuits S.prepIndices
[3173] open  hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18
[3174] open  hHd : Refine.RepShardHeader h hd hv
[3175] open  wfHd : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[3176] open  hShard : shard < 2 ^ 32
[3177] open  hQ : Refine.RepProof h q qv
[3178] open  wfQ : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[3179] open  hInp : Refine.RepBytes h inp iv
[3180] open  hInpLen : StarkWire.byteListLen inp < 2 ^ 58
[3181] open  hLch : Refine.RepExt h lch lv
[3182] open  hFch : Refine.RepExt h fch fv
[3183] open  hZ0 : Refine.RepExt h z0 zv
[3184] open  hPins : Refine.RepExtListList h pins nv
[3185] open  wfPins : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[3186] open  hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, StarkWire.extGlListLen row < 2 ^ 17
[3187] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV shard, qv, iv, zv, lv, fv, nv] h r h' cs
[3188] open  hb : Refine.StarkVerifier.Bounded cs
[3189] open  hsamp : Refine.Lenient.SampleBound fuel cs
[3190] open  hs : Refine.Aggr.FixedShardLoop.check s = true
[3191] open  {acc} : Aiur.SourceValue MultiStark.F
[3192] open  a : calls ⊆ cs
[3193] open  a : Refine.RepShardHeaderList h B.headers hv
[3194] open  a : Refine.RepProofList h B.proofs pv
[3195] open  a : Refine.RepOpenedRound h B.pinned nv
[3196] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input input
[3197] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 z
[3198] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch l
[3199] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch f
[3200] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.initial (WireBridge.FixedChild.sys kb) B).lastAcc acc
[3201] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shards_fixed" [hv, pv, nv, Aiur.Value.field 0, input, z, l, f, acc] h out t calls
[3202] open  {active} : StarkWire.SysCircuitList
[3203] open  checked : Refine.Aggr.FixedSplit.check s tbl C = true
[3204] open  ha : Refine.RepNatList h ids idv
[3205] open  hi : Refine.StarkVerifier.RepOptIdxs h I prv
[3206] open  rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL
[3207] open  hp : Refine.RepExtListList h pins pv
[3208] open  _wf : Refine.ProofDes.ExtListListWf Refine.ProofDes.countBound pins
[3209] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (Aiur.Value.tuple [fv, mv]) t cs
[3210] open  h : Refine.Aggr.FixedTraversal.checkStaticPolicy s kb vkA tbl idxA idxV blob = true
[3211] open  {read} : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[3212] open  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[3213] open  hclosed : Refine.Aggr.FixedTraversal.RangeClosed read blob d n od
[3214] open (local)  cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)
[3215] open (local)  a : cs ∈ traces
[3216] open (local)  rn : Ix.Cert.Aggr.Recursion.ByteNode
[3217] open (local)  a : rn ∈ recNodes
[3218] open (local)  a : rn.2.2.size < 2 ^ 40
[3219] open (local)  a : WireBridge.batchQuotientDomainOk kA rn.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 rn.2.2 = true
[3220] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[3221] open (local)  a : cs ∈ sum.traces
[3222] open (local)  lf : StarkWire.Digest32Words × Ix.Cert.Aggr.Recursion.ByteNode
[3223] open (local)  a : lf ∈ sum.leaves
[3224] open (local)  a : WireBridge.batchQuotientDomainOk kV lf.2.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 lf.2.2.2 = true
[3225] open (local)  a : rn ∈ sum.recNodes
[3226] open (local)  ex : StarkWire.Digest32Words
[3227] open (local)  a : ex ∈ sum.externals
[3228] open  {step} : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA n
[3229] open  hsome : read n = some step
[3230] open  hne : step.od ≠ od
[3231] open  hnone : read n = none
[3232] open  read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA
[3233] open  vkA : ByteArray
[3234] open  blob : List UInt8
[3235] open  n : Ix.Cert.Aggr.Recursion.ByteNode
[3236] open  od : StarkWire.Digest32Words
[3237] open  hread : read n = some step
[3238] open  had : step.ad = Refine.Aggr.B2M16.b2m16KeyDigest blob
[3239] open  hod : step.od = od
[3240] open  hchildren : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → (shape = 10 ∨ shape = 11) ∧ (shape = 11 → ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → (∀ (nL : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes) → nL.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nL (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)) ∧ ∀ (nR : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes) → nR.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nR (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes))
[3241] open (local)  a : blob' = blob
[3242] open (local)  nL : Ix.Cert.Aggr.Recursion.ByteNode
[3243] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nL (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.leftBytes)
[3244] open (local)  a : nL.1 = vkA
[3245] open (local)  nR : Ix.Cert.Aggr.Recursion.ByteNode
[3246] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nR (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest j.rightBytes)
[3247] open (local)  a : nR.1 = vkA
[3248] open  hroot : Refine.Aggr.FixedRangeExecution.Result kb tbl (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) od 12
[3249] open  hsub : ∀ (bs : StarkWire.ByteList), Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → ∀ (nSub : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[3250] open (local)  a : WireBridge.batchQuotientDomainOk kV leafNode.2.2 = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 leafNode.2.2 = true
[3251] open  hnotRange : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 10 ∧ shape ≠ 11
[3252] open  hrecWhole : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → shape ≠ 12 → ∀ {cd : StarkWire.Digest32Words} {c : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true cd → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d c cd
[3253] open  hrecRange : ∀ {blob' : List UInt8} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name 12) (Refine.Aggr.FixedEntry.args 12 vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob → ∀ {bs : StarkWire.ByteList} {nSub : Ix.Cert.Aggr.Recursion.ByteNode}, Refine.Aggr.FixedParent.Child kb (Refine.Aggr.FixedAllowed.params blob) (Refine.Aggr.B2M16.b2m16KeyDigest blob) true (Refine.Aggr.B2M16.b2m16StmtDigest bs) → Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA nSub (Refine.Aggr.B2M16.b2m16KeyDigest blob) (Refine.Aggr.B2M16.b2m16StmtDigest bs) → nSub.1 = vkA → Refine.Aggr.FixedTraversal.RangeClosed read blob d nSub (Refine.Aggr.B2M16.b2m16StmtDigest bs)
[3254] open  hinv : Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 out) < Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 out)
[3255] open  hnc : ∀ (hashed : List StarkWire.ByteList), ¬Refine.Range.Collision64 (out :: hashed)
[3256] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ shape = 11
[3257] open  hnonAdj : ∀ (j : Refine.Range.JoinNode), od = Refine.Aggr.B2M16.b2m16StmtDigest j.outBytes → Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠ Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes)
[3258] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape < 10 ∨ 12 ≤ shape)
[3259] open  hvm : Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node
[3260] open  {d} : Ix.Cert.IxVMBridge.Digest8
[3261] open  hvmClaim : Ix.Cert.IxVMBridge.ClaimsFor8 idxV d node.2.1
[3262] open  hshape : ∀ {blob' : List UInt8} {shape : ℕ} {vAddr aAddr : Aiur.SourceValue MultiStark.F} {m : Aiur.Heap MultiStark.F} {calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)}, blob'.length = 144 → Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest blob' → shape < 19 → calls ⊆ step.cs → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedV64 blob') vAddr → Refine.Aggr.B2M16.RepAddr64 m (Refine.Aggr.B2M16.allowedA64 blob') aAddr → Aiur.Generic.SourceSemantics.ObsFn s.world (Refine.Aggr.FixedEntry.name shape) (Refine.Aggr.FixedEntry.args shape vAddr aAddr blob' (Refine.Aggr.wordsV od)) m step.r step.t calls → blob' = blob ∧ (shape = 10 ∨ shape = 11)
[3263] open  {cd} : StarkWire.Digest32Words
[3264] open  hmiss : ∀ (c : Ix.Cert.Aggr.Recursion.ByteNode), Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA c (Refine.Aggr.B2M16.b2m16KeyDigest blob) cd → c.1 = vkA → read c = none
[3265] open  hslot : Refine.Aggr.FixedTraversal.SlotClosed kb idxA vkA blob (Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d) true cd
[3266] open  {s} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[3267] open  hdec : Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA
[3268] open  hchk : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true = true
[3269] open  hs : kA.toPinnedSystem = some sysA
[3270] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idx
[3271] open  verified : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3272] open (local)  c : Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp
[3273] open (local)  a : c ∈ cs
[3274] open (local)  v : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[3275] open (local)  a : Ix.Cert.ProgramBridge.retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true
[3276] open (local)  a : Refine.Aggr.FixedSamples.check cs = true
[3277] open  row : CompressWrapPure.rowBudgetOk (WireBridge.FixedChild.sys kb) B.headers = 1
[3278] open  {P} : Cryptix.CertiFRI.Stark.Profile
[3279] open  {balance} : Bool
[3280] open  {plain} : Bool
[3281] open  checked : P.keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary kb T balance plain = true
[3282] open (local)  a : WireBridge.batchQuotientDomainOk k pb = true ∨ Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[3283] open  checks : Refine.Aggr.FixedVerifier.oodChecks s tbl S.circuits = true
[3284] open  claim : Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim idx cb = true
[3285] open  same : CompressWrapPure.batchClaims B.headers = StarkWire.U64ListList.cons c StarkWire.U64ListList.nil
[3286] open  eq : out = Refine.Aggr.wordsV (AggregatePure.aggrClaimDigest c 2)
[3287] open  accepted : WireBridge.FixedChild.accepts kb cb (Refine.Aggr.FixedBatch.encoded B) = true
[3288] open  batch : Refine.Aggr.FixedExecution.programChecks s kb tbl = true
[3289] open  shard : Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true
[3290] open  ood : Refine.Aggr.FixedShard.Ood s (WireBridge.FixedChild.sys kb)
[3291] open  a : { name := "FixedIxvmKey::verify_shard_fixed", args := [hv, Refine.natV i, pv, iv, zv, lv, fv, nv], heap := h } ∈ cs
[3292] open  a : i < 65536
[3293] open  a : pins ∈ Refine.ProofDes.roundL B.pinned
[3294] open  a : Refine.RepShardHeader h hd hv
[3295] open  a : Refine.ProofDes.ShardHeaderWf Refine.ProofDes.countBound hd
[3296] open  a : Refine.RepProof h q pv
[3297] open  a : Refine.ProofDes.ShardProofWf Refine.ProofDes.countBound q
[3298] open  a : Refine.RepBytes h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).input iv
[3299] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).z0 zv
[3300] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).lch lv
[3301] open  a : Refine.StarkVerifier.RepExt h (WireBridge.FixedChild.challenge (WireBridge.FixedChild.sys kb) B).fch fv
[3302] open  a : Refine.RepExtListList h pins nv
[3303] open  a : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::verify_shard_fixed" [hv, Refine.natV i, pv, iv, zv, lv, fv, nv] h r t calls
[3304] open  ok : Refine.Aggr.FixedWeights.check s = true
[3305] open  bounded : Refine.Aggr.FixedWeights.bounds tbl = true
[3306] open  count : Refine.Canon tbl.circuits.size
[3307] open  rows : Refine.Aggr.FixedWeights.Rows s tbl cs
[3308] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "FixedIxvmKey::circuit_row_weights_fixed" [Aiur.Value.field 0, Refine.natV tbl.circuits.size] h out h' cs
[3309] open  hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched false false false compression fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted true true false profileRows = Except.ok l
[3310] open  hStrict : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true
[3311] open  {maxDepth} : ℕ
[3312] open  c23 : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.bigNatPlan l.prepared.environment.source bindSlope bindSlack maxDepth
[3313] open  hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ List.map Prod.fst c23.bindings23
[3314] open  {cert} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry id
[3315] open  hb : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groups = Except.ok ⟨id, cert⟩
[3316] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[3317] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[3318] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth ≤ maxDepth
[3319] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[3320] open  hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit
[3321] open  pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3322] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3323] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3324] open  {read} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[3325] open  root : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA
[3326] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkGraph kA kV idxA idxV ad read d n = true
[3327] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), read m = some s → ∃ od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[3328] open  log : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3329] open (local)  {ap} : AggregatePure.AllowedParams
[3330] open (local)  {w} : AggregatePure.ChildProofWitness
[3331] open (local)  {dig} : StarkWire.Digest32Words
[3332] open (local)  a : AggregateSpec.TreeUsesChild t w
[3333] open (local)  a : AggregateSpec.ChildDigestAccepted 0 ap ad w dig
[3334] open  {raw} : Ix.Cert.Aggr.Recursion.ByteNode → Option AggregatePure.AggrStepWitness
[3335] open  {blob} : ByteArray
[3336] open  ok : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idxA idxV blob raw d n = true
[3337] open  exec : ∀ (m : Ix.Cert.Aggr.Recursion.ByteNode) (s : AggregatePure.AggrStepWitness), raw m = some s → ∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idxA m ad od s
[3338] open  {allow} : StarkWire.ByteList
[3339] open  policy : Refine.EndToEnd.CompiledIxVMAggrChecks.checkPolicy kA kV idxA idxV allow = true
[3340] open  canonical : CompressWrapSpec.ValidBytes allow
[3341] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkVisits kA kV (Refine.EndToEnd.CompiledIxVMAggrChecks.select allow raw) d n = true
[3342] open  {LeafConcl} : Ix.Cert.IxVMBridge.Digest8 → Prop
[3343] open  {pre} : ByteArray × ByteArray → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3344] open  {Valid} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Prop
[3345] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3346] open  {ko} : Cryptix.CertiFRI.P3.Digest
[3347] open  {cp} : ByteArray × ByteArray
[3348] open  result : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3349] open  observed : ch l (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer ko cp) = [Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.inner n]
[3350] open  h : Refine.EndToEnd.CompiledIxVMAggrChecks.checkFrontier (Cryptix.CertiFRI.P3.Wire.encodeKey kV) (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch l) d n = true
[3351] open (local)  a : Ix.Cert.IxVMBridge.Digest8
[3352] open (local)  b : Ix.Cert.IxVMBridge.Digest8
[3353] open (local)  a : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn a ++ List.ofFn b)]
[3354] open (local)  a : cb.size < 2 ^ 35
[3355] open (local)  a : n.2.1.size < 2 ^ 35
[3356] open  {sourceA} : Aiur.Generic.Source Ix.Cert.MultiStark.Fp
[3357] open  {entryA} : String
[3358] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink sourceA entryA kA sysA TA idxA
[3359] open  unitA : linkA.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3360] open  hEntryA : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound sourceA entryA
[3361] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf l.prepared.environment.source l.entry idV
[3362] open  {pkgBytesV} : ByteArray
[3363] open  {srcBytesV} : ByteArray
[3364] open  {pinnedPkgV} : ByteArray
[3365] open  {pinnedVkV} : ByteArray
[3366] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf l.prepared.environment.source l.entry groupsV = Except.ok ⟨idV, certV⟩
[3367] open  hexV : l.prepared.environment.source.exportExecution [l.entry] = Except.ok exV
[3368] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertOf certV exV idxV = Except.ok kV
[3369] open  hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false
[3370] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B certV (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf certV exV)) idxV = true
[3371] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3372] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3373] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (2 ^ 39)) 0 constFold = true
[3374] open (local)  a : Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true
[3375] open (local)  {a} : Ix.Cert.IxVMBridge.Digest8
[3376] open (local)  {b} : Ix.Cert.IxVMBridge.Digest8
[3377] open (local)  {bytes} : ByteArray × ByteArray × ByteArray
[3378] open (local)  a : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b bytes
[3379] open (local)  {tbl} : List ByteArray
[3380] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3381] open (local)  t : AggregatePure.AggrTreeWitness
[3382] open (local)  a : t.rootStep = w
[3383] open (local)  a : AggregateSpec.SubtreesAccepted (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) t
[3384] open (local)  a : AggregateSpec.AggrTreeCovered tbl t
[3385] open (local)  a : AggregateSpec.AllTreeChildrenPinnedAdmissible t
[3386] open (local)  execChildren : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3387] open (local)  a : ∀ (k Q : ℕ), 0 ≤ κ k Q
[3388] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3389] open (local)  a : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3390] open (local)  dd : Ix.Cert.IxVMBridge.Digest16
[3391] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor idxV dd n.2.1
[3392] open  hDepthCap : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[3393] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) 0 constFold = true
[3394] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[3395] open  hLeaf : ∀ (a : Ix.Cert.IxVMBridge.Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl → AggregateSpec.AggrTreeLeafProps sem batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl (AggregateSpec.canonicalAggrDecodersOn tbl)
[3396] open (local)  tbl : List ByteArray
[3397] open  {ValidElem} : Address → (Address → Prop) → Address → Prop
[3398] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (x : Address), sem.Checked b Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x
[3399] open (local)  refClaim : ByteArray
[3400] open (local)  refRoleBytes : ByteArray
[3401] open (local)  refConstBytes : ByteArray
[3402] open (local)  rt : IxCCAiur.IxVM.IxonWire.WRoleTable
[3403] open (local)  falseAddr : IxCCAiur.IxVM.Wire.Addr64
[3404] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dd refClaim refRoleBytes refConstBytes rt falseAddr
[3405] open  cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3406] open  view : IxVM.Refinement.View
[3407] open  hashedBlobs : List ByteArray
[3408] open  refs : List ByteArray
[3409] open  b₀ : Address
[3410] open  entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3411] open  Dep : Address → Address → Prop
[3412] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3413] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry idV
[3414] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = Except.ok ⟨idV, pcV⟩
[3415] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV idxV = Except.ok kV
[3416] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) idxV = true
[3417] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true
[3418] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[3419] open  hDLTrace : ∀ (s : Ix.DynamicLink.DynamicLinkStatement), sem.DynamicLinkValid s → accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim
[3420] open  {ValidLinked} : Address → (Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) → Address → Prop
[3421] open  hStep : ∀ (b : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked b Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x
[3422] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3423] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[3424] open  {ap} : AggregatePure.AllowedParams
[3425] open  {root} : Cryptix.CertiFRI.P3.Digest
[3426] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n
[3427] open  hk : n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k
[3428] open  hd : Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k
[3429] open  hr : k.preprocessedCommit = some #[root]
[3430] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3431] open (local)  a : kind = 1
[3432] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry idx n = true
[3433] open  h : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idx l n hvA hvV
[3434] open  {s} : AggregatePure.AggrStepWitness
[3435] open  exec : Refine.EndToEnd.CompiledIxVMAggrExtract.LocalExecution source entry idx n ad od s
[3436] open  whole : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3437] open  c : Ix.Cert.Aggr.Recursion.ByteNode
[3438] open  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3439] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey c.1 (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true
[3440] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idx
[3441] open  unit : link.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3442] open  hEntry : Refine.EndToEnd.CompiledPcd.CompiledAggrEntrySound source entry
[3443] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.WholeBatch s
[3444] open (local)  c : Ix.Cert.Aggr.Recursion.ByteNode
[3445] open (local)  a : c ∈ Refine.EndToEnd.CompiledIxVMAggrExtract.slotNodes s
[3446] open  hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA
[3447] open  hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV
[3448] open  l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3449] open (local)  m : Ix.Cert.Aggr.Recursion.ByteNode
[3450] open (local)  s : AggregatePure.AggrStepWitness
[3451] open (local)  a : raw m = some s
[3452] open (local)  idxV : ℕ
[3453] open (local)  blob : ByteArray
[3454] open (local)  root : Ix.Cert.Aggr.Recursion.ByteNode
[3455] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved kA kV idx idxV blob raw d root = true
[3456] open  {ch} : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode
[3457] open  {n₀} : Ix.Cert.Aggr.Recursion.ByteNode
[3458] open  hroot : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n₀
[3459] open  hclaim : Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA n₀ ad od
[3460] open  hwit : ∀ (p : List ℕ) (n : Ix.Cert.Aggr.Recursion.ByteNode), p.length < d → Ix.Cert.Aggr.Recursion.nodeAt ch l n₀ p = some n → Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV n (ch l n)
[3461] open  hd : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV ch l n₀ d
[3462] open  LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop
[3463] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d pre → LeafConcl d
[3464] open  {setup} : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K
[3465] open  {Class} : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode
[3466] open  {R} : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode
[3467] open  {wt} : ι → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ
[3468] open  {κ₀} : ℕ → (ι → ℕ) → ℝ
[3469] open  {κ} : ℕ → ℕ → ℝ
[3470] open  h₀ : Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀
[3471] open  hK : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMAggrExtract.Witnessed source entry kA kV idxA idxV) κ
[3472] open  adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3473] open  hQ : ∀ (k : K), (adv k).QueryBound Q
[3474] open  {W} : ι → ℕ
[3475] open  root : K × A → Ix.Cert.Aggr.Recursion.ByteNode
[3476] open  hcl : Class A adv root
[3477] open  hW : Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root
[3478] open  {execChildren} : Ix.Cert.IxVMBridge.Digest8 → Ix.Cert.IxVMBridge.Digest8 → AggregatePure.AggrStepWitness → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[3479] open  {cs} : List Ix.Cert.Aggr.Recursion.ByteNode
[3480] open  {pA} : Cryptix.CertiFRI.Stark.Profile
[3481] open  {pV} : Cryptix.CertiFRI.Stark.Profile
[3482] open  {sA} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3483] open  {sV} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3484] open  {tA} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3485] open  {tV} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3486] open  ha : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n
[3487] open  h : Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel source entry execChildren kA kV n cs
[3488] open  good : Ix.Cert.Aggr.RecursionPinned.twoKeyGood pA pV kA kV sA sV tA tV l n
[3489] open  {pkgBytesF} : ByteArray
[3490] open  {srcBytesF} : ByteArray
[3491] open  {pinnedPkgF} : ByteArray
[3492] open  {pinnedVkF} : ByteArray
[3493] open  hpinF : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true
[3494] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile false profile = some Pf
[3495] open  {keyO} : Cryptix.CertiFRI.P3.Wire.Key
[3496] open  {sysO} : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3497] open  {TO} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3498] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3499] open  hret : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3500] open  hsysO : keyO.toSystem = some sysO
[3501] open  hckO : keyO.check = true
[3502] open  hwO : keyO.wireOk = true
[3503] open  hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3504] open  hkcO : Pf.keyChecksOneShardImported pre (Cryptix.CertiFRI.P3.Wire.encodeKey keyO) TO false true = true
[3505] open  {vkBytesO} : ByteArray
[3506] open  {keyO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[3507] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3508] open  prepO : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[3509] open  hmO : Refine.Outer.NarrowRec.Matches prepO
[3510] open  hsrcO : LO.base.source = prepO.environment.source
[3511] open  {selO} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepO.environment.assembly.instances
[3512] open  hfindO : prepO.find? MultiStark.StarkShrinkNarrow.recursionEntry = some selO
[3513] open  hresO : selO.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[3514] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[3515] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true profile vkBytesO claims proof = true
[3516] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk profile vkBytesO = true
[3517] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some keyO
[3518] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sysO TO = true
[3519] open  hRootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3520] open  LO : Ix.Cert.ProgramBridge.OuterLink Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry keyO.key sysO TO Ix.Cert.ProgramBridge.recursionEntryIndex Ix.Cert.ProgramBridge.tupleArgs Ix.Cert.ProgramBridge.tupleWords
[3521] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts true profile vkBytesO claims proof = true
[3522] open (local)  a : (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk keyO sysO TO adv) attempt).Outcome [] out l
[3523] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3524] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3525] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), (adv p).QueryBound Q
[3526] open (local)  outerOut : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3527] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Cryptix.CertiFRI.P3.Digest × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3528] open (local)  a : Class ((Cryptix.CertiFRI.P3.Digest × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3529] open (local)  WI : Bool → ℕ
[3530] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3531] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) ((fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) preparedA argsOf execChildren) κ
[3532] open  vkDigest : Address
[3533] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3534] open (local)  y : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3535] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeEval x y)
[3536] open (local)  x : Refine.EndToEnd.CompiledIxVMDlcWitness.FibG × Refine.EndToEnd.CompiledIxVMDlcWitness.FibG
[3537] open (local)  a : Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcTraceRelation vkDigest vkDigest Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEntryIdx (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcEncodeProp x)
[3538] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[3539] open  hSched : Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops
[3540] open (local)  i : Fin 7
[3541] open (local)  i : Fin (7 + 1)
[3542] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[3543] open (local)  WO : ℕ
[3544] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[3545] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[3546] open (local)  hopOut : Fin (7 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[3547] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[3548] open (local)  a : Class (((Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[3549] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[3550] open  {NS} : ℕ
[3551] open  hS : setup.QueryBound NS
[3552] open  V : Ix.Cert.Aggr.Recursion.RomVerifier Cryptix.CertiFRI.P3.ByteOracle.ByteAns Node
[3553] open  root : K × A → Node
[3554] open  hcov : Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs
[3555] open  hcol : Refine.Range.Collision64 xs
[3556] open (local)  a : lf.2.2.2.size < 2 ^ 40
[3557] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV lf.2
[3558] open  {m} : Ix.Cert.Aggr.Recursion.ByteNode
[3559] open  hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m
[3560] open  hlen : cb.size < 2 ^ 35
[3561] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure vkA)) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3562] open  hclosed : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d m od
[3563] open  {leafOd} : StarkWire.Digest32Words
[3564] open  {leafNode} : Ix.Cert.Aggr.Recursion.ByteNode
[3565] open  hgates : Refine.Aggr.FixedChildBridge.LeafChildGates kA kV idxV kb leafOd leafNode
[3566] open  hfit : leafNode.2.2.size < 2 ^ 40
[3567] open  hknow : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV TV idxV leafNode
[3568] open  linkA : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA
[3569] open (local)  a : (read m).isSome = true
[3570] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA l m hvA hvV
[3571] open (local)  {d} : ℕ
[3572] open (local)  {n} : Ix.Cert.Aggr.Recursion.ByteNode
[3573] open (local)  {od} : StarkWire.Digest32Words
[3574] open (local)  a : Refine.Aggr.FixedTraversal.TreeClosed read vkA blob d n od
[3575] open  acc : WireBridge.FixedChild.accepts kb cb pb = true
[3576] open  {bytesV} : ByteArray
[3577] open  {equationsV} : Json
[3578] open  {rootsV} : List String
[3579] open  {noInlineAddrsV} : List IxCC.Ixon.Address
[3580] open  {limitsV} : Ix.Kernel.Admission.Limits
[3581] open  {frontOptsV} : IxCC.AiurBackend.Driver.FrontOptions
[3582] open  {frV} : IxCC.AiurBackend.Driver.Front
[3583] open  hFrontDrvV : IxCC.AiurBackend.Driver.frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = Except.ok frV
[3584] open  {envV?} : Option IxCC.Ixon.V3.Env
[3585] open  {rootIdxV} : ℕ
[3586] open  {schedV} : IxCC.AiurBackend.Schedule.CircuitSchedule
[3587] open  {compressionV} : IxCC.AiurBackend.Driver.CompressionOptions
[3588] open  {fuelEraseV} : Bool
[3589] open  {fuelEraseMinV} : ℕ
[3590] open  {deadFieldEraseV} : Bool
[3591] open  {constFoldV} : Bool
[3592] open  {partialEvalTargetedV} : Bool
[3593] open  {lV} : IxCC.AiurBackend.Driver.TypedLinked
[3594] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true false profileRows = Except.ok lV
[3595] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true
[3596] open  {manifestRootV} : IxCC.Src.CId
[3597] open  {transCIdsV} : IxCC.AiurBackend.Translate.PureVerifyCIds
[3598] open  hBindV : IxCC.AiurBackend.Translate.checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true
[3599] open  hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : ℕ), ∃ k, IxCC.Src.run frV.levels.src k manifestRootV [IxCC.AiurBackend.Translate.encVerifyParams transCIdsV p, IxCC.Src.Value.lit d0, IxCC.Src.Value.lit d1, IxCC.Src.Value.lit d2, IxCC.Src.Value.lit d3, IxCC.Src.Value.lit d4, IxCC.Src.Value.lit d5, IxCC.Src.Value.lit d6, IxCC.Src.Value.lit d7, IxCC.Src.Value.lit d8, IxCC.Src.Value.lit d9, IxCC.Src.Value.lit d10, IxCC.Src.Value.lit d11, IxCC.Src.Value.lit d12, IxCC.Src.Value.lit d13, IxCC.Src.Value.lit d14, IxCC.Src.Value.lit d15] = IxCC.Sem.Result.ok (IxCC.Src.Value.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
[3600] open  {bindSlopeV} : ℕ
[3601] open  {bindSlackV} : ℕ
[3602] open  {maxDepthV} : ℕ
[3603] open  c23V : IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV
[3604] open  hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ List.map Prod.fst c23V.bindings23
[3605] open  {certV} : Ix.Cert.ProgramBridge.CompiledCertOf lV.prepared.environment.source lV.entry idV
[3606] open  hbV : Ix.Cert.ProgramBridge.buildExportedOf lV.prepared.environment.source lV.entry groupsV = Except.ok ⟨idV, certV⟩
[3607] open  hexV : lV.prepared.environment.source.exportExecution [lV.entry] = Except.ok exV
[3608] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3609] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) 0 constFoldV = true
[3610] open  hsysA : kA.toPinnedSystem = some sysA
[3611] open  hkeyA : Ix.Cert.MultiStark.Pinned.keyOk kA = true
[3612] open  hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true
[3613] open  hTA : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true
[3614] open  {BF} : Cryptix.CertiFRI.Stark.BatchBounds
[3615] open  {BV} : Cryptix.CertiFRI.Stark.BatchBounds
[3616] open  {BA} : Cryptix.CertiFRI.Stark.BatchBounds
[3617] open  hshapeF : Ix.Cert.Security.IxVm2p23_4096ShShape sysF BF
[3618] open  hshapeV : Ix.Cert.Security.IxVm2p23_4096ShShape sysV BV
[3619] open  hshapeA : Ix.Cert.Security.Aggr2p22_16ShShape sysA BA
[3620] open  {BO} : Cryptix.CertiFRI.Stark.BatchBounds
[3621] open  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3622] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape sysO BO
[3623] open  hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true
[3624] open  hTO : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true
[3625] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (x : Address), sem.Checked bM Ax (fun x => False) (fun x => False) x → (∀ (y : Address), sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x
[3626] open (local)  s₀ : Cryptix.CertiFRI.P3.Digest
[3627] open (local)  {fslots} : ℕ
[3628] open (local)  {slots} : ℕ
[3629] open (local)  {width} : ℕ
[3630] open (local)  _hfslots : 32 ≤ fslots
[3631] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots
[3632] open (local)  _hwidth : 32 ≤ width
[3633] open (local)  {W_aux} : Type
[3634] open (local)  [inst] : Fintype W_aux
[3635] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3636] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3637] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3638] open (local)  _hψ0 : Cryptix.CertiFRI.Qrom.IsUnitState ψ0
[3639] open (local)  {Q} : ℕ
[3640] open (local)  {NvF} : ℕ
[3641] open (local)  {NvV} : ℕ
[3642] open (local)  {NvA} : ℕ
[3643] open (local)  {NvO} : ℕ
[3644] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3645] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3646] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3647] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA) ≤ 2 ^ 64
[3648] open (local)  _hNvF : BF.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF
[3649] open (local)  _hNvV : BV.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV
[3650] open (local)  _hNvA : BA.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA
[3651] open (local)  _hNvO : BO.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO
[3652] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3653] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3654] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3655] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3656] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig refClaim refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3657] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3658] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3659] open  hStep : ∀ (bM : Address) (Ax : Address → Prop) (EA : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bM Ax (fun x => False) EA x → (∀ (y : Address), sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x
[3660] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3661] open (local)  m : ℕ
[3662] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3663] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3664] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3665] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dB ∧ (∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3666] open  {sysO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3667] open  {TO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3668] open  {BO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Stark.BatchBounds
[3669] open  LO : (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops) → Ix.Cert.ProgramBridge.OuterTiling2SingleLink (sysO j) (TO j)
[3670] open  hsrcO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (LO j).base.source = prepO.environment.source
[3671] open  hretO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec (LO j).base = true
[3672] open  hshapeO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2SingleShape (sysO j) (BO j)
[3673] open  hplainCO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true
[3674] open  hTO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Cryptix.CertiFRI.Exec.Stark.fixedTraceOk (sysO j) (TO j) = true
[3675] open (local)  _hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots
[3676] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3677] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3678] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3679] open (local)  {NvO} : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → ℕ
[3680] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) ≤ 2 ^ 64
[3681] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3682] open (local)  _hNvO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (BO j).toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j
[3683] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3684] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3685] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithInnerSpongeQuery sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3686] open (local)  _hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3687] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3688] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[3689] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3690] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3691] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + ∑ j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j)) ≤ 2 ^ 64
[3692] open (local)  _hQO : ∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Q + NvO j + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO j) (TO j) + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysO i) (TO i)) ≤ 2 ^ 64
[3693] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3694] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3695] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × (Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3696] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3697] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3698] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j) H (dO_H j) (attemptO ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a j)) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds (fun j => (LO j).base) fun j => (attemptO ds a j).batch.preamble)
[3699] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3700] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3701] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3702] open (local)  _hQA : Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3703] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3704] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3705] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3706] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3707] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3708] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3709] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind ds a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard ds a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard ds a j)) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig bindRef b shardSpecs dB dS, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard ds a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬((∃ w, Refine.EndToEnd.CompiledPcd.CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧ Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs) ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3710] open  hLinkDrvV : IxCC.AiurBackend.Driver.linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV constFoldV partialEvalTargetedV true true true profileRows = Except.ok lV
[3711] open  hStrictV : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true
[3712] CI  hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true
[3713] open  hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit
[3714] open  {pCfgV} : Ix.Cert.ProgramBridge.PerChipConfig
[3715] open  {pcV} : Ix.Cert.ProgramBridge.CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV
[3716] open  hbV : Ix.Cert.ProgramBridge.buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = Except.ok ⟨idV, pcV⟩
[3717] open  hkV : Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pcV exV entryIdxV = Except.ok keyV
[3718] open  hrootV : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pcV.cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)) entryIdxV = true
[3719] open  hpinV : Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV = true
[3720] open  hDepthCapV : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV
[3721] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCapV fuelEraseMinV pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) rowCapV) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true
[3722] open  hTV : Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables) = true
[3723] open (local)  _hslots : sysV.fri.numQueries + 1 ≤ slots
[3724] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3725] open (local)  _hAdvU : ∀ (d : Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU d k)
[3726] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3727] open (local)  _hQV : Q + (m + 1) * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3728] open (local)  attemptBind : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3729] open (local)  attemptShard : Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin m → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3730] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.SharedSpongeQuery stepMax chunkMax rowMax → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptBind dV_H a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptBind dV_H a) ∧ (∀ (j : Fin m), Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptShard dV_H a j) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptShard dV_H a j)) ∧ ∃ bindRef b shardSpecs dB dS, Ix.Claim.de bindRef = Except.ok (Ix.Claim.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptBind dV_H a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 dB ∧ (∀ (j : Fin m), Ix.Cert.IxVMBridge.batchClaimsFp (attemptShard dV_H a j).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV (dS j)] ∧ Ix.Claim.de (shardSpecs j).1 = Except.ok (shardSpecs j).2 ∧ IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure (shardSpecs j).1) = IxCCAiur.IxVM.CompiledChain.addr64OfDigest16 (dS j)) ∧ (∀ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput), List.map (fun s => (s.claimBytes, s.claim)) shards = List.ofFn shardSpecs → IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards → IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet pBind b shards) ∧ ¬Refine.EndToEnd.CompiledIxVMAggrE2E.ShardedPartitionGluedOutcome hΩ bindRef b (List.ofFn shardSpecs)
[3731] open (local)  _hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots
[3732] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3733] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds k)
[3734] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3735] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3736] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3737] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3738] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3739] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3740] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3741] open  hb : Ix.Cert.ProgramBridge.buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = Except.ok ⟨id, pc⟩
[3742] open  hshape : Ix.Cert.MultiStark.BatchLogDeg23.keyIxVmC2p23ShapeOkB key = true
[3743] open  hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth
[3744] open  hHfuel : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap fuelEraseMin pc.cert.compiled.inlined.program.functions.length pc.cert.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap) IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true
[3745] open  h : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l
[3746] open  {rA} : Cryptix.CertiFRI.P3.Digest
[3747] open  hkey : kA.preprocessedCommit = some #[rA]
[3748] open  hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) = [1 :: ↑Ix.Cert.ProgramBridge.recursionEntryIndex :: (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++ List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb)))]
[3749] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d
[3750] open  h : AggregatePure.verifyAggregateStep ad od s = 1
[3751] open  hk : Refine.EndToEnd.CompiledIxVMOuterAggrExtract.KeyChecks kA kV idxA idxV ad s
[3752] open  link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink source entry kA sysA TA idxA
[3753] open  {a} : Ix.Cert.IxVMBridge.Digest8
[3754] open  {b} : Ix.Cert.IxVMBridge.Digest8
[3755] open  batch : IxCC.AiurBackend.CompiledVerifierIngress.CheckedBatch kA sysA TA idxA a b (Ix.Cert.Aggr.Recursion.byteStmt Ix.Cert.MultiStark.Pinned.proofMessagesBytes n)
[3756] open  hLeaf8 : ∀ {preV : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap rowCap kV sysV TV idxV d preV → LeafConcl d
[3757] open (local)  children : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → List Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3758] open (local)  calls : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns
[3759] open (local)  Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns Cryptix.CertiFRI.P3.Digest Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3760] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter specO.setupO R Class (Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.OuterExtractHolds8WithCap rowCap kA kV sysV TV idxV) (Refine.EndToEnd.CompiledIxVMOuterAggrExtract.LocalStep preambleOf source entry kA kV idxA idxV) κ
[3761] open (local)  a : ∀ (vk : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv vk) WO
[3762] open (local)  a : Class A (fun ko => adv (specO.vkBytesO ko)) fun p => Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode.outer p.1 (output p.2)
[3763] open (local)  n : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractNode
[3764] open (local)  a : ¬Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3765] open (local)  a : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterExtractLeaf kA kV n
[3766] open  {pre} : Cryptix.CertiFRI.Stark.HidingPreset
[3767] open  hP : Ix.Cert.MultiStark.OuterCompact.outerProfile true profile = some Pf
[3768] open  hpre : Ix.Cert.MultiStark.OuterCompact.outerHidingPreset profile = some pre
[3769] open  hwO : keyO.key.wireOk = true
[3770] open  hrwO : keyO.randomizerWidth < 65536
[3771] open  hmlO : keyO.minLogDegree < 65536
[3772] open  hrootO : keyO.key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.KeygenZk.fixedRootZk sysO TO]
[3773] open  hkcO : Pf.zkKeyChecksSingleImported pre (Cryptix.CertiFRI.P3.Wire.encodeZkKey keyO) TO false true = true
[3774] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled bs = true
[3775] open (local)  a : ∀ (kk Q : ℕ), 0 ≤ κ kk Q
[3776] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[3777] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Unit × A) × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[3778] open (local)  a : Class ((Unit × A) × Bool) (Refine.EndToEnd.CompiledIxVMOuterE2E.jointInnerAdv specO adv outerOut) rootI
[3779] open  hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiledStrict bs = true
[3780] open (local)  keyO : Cryptix.CertiFRI.P3.Wire.Key
[3781] open (local)  sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[3782] open (local)  TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[3783] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some keyO
[3784] open (local)  a : keyO.toSystem = some sysO
[3785] open (local)  a : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3786] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sysO TO
[3787] open (local)  LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO
[3788] open  cfgLeaf : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3789] open  Vview : IxVM.Refinement.View
[3790] open  seeds : List Address
[3791] open  AxHolds : Address → Address → Prop
[3792] open  EvalHolds : Address → Ix.DynamicLink.EvalAssumption → Prop
[3793] open  LinkHolds : Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3794] open  LiteralClassOf : Address → Address → Prop
[3795] open  DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop
[3796] open  LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → Address → Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop
[3797] open  hLinkSound : ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : Address} {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}, DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀
[3798] open  hClassAx : ∀ {b k a : Address}, LiteralClassOf b k → AxHolds k a → AxHolds b a
[3799] open  hClassEval : ∀ {b k : Address} {e : Ix.DynamicLink.EvalAssumption}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e
[3800] open  hClassLink : ∀ {b k : Address} {l : Ix.DynamicLink.LinkedCircuitEntry}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l
[3801] open  shardCount : ℕ → ℕ
[3802] open  shardResidual : ℕ → ℕ → Ix.Cert.MultiStark.K
[3803] open  messagesAccFn : ℕ → Ix.Cert.MultiStark.K
[3804] open  hBatchSound : ∀ (batchId : ℕ) (mode : Aggr.ValidatorMode Address) (S A Ax : Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop), Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId) (Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) = Ix.Cert.Aggr.kResidualMonoid.zero → ∀ (batchClaim : ℕ → Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop), batchClaim batchId mode S A Ax EvalA → (Aggr.ValidatorMode.bindingCond (fun b => b = b₀) mode → ∀ (x : Address), S x → Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds (fun x x_1 => x_1 ∈ seeds → Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨ Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel b₀ hashedBlobs seeds) mode.bindingOf Ax EvalA (fun x => False) x) ∧ ∀ (x y : Address), S x → Dep x y → S y ∨ A y
[3805] open (local)  ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a) tbl
[3806] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO
[3807] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true
[3808] open  hTO : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysO TO = true
[3809] open  hRootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO]
[3810] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2MixedMirrorBridge sysO TO LO
[3811] open  {rejectInactive} : Bool
[3812] open  hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf
[3813] open  hkO : Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true
[3814] open  bridge : Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2SingleMirrorBridge sysO TO LO
[3815] open  hacc : Ix.Cert.MultiStark.OuterCompact.outerAccepts false profile vkBytesO claims proof = true
[3816] open  hkO : Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false profile vkBytesO fixed = true
[3817] open  hfixedO : Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixed = some TO
[3818] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound progA kA
[3819] open  {cfg} : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig
[3820] open  {view} : IxVM.Refinement.View
[3821] open  {hashedBlobs} : List ByteArray
[3822] open  {refs} : List ByteArray
[3823] open  {b₀} : Address
[3824] open  {entries} : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry
[3825] open  {Dep} : Address → Address → Prop
[3826] open  hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure (Cryptix.CertiFRI.P3.Wire.encodeKey kV) = Except.ok progA
[3827] open  hAggrKey : Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound MultiStark.aggregateProgram kA
[3828] open  hops : Fin 1 → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3829] open  pins : Fin 0 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3830] open  hHopsPins : Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins
[3831] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3832] open  pins : Fin 7 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3833] open  {m} : ℕ
[3834] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop
[3835] open  pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[3836] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysA.fri.numQueries + 1)) ≤ slots
[3837] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3838] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3839] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3840] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA)) ^ 2 ≤ 2 ^ 123
[3841] open (local)  _hQA : (Q + NvA + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV)) ^ 2 ≤ 2 ^ 123
[3842] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3843] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3844] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3845] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig)
[3846] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig)
[3847] open  hStep : ∀ (bL : Address) (Ax : Address → Prop) (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop) (x : Address), sem.Checked bL Ax (fun x => False) Linked x → (∀ (y : Address), sem.Dep x y → ValidLinked bL Ax Linked y) → ValidLinked bL Ax Linked x
[3848] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysA BA → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dA_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ ∃ dF dV aDig bDig, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig)
[3849] open  hretO : Ix.Cert.ProgramBridge.retainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.cert = true
[3850] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6OuterRecShape sysO BO
[3851] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots
[3852] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3853] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3854] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3855] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3856] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[3857] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3858] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3859] open (local)  attemptO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3860] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.Outer.OuterMirrorLenientHolds (attemptO ds a).batch.preamble)
[3861] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysF BF sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3862] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA TA + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[3863] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3864] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3865] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3866] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMOuterQrom.ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dA_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dA_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ ∃ aDig bDig dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.ProgramBridge.claimFpOf idxA (Ix.Cert.ProgramBridge.tupleWords (Ix.Cert.ProgramBridge.digestPair aDig bDig))] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterQrom.QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble)
[3867] open  hshapeO : Refine.EndToEnd.CompiledIxVMOuterQrom.Ep1V6Tiling2MixedShape sysO BO
[3868] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[3869] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3870] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sysO (attemptO ds a).batch.preamble = true ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3871] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV)
[3872] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysO BO sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dO_H, dV_H);
    Refine.EndToEnd.CompiledIxVMOuterQrom.QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H (attemptO ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptO ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dB dA, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ ¬(Refine.EndToEnd.CompiledIxVMOuterE2E.OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB)
[3873] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39) certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepthV
[3874] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) fuelEraseMinV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlopeV bindSlackV (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan) (2 ^ 39)) 0 constFoldV = true
[3875] open (local)  _hslots : max sysF.fri.numQueries sysV.fri.numQueries + 1 ≤ slots
[3876] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3877] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3878] open (local)  _hQF : (Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[3879] open (local)  _hQV : (Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3880] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3881] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3882] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3883] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3884] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[3885] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3886] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3887] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3888] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3889] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF) ^ 2 ≤ 2 ^ 123
[3890] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3891] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3892] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF ≤ 2 ^ 64
[3893] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMQrom.TwoCircuitSpongeQuery sysF BF sysV BV → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchShared stepMax chunkMax rowMax s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ ∃ dF dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dV
[3894] open (local)  _hslots : sys.fri.numQueries + 1 ≤ slots
[3895] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3896] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[3897] open (local)  {Nv} : ℕ
[3898] open (local)  _hQ : (Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^ 2 ≤ 2 ^ 123
[3899] open (local)  _hNv : B.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤ Nv
[3900] open (local)  attempt : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3901] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ ∃ d16, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d16] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d16
[3902] open  {B} : Cryptix.CertiFRI.Stark.BatchBounds
[3903] open (local)  _hQ : Q + Nv + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 64
[3904] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attempt d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attempt d a) ∧ ∃ d16, Ix.Cert.IxVMBridge.batchClaimsFp (attempt d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx d16] ∧ ¬IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion V d16
[3905] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3906] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest → Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[3907] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3908] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchWithCap rowCap s₀ key sys B H d (attemptA d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB d a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3909] open (local)  [inst] : (H : Cryptix.CertiFRI.Qrom.PinnedSpongeQuery sys B.toBounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have d := Cryptix.CertiFRI.Qrom.pinnedFixedRootH s₀ sys T B.toBounds H;
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptB d a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatch s₀ key sys B H d (attemptA d a) ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA d a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdx dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt)
[3910] open  {G} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain
[3911] open  {q} : ℕ
[3912] open  {parent} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3913] open  {child} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3914] open  {δ} : ℝ
[3915] open  common : ∀ (d : G.D) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.FeasibleChoice parent child d p
[3916] open  common : ∀ (H : G.H) (p : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt), Refine.EndToEnd.CompiledIxVMRecursiveQrom.NeedsChild parent child H p → (∃ r, child.accepted H r) → Refine.EndToEnd.CompiledIxVMRecursiveQrom.PublicChild parent child (Cryptix.CertiFRI.Oracle.OracleComp.run H G.keygen) p
[3917] open  {q'} : ℕ
[3918] open  know : Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ
[3919] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3920] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ
[3921] open (local)  P : G.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3922] open  parent : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3923] open  child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3924] open (local)  other : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3925] open  {budget} : ℕ
[3926] open  {κ} : ℝ
[3927] open  {ε} : ℝ
[3928] open  {start} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[3929] open  {c} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3930] open  prev : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k
[3931] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c
[3932] open  rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3933] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)
[3934] open  cost : c.total q ≤ n
[3935] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ
[3936] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε
[3937] open  loss : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child * ε ≤ κ
[3938] open  loss : δ + ε ≤ κ
[3939] open  vk₀ : Cryptix.CertiFRI.P3.Wire.Key
[3940] open  rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows
[3941] open  hMir : Refine.Outer.RecursionEntryMirrorLenient (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀)
[3942] open (local)  q' : ℕ
[3943] open (local)  δ : ℝ
[3944] open (local)  a : δ < 1
[3945] open  m : ℕ
[3946] open  hm2 : 2 ≤ m
[3947] open  hdvd : m ∣ 2 ^ 32
[3948] open (local)  read : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3949] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0
[3950] open (local)  P : Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain.H → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Prop
[3951] open  h1 : Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 1
[3952] open  read : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Attempt
[3953] open  hrec : A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Recovered parent child read) ≤ 1 / ↑m * A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)
[3954] open  queries : n ^ 2 ≤ 2 ^ 125
[3955] open  err : δ < 1 / 512
[3956] open (local)  q : ℕ
[3957] open (local)  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q
[3958] open  V : Type u_1
[3959] open  {keyL} : Cryptix.CertiFRI.P3.Wire.Key
[3960] open  {args} : Ix.Cert.IxVMBridge.Digest16 → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)
[3961] open  cL : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3962] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry keyL cL.sys cL.T idx args fun d => List.ofFn d
[3963] open  prog : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert
[3964] open  unit : L.result = Aiur.Value.tuple Ix.Cert.MultiStark.Fp []
[3965] open  fixed : cL.sys.FixedOk
[3966] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true
[3967] open  shapeL : Ix.Cert.Security.IxVm2p23_4096ShShape cL.sys cL.B
[3968] open  slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots
[3969] open  commitL : cL.sys.fri.commitPowBits ≤ G.width
[3970] open  cO : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3971] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CompiledTraceHop cO
[3972] open  cap : n ≤ 2 ^ 64
[3973] open  costL : cL.total Q ≤ n
[3974] open  costO : cO.total Q ≤ n
[3975] open  d : Ix.Cert.IxVMBridge.Digest16
[3976] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[3977] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[3978] open  A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q
[3979] open  queries : n ^ 2 ≤ 2 ^ 127
[3980] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d) * ε < 1 / 8
[3981] open  hkeyL : Ix.Cert.MultiStark.Pinned.keyOk keyL = true
[3982] open  hsysL : keyL.toPinnedSystem = some cL.sys
[3983] open  hbsL : Ix.Cert.MultiStark.Pinned.pinnedBuild keyL = some cL.sys
[3984] open  hBL : cL.B = (Ix.Cert.MultiStark.Pinned.aiurProfile keyL).bounds
[3985] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapCompiledTraceHop cO
[3986] open  cap : n ^ 2 ≤ 2 ^ 123
[3987] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ δ
[3988] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d)) ≤ ε
[3989] open  queries : n ≤ 2 ^ 61
[3990] open  err : δ + Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrapFullCap cO hop.key (Refine.EndToEnd.CompiledIxVMRecursiveQrom.compiledTraceRows (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d))) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap cL keyL idx rowCap d) * ε < 1 / 8
[3991] open  c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G
[3992] open  L : Ix.Cert.ProgramBridge.ProgramLink source entry key c.sys c.T idx args fun d => List.ofFn d
[3993] open  fixed : c.sys.FixedOk
[3994] open  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true
[3995] open  shape : Ix.Cert.Security.IxVm2p23_4096ShShape c.sys c.B
[3996] open  slots : c.sys.fri.numQueries + 1 ≤ G.slots
[3997] open  commit : c.sys.fri.commitPowBits ≤ G.width
[3998] open  fit : c.Fits budget
[3999] open  {last} : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G
[4000] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Chain (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q (k + 1) ε
[4001] open  cost : c.total budget ≤ n
[4002] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n δ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[4003] open  err : κ < 1 / 512
[4004] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) budget last Q 8
[4005] open  cost : c.total Q ≤ n
[4006] open  {tot} : ℝ
[4007] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain n (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf c key idx rowCap d) last Q 8 tot
[4008] open  hsys : key.toPinnedSystem = some c.sys
[4009] open  hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some c.sys
[4010] open  hB : c.B = (Ix.Cert.MultiStark.Pinned.aiurProfile key).bounds
[4011] open  chain : Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain n κ (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leafFullCap c key idx rowCap d) budget last Q 8
[4012] open  queries : n ≤ 2 ^ 60
[4013] open  hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop cO
[4014] open  edge : ∀ (ds : G.D), Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).vk ds) ((Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d).rows ds) (rows ds)
[4015] open  blocked : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ δ
[4016] open  ambiguous : ∀ (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G Q), A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap cO hop.key rows) (Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf cL keyL idx rowCap d)) ≤ ε
[4017] open  PO : Cryptix.CertiFRI.Stark.Profile
[4018] open  {kO} : Cryptix.CertiFRI.P3.Wire.Key
[4019] open  {d₀O} : Cryptix.CertiFRI.P3.Digest
[4020] open  hwO : kO.wireOk = true
[4021] open  hckO : kO.check = true
[4022] open  hksO : kO.toSystem = some sysO
[4023] open  hrootO : kO.preprocessedCommit = some #[d₀O]
[4024] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterCompact64Shape sysO PO
[4025] open  outerProg : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
[4026] open  prepO : Aiur.Modules.Prepared outerProg.prog
[4027] open  hmO : outerProg.Matches prepO
[4028] open  {selO} : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances
[4029] open  hfindO : prepO.find? outerProg.entry = some selO
[4030] open  hresO : selO.resolved.name = outerProg.entry
[4031] open  hretO : Ix.Cert.ProgramBridge.tiling2RetainedOkB outerProg.retained LO.base = true
[4032] open (local)  _hfslots : max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sysO 3) ≤ fslots
[4033] open (local)  _hslots : max (sysF.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots
[4034] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4035] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[4036] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4037] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[4038] open (local)  _hNvO : Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO
[4039] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4040] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4041] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4042] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[4043] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4044] open  {kO} : Cryptix.CertiFRI.P3.Wire.ZkKey
[4045] open  hwO : kO.key.wireOk = true
[4046] open  hrwO : kO.randomizerWidth < 65536
[4047] open  hmlO : kO.minLogDegree < 65536
[4048] open  hrootO : kO.key.preprocessedCommit = some #[d₀O]
[4049] open  hshapeO : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.OuterZkCompact64Shape sysO PO
[4050] open (local)  _hfslots : max 32 Cryptix.CertiFRI.Stark.defaultTensorChallengeCap ≤ fslots
[4051] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4052] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4053] open (local)  _hQF : Q + NvF + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[4054] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ≤ 2 ^ 64
[4055] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysF TF + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ≤ 2 ^ 64
[4056] open (local)  attemptF : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4057] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4058] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4059] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[4060] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dF_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H;
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dF_H, dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H (attemptF ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptF ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dF dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptF ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxF dF] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.Frontend.CompiledEndToEnd.FrontendIxVMComposedConclusion hΩ dF dA ∧ IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4061] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5
[4062] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Fslots hops ≤ fslots
[4063] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped61Slots sysV hops ≤ slots
[4064] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4065] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) (step : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds step)
[4066] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4067] open (local)  {NvO} : Fin (7 + 1) → ℕ
[4068] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries) ^ 2 ≤ 2 ^ 123
[4069] open (local)  _hQO : ∀ (j : Fin (7 + 1)), (Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123
[4070] open (local)  _hNvO : ∀ (j : Fin (7 + 1)), (hops j).verifierQueries ≤ NvO j
[4071] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4072] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[4073] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped61MirrorHolds hops (outputO ds a))
[4074] open  hops : Fin 8 → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64
[4075] open (local)  _hfslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Fslots hops ≤ fslots
[4076] open (local)  _hslots : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.multiHopShipped64Slots sysV hops ≤ slots
[4077] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4078] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4079] open (local)  _hQV : Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ j, (hops j).rootQueries ≤ 2 ^ 64
[4080] open (local)  _hQO : ∀ (j : Fin (7 + 1)), Q + NvO j + 2 * (hops j).rootQueries + (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64
[4081] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4082] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest) → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Fin (7 + 1) → ByteArray × ByteArray
[4083] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64SpongeQuery sysV BV hops → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := fun j => Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.sharedRootH s₀ stepMax chunkMax rowMax (hops j) H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptV ds a) ∧ (∀ (j : Fin (7 + 1)), Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.acceptedShared stepMax chunkMax rowMax s₀ (hops j) H (dO_H j) (outputO ds a j).1 (outputO ds a j).2) ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHopShipped64MirrorHolds hops (outputO ds a))
[4084] open  {PO} : Cryptix.CertiFRI.Stark.Profile
[4085] open  preO : Cryptix.CertiFRI.Stark.Preset
[4086] open  hpreO : preO = Cryptix.CertiFRI.Stark.Preset.balanced ∨ preO = Cryptix.CertiFRI.Stark.Preset.fast ∨ preO = Cryptix.CertiFRI.Stark.Preset.ultraZk
[4087] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some kO
[4088] open  hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true
[4089] open (local)  _hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots
[4090] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4091] open (local)  _hAdvU : ∀ (ds : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU ds j)
[4092] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4093] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[4094] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[4095] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4096] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[4097] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4098] open  preO : Cryptix.CertiFRI.Stark.HidingPreset
[4099] open  hdecO : Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytesO = some kO
[4100] open  hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true
[4101] open (local)  {advU} : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → ℕ → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux) → Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4102] open (local)  {ψ0} : Cryptix.CertiFRI.Qrom.QState (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux)
[4103] open (local)  _hQV : (Q + NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO) ^ 2 ≤ 2 ^ 123
[4104] open (local)  _hQO : (Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV) ^ 2 ≤ 2 ^ 123
[4105] open (local)  attemptV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4106] open (local)  outputO : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → ByteArray × ByteArray
[4107] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptV ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dV, Ix.Cert.IxVMBridge.batchClaimsFp (attemptV ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dV] ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion Ix.Kernel.VSet dV ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4108] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4109] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4110] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4111] open (local)  _hQV : Q + 2 * NvV + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV + Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO ≤ 2 ^ 64
[4112] open (local)  _hQO : Q + NvO + 2 * Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO + Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV TV ≤ 2 ^ 64
[4113] open (local)  attemptB : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4114] open (local)  attemptA : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest → Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds × Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width × W_aux → Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest
[4115] open (local)  [inst] : (H : Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds → Cryptix.CertiFRI.Qrom.PinnedSpongeAns fslots slots width) →
  DecidablePred fun a =>
    have dV_H := Refine.EndToEnd.CompiledIxVMQrom.sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H;
    have dO_H := Refine.EndToEnd.CompiledIxVMShippedOuterQrom.sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H;
    have ds := (dV_H, dO_H);
    Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptB ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptB ds a) ∧ Refine.EndToEnd.CompiledIxVMQrom.QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H (attemptA ds a) ∧ Cryptix.CertiFRI.Qrom.BatchLogDegLE 23 (attemptA ds a) ∧ Refine.EndToEnd.CompiledIxVMShippedOuterQrom.QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H (outputO ds a).1 (outputO ds a).2 ∧ ∃ dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr, Ix.Cert.IxVMBridge.batchClaimsFp (attemptB ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dB] ∧ Ix.Cert.IxVMBridge.batchClaimsFp (attemptA ds a).batch.preamble = [Ix.Cert.IxVMBridge.claimFp entryIdxV dA] ∧ IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧ ¬(IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet dA dB ∧ IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧ Refine.EndToEnd.CompressWrapMultiHopE2E.OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base (Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2))
[4116] open  runs : Ix.Cert.Aggr.V7Child.ReceiptTree.Executions s k (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) t
[4117] open  {path} : List ℕ
[4118] open  found : t.atPath path = some (Ix.Cert.Aggr.V7Child.ReceiptTree.leaf claim env)
[4119] open (local)  a : a ∈ o.rom.entries
[4120] open (local)  a : b ∈ o.rom.entries
[4121] open  program : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base
[4122] open  mem : (claim, env) ∈ t.leaves
[4123] open (local)  i : Ix.Cert.Aggr.V7Child.EntryIndex
[4124] open (local)  d : Ix.Cert.IxVMBridge.Digest16
[4125] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) claim)
[4126] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest claim) refClaim refRoleBytes refConstBytes rt falseAddr
[4127] open  checked : Ix.Cert.Aggr.V7Child.ReceiptTree.checkSource s = true
[4128] open (local)  p : List ℕ
[4129] open (local)  x : Ix.Cert.Aggr.V7Child.ReceiptTree
[4130] open (local)  a : t.atPath p = some x
[4131] open (local)  mode : Bool
[4132] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key wire x.output.envelope = Except.ok ()
[4133] open (local)  c : Ix.Claim
[4134] open (local)  e : ByteArray
[4135] open (local)  a : (c, e) ∈ t.leaves
[4136] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) c)
[4137] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaim refRoleBytes refConstBytes rt falseAddr
[4138] open (local)  b : Ix.Claim
[4139] open (local)  eb : ByteArray
[4140] open (local)  a : Ix.Claim
[4141] open (local)  ea : ByteArray
[4142] open (local)  a : (b, eb) ∈ t.leaves
[4143] open (local)  a : (a, ea) ∈ t.leaves
[4144] open (local)  pB : IxCCAiur.IxVM.VerifyParams
[4145] open (local)  pA : IxCCAiur.IxVM.VerifyParams
[4146] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pB
[4147] open (local)  a : IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pA
[4148] open (local)  a : IxCCAiur.IxVM.verify pB dBw.lo.w0 dBw.lo.w1 dBw.lo.w2 dBw.lo.w3 dBw.lo.w4 dBw.lo.w5 dBw.lo.w6 dBw.lo.w7 dBw.hi.w0 dBw.hi.w1 dBw.hi.w2 dBw.hi.w3 dBw.hi.w4 dBw.hi.w5 dBw.hi.w6 dBw.hi.w7 = 1
[4149] open (local)  a : IxCCAiur.IxVM.verify pA dAw.lo.w0 dAw.lo.w1 dAw.lo.w2 dAw.lo.w3 dAw.lo.w4 dAw.lo.w5 dAw.lo.w6 dAw.lo.w7 dAw.hi.w0 dAw.hi.w1 dAw.hi.w2 dAw.hi.w3 dAw.hi.w4 dAw.hi.w5 dAw.hi.w6 dAw.hi.w7 = 1
[4150] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.binding
[4151] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.check
[4152] open (local)  a : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pA.claim
[4153] open (local)  a : (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseAddr64 (IxCCAiur.IxVM.Wire.parseClaimHeader pB.claim).rest).rest).addr = (IxCCAiur.IxVM.ClaimVerify.parseClaimContext (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).rest).bindingAddr
[4154] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pB.claim
[4155] open (local)  a : Ix.Kernel.Binding.roleSpecKindNat r = 5
[4156] open (local)  k : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4157] open (local)  c : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[4158] open (local)  a : c ∈ env.consts
[4159] open (local)  cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[4160] open (local)  value : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4161] open (local)  hint : Ix.Kernel.ReducibilityHint
[4162] open (local)  a : c = Ix.Kernel.ConstantInfo.defnInfo cv value hint
[4163] open (local)  mI : ℕ
[4164] open (local)  rP : ℕ
[4165] open (local)  rules : List (Ix.Kernel.RecRule Ix.Kernel.Mode.anon)
[4166] open (local)  a : c = Ix.Kernel.ConstantInfo.recInfo cv mI rP rules
[4167] open (local)  r : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[4168] open (local)  a : r ∈ rules
[4169] open (local)  lvls : List Ix.Kernel.Level
[4170] open (local)  pins : List (Ix.Kernel.Expr Ix.Kernel.Mode.anon)
[4171] open (local)  a : r.fire = Ix.Kernel.RecRuleFire.nested lvls pins
[4172] open (local)  l : Ix.Kernel.Level
[4173] open (local)  a : l ∈ lvls
[4174] open (local)  pin : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4175] open (local)  a : pin ∈ pins
[4176] open (local)  tbl : Ix.Kernel.ProjTable Ix.Kernel.Mode.anon
[4177] open (local)  a : c = Ix.Kernel.ConstantInfo.projInfo tbl
[4178] open (local)  b : Ix.Kernel.Expr Ix.Kernel.Mode.anon
[4179] open (local)  a : tbl.bodies[i]? = some b
[4180] open (local)  caps : Ix.Kernel.IndCaps Ix.Kernel.Mode.anon
[4181] open (local)  a : c = Ix.Kernel.ConstantInfo.indInfo cv caps
[4182] open (local)  a : caps.unitlike = true
[4183] open (local)  a : caps.eta = true
[4184] open (local)  rl : Ix.Kernel.RecRule Ix.Kernel.Mode.anon
[4185] open (local)  a : rl ∈ rules
[4186] open (local)  c : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4187] open (local)  a : c ∈ Ix.Kernel.natOpNames ∨ c ∈ Ix.Kernel.natDivModNames
[4188] open (local)  a : Ix.Kernel.natOpStored env c = true
[4189] open (local)  T : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4190] open (local)  cvT : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon
[4191] open (local)  a : env.find? T = some (Ix.Kernel.ConstantInfo.indInfo cvT caps)
[4192] open (local)  a : Ix.Kernel.reservedBasisNames.contains T = false
[4193] open (local)  a : Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts
[4194] open (local)  ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet
[4195] open (local)  n : Ix.Kernel.Key Ix.Kernel.Mode.anon
[4196] open (local)  a : env.find? n = some ci
[4197] open (local)  φ₁ : Ix.Kernel.LevelParam → ℕ
[4198] open (local)  φ₂ : Ix.Kernel.LevelParam → ℕ
[4199] open (local)  a : ∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p
[4200] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[4201] open (local)  a : c.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.emptyName []
[4202] open (local)  a : ci.toConstantVal.type = Ix.Kernel.Expr.const Ix.Kernel.falseName []
[4203] open (local)  b : IxCCAiur.IxVM.IxonWire.WRoleBinding
[4204] open (local)  a : b ∈ rt.bound
[4205] open (local)  a : IxCCAiur.IxVM.ClaimVerify.roleIdxIsNeverInstalled b.roleIdx = false
[4206] open (local)  pe : Ix.Kernel.PrimEnable
[4207] open (local)  a : pe.int = true
[4208] open (local)  a : pe.bitVec = true
[4209] open (local)  a : pe.str = true
[4210] open (local)  addr : IxCCAiur.IxVM.Wire.Addr64
[4211] open (local)  bs : IxCCAiur.IxVM.Wire.ByteList
[4212] open (local)  a : IxCCAiur.IxVM.IxonWire.blobTrieLookup st.blobs addr = some bs
[4213] open (local)  c₀ : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon
[4214] open (local)  a : c₀ ∈ block
[4215] open (local)  a : IxCCAiur.IxVM.WireLift.ByteListOk pA.claim
[4216] open (local)  a : hdr.validator = 3 ∨ hdr.validator = 4
[4217] open (local)  a : pCtx.hasAxioms = true
[4218] open (local)  X : Ix.Kernel.Env Ix.Kernel.Mode.anon
[4219] open (local)  a : Ix.Kernel.EnvExt envB X
[4220] open (local)  a : ci ∈ envB.consts
[4221] open (local)  a : ci ∈ envT.consts
[4222] open (local)  a : (IxCCAiur.IxVM.Wire.parseClaimHeader pA.claim).kind = IxCCAiur.IxVM.Wire.ClaimKind.checkEnv
[4223] open (local)  a : IxCCAiur.IxVM.Wire.Addr64
[4224] open (local)  a : a ∈ seeds
[4225] open (local)  a : Ix.Kernel.EnvExtThmBlind envB X
[4226] open (local)  refClaimB : ByteArray
[4227] open (local)  refClaimT : ByteArray
[4228] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4229] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest b) (IxCCAiur.IxVM.V7VerifiedLeaf.digest a) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4230] open (local)  statement : ByteArray
[4231] open (local)  a : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive statement proof
[4232] open (local)  a : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope mode key (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed (↑idx) other) proof = Except.ok ()
[4233] open  hTF : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sysF (Ix.Cert.MultiStark.FixedTables.fixedTrace sysF (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (Ix.Cert.ProgramBridge.certBytecodeOf certF exF)).fixedTables) = true
[4234] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapNarrowHop
[4235] open  hTrans : ∀ (i : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops), (hops i).isTransparent = true
[4236] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.CompressWrapMultiHopE2E.ShippedCompressWrapHop
[4237] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4238] open  {extNames} : Fin (m + 1) → String
[4239] open  {bases} : Fin (m + 1) → Ix.Cert.ProgramBridge.Tiling2ExportBase
[4240] open  {pres} : Fin (m + 1) → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4241] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds extNames bases pres
[4242] open  vkDig : Fin (m + 1) → ByteArray
[4243] open  cb : Fin (m + 1) → ByteArray
[4244] open  hvk0 : (vkDig 0).size = 32
[4245] open  hpinSizes : ∀ (i : Fin m), (pins i).vkDigest.size = 32
[4246] open  hvkStep : ∀ (i : Fin m), vkDig i.succ = (pins i).vkDigest
[4247] open  hcbStep : ∀ (i : Fin m), Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) = some (cb i.succ)
[4248] open  hcbSize : ∀ (i : Fin (m + 1)), (cb i).size < 2 ^ 35
[4249] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[4250] open  hRname : ∀ (i : Fin (m + 1)), (R i).name = extNames i
[4251] open  hRargs : ∀ (i : Fin (m + 1)), (R i).args = [IxVM.Refinement.digest8Value Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digest8Value (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[4252] open  hclaims : ∀ (i : Fin (m + 1)), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[4253] open (local)  i : Fin (m + 1)
[4254] open  {fuels} : Fin k → ℕ
[4255] open  {extNames} : Fin k → String
[4256] open  {bases} : Fin k → Ix.Cert.ProgramBridge.Tiling2ExportBase
[4257] open  {pres} : Fin k → Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4258] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorFHolds fuels extNames bases pres
[4259] open  hfuel0 : ∀ (i : Fin k), ↑i = 0 → fuels i ≤ 64
[4260] open  vkDig : Fin k → ByteArray
[4261] open  cb : Fin k → ByteArray
[4262] open  hvkSize : ∀ (i : Fin k), (vkDig i).size = 32
[4263] open  hcbSize : ∀ (i : Fin k), (cb i).size < 2 ^ 35
[4264] open  R : (i : Fin k) → Ix.Cert.ProgramBridge.Tiling2RootSpec (bases i)
[4265] open  hRname : ∀ (i : Fin k), (R i).name = extNames i
[4266] open  hRargs : ∀ (i : Fin k), (R i).args = [IxVM.Refinement.digest8Value Refine.EndToEnd.CompressWrapMultiHopE2E.zeroDigest8, IxVM.Refinement.digest8Value (Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapStmtDigest (vkDig i) (cb i))]
[4267] open  hclaims : ∀ (i : Fin k), Ix.Cert.IxVMBridge.batchClaimsFp (pres i) = Ix.Cert.ProgramBridge.requestClaimRows (bases i).S (bases i).idOf (R i).root
[4268] open  hClose : ∀ (i : Fin k) (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words), (AddressV05.blake3Pure kb).hash = vkDig i → Refine.Lenient.verifyMultiStarkProofPureF (fuels i) sd cd (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = 1 → if ↑i = 0 then VerifierEntries.streamsFit (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes (cb i).data.toList) (WireBridge.ofBytes pb.data.toList) = true ∧ WireBridge.claimsAtMostOneOk (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val (StarkWire.readClaims (WireBridge.ofBytes (cb i).data.toList)).val = 1 ∧ ∃ key, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ Ix.Cert.MultiStark.Pinned.keyOk key = true ∧ Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom key = false ∧ WireBridge.keyRowWeightsMirrorOk key = true ∧ Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true else ∃ P pre key sys, (pre = Cryptix.CertiFRI.Stark.Preset.balanced ∨ pre = Cryptix.CertiFRI.Stark.Preset.ultraZk) ∧ pre.pinned = true ∧ P.bounds.shards = 1 ∧ P.bounds.messages = 0 ∧ Cryptix.CertiFRI.P3.Wire.decodeKey kb = some key ∧ key.toPinnedSystem = some sys ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk P pre sys false true = true ∧ Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk P sys = true ∧ P.verifyBytesPinned kb (cb i) (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) pb = true
[4269] open (local)  i : Fin k
[4270] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.compactFourHops → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[4271] open (local)  i : Fin 3
[4272] open (local)  i : Fin (3 + 1)
[4273] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4274] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), (adv p).QueryBound Q
[4275] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4276] open (local)  hopOut : Fin (3 + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[4277] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4278] open (local)  a : Class (((Fin (3 + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (3 + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[4279] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (3 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4280] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictPinnedHop
[4281] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictTransparentHop
[4282] open  interHops : Fin 7 → Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSinglePinnedHop
[4283] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleTransparentHop
[4284] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowMixedStrictZkPinnedVkHop
[4285] open  finalHop : Refine.EndToEnd.ConstructiveMultiHopE2E.NarrowSingleZkPinnedVkHop
[4286] open  hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop
[4287] open (local)  i : Fin m
[4288] open (local)  adv : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4289] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[4290] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4291] open (local)  hopOut : Fin (m + 1) → (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray
[4292] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4293] open (local)  a : Class (((Fin (m + 1) → Cryptix.CertiFRI.P3.Digest) × A) × (Fin (m + 1) → Bool)) (Refine.EndToEnd.ConstructiveMultiHopE2E.multiHopInnerAdv specs adv hopOut) rootI
[4294] open (local)  a : ∀ (b : Bool) (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4295] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4296] open (local)  WF : ℕ
[4297] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), (adv p).QueryBound Q
[4298] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4299] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompiledIxVMOuterE2E.narrowOuterHopLoad (adv p) WO
[4300] open (local)  outF : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → ByteArray × ByteArray × ByteArray
[4301] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4302] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (7 + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (7 + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[4303] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (7 + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4304] open  hDepthCapV : IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth ≤ maxDepth
[4305] open  hHfuelV : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV fuelEraseMin certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth bindSlope bindSlack (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (IxCC.AiurBackend.StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCapV) 0 constFold = true
[4306] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Refine.EndToEnd.CompiledPcd.CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ
[4307] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4308] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), (adv p).QueryBound Q
[4309] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4310] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Single 2) (adv p) WO
[4311] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool → Ix.Cert.Aggr.Recursion.ByteNode
[4312] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A) × Bool × Bool) (Refine.EndToEnd.FrontendOuterE2E.frontendJointInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specO adv outF outerOut) rootI
[4313] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4314] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ
[4315] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCapV kA kV sysV TV idxV) (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ
[4316] open  hops : Fin Refine.EndToEnd.ConstructiveMultiHopE2E.maxAiurHops → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[4317] open  {TF} : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4318] open  hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop
[4319] open  {AggrRel} : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) → (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop
[4320] open  {JointFails} : ByteArray → (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[4321] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails
[4322] open (local)  a : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap rowCap kA kV sysV TV idxV) (AggrRel preparedA argsOf execChildren) κ
[4323] open (local)  adv : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A
[4324] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), (adv p).QueryBound Q
[4325] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (profF.bounds.shards + 1)) (adv p) WF
[4326] open (local)  a : ∀ (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4327] open (local)  rootI : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool) → Ix.Cert.Aggr.Recursion.ByteNode
[4328] open (local)  a : Class (((Cryptix.CertiFRI.P3.Digest × (Fin (m + 1) → Cryptix.CertiFRI.P3.Digest)) × A) × Bool × (Fin (m + 1) → Bool)) (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopInnerAdv (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sysF TF) (fun r => Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith keyF r)) verifyMF specs adv outF hopOut) rootI
[4329] open (local)  a : ∀ (b : Bool) (p : ((Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × ByteArray) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad (Ix.Cert.MultiStark.Pinned.aiurProfile kA) (Ix.Cert.MultiStark.Pinned.aiurProfile kV) b) (adv p) (WI b)
[4330] open (local)  pins : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin
[4331] open (local)  vkDig : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[4332] open (local)  cb : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → Fin (m + 1) → ByteArray
[4333] open (local)  rootSpec : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A → (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[4334] open  {InnerFails} : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) → Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop
[4335] open  hConc : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopHeterogeneousPcdConclusion (Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
[4336] open (local)  a : ∀ (p : (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × (Fin (m + 1) → ByteArray)), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost Refine.EndToEnd.CompressWrapMultiHopE2E.outerHopLoad (adv p) WO
[4337] open  cps : Fin (m + 1) → ByteArray × ByteArray
[4338] open  hChain : Refine.EndToEnd.CompressWrapMultiHopE2E.CompressWrapMultiHopMirrorHolds (fun i => (hops i).toCompressWrapNarrowHop.extName) (fun i => (hops i).toCompressWrapNarrowHop.base) fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)
[4339] open  R : (i : Fin (m + 1)) → Ix.Cert.ProgramBridge.Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base
[4340] open  hLive : Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedLiveOuterClaimHolds hops cps pins vkDig cb R
[4341] open  {ci} : IxCC.AiurBackend.Driver.CertifiedFrontInputs
[4342] open  {pins} : IxCC.AiurBackend.ShippedLinkGate.Pins
[4343] open  ok : IxCC.AiurBackend.ShippedLinkGate.okV7Metadata ci fr l pc ex pins = true
[4344] open (local)  b0 : UInt8
[4345] open (local)  b1 : UInt8
[4346] open (local)  b2 : UInt8
[4347] open (local)  b3 : UInt8
[4348] open (local)  b4 : UInt8
[4349] open (local)  b5 : UInt8
[4350] open (local)  b6 : UInt8
[4351] open (local)  b7 : UInt8
[4352] open (local)  b8 : UInt8
[4353] open (local)  b9 : UInt8
[4354] open (local)  b10 : UInt8
[4355] open (local)  b11 : UInt8
[4356] open (local)  b12 : UInt8
[4357] open (local)  b13 : UInt8
[4358] open (local)  b14 : UInt8
[4359] open (local)  b15 : UInt8
[4360] open  {vcert} : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf l.prepared.environment.source l.entry id
[4361] open  ok : IxCC.AiurBackend.ShippedLinkGate.shippedV7LinkGate ci fr l vcert ex vk pins = true
[4362] open  slope : ℕ
[4363] open  slack : ℕ
[4364] open  cap : ℕ
[4365] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExecution.VerifiedNode idxA log m hvA hvV
[4366] open  hLeaf8 : ∀ {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {d : Ix.Cert.IxVMBridge.Digest8}, Refine.EndToEnd.CompiledIxVMAggrExtract.LeafFacts8WithCap (2 ^ 39) kV sysV TV idxV d pre → LeafConcl d
[4367] open  hCount : pcV.cert.compiled.inlined.program.functions.length = 1706
[4368] open  hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5
[4369] open  hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880
[4370] open (local)  a : Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap (2 ^ 39) kA kV sysV TV idxV lf.2
[4371] open  sourceOk : Ix.Cert.Aggr.V7Child.BindingDischarge.checkSource s = true
[4372] open  ok : Ix.Cert.Aggr.V7Child.BindingDischarge.check k zkKey zk a t rhs r = true
[4373] open  entryRun : r.observed s k
[4374] open  bindingRun : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap rhs
[4375] open (local)  a : Ix.Cert.IxVMBridge.ClaimsFor (↑i) d (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑k.vmIdx) a.role)
[4376] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) refClaim refRoleBytes refConstBytes rt falseAddr
[4377] open (local)  child : Ix.Cert.Aggr.V7Child.ReceiptTree
[4378] open (local)  a : t.atPath p = some child
[4379] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4380] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest c) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4381] open  only : t.leaves = [(claim, env)]
[4382] open  layers : ∀ (p : List ℕ) (x : Ix.Cert.Aggr.V7Child.ReceiptTree), t.atPath p = some x → Ix.Cert.Aggr.V7Child.ReceiptTree.Bound s k false x
[4383] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4384] open (local)  a : IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor (IxCCAiur.IxVM.V7VerifiedLeaf.digest a.role) (IxCCAiur.IxVM.V7VerifiedLeaf.digest (a.checkEnv true)) refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
[4385] open  {W} : Type u_3
[4386] open  {Msg} : Type u_4
[4387] open  {Chal} : ℕ → Type u_5
[4388] open  hO : ∀ (j : ℕ), alg.oracleU j = Cryptix.CertiFRI.Qrom.compressedOracle V
[4389] open  p : Ix.Cert.Aggr.V7Child.ReceiptTree.Request.Plan A X Y
[4390] open  context : X × W → A
[4391] open  out : X × W → ByteArray × ByteArray
[4392] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → ∀ (qs : List (X × Y)) (credit : ℕ), Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq i.2 (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) d = some (qs, credit) → ∀ (n : Ix.Cert.Aggr.V7Child.ReceiptTree.Request A), Ix.Cert.Aggr.V7Child.ReceiptTree.Reached p.children (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root (context i.1) zk (out i.1)) n → Refine.EndToEnd.V7CheckedCoverage.InvalidAt s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) p n → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[4393] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → (inspect i).isSome = true
[4394] open  {a} : A
[4395] open  {out} : ByteArray × ByteArray
[4396] open  {bq} : Ix.Cert.Aggr.RelativizedQrom.V7VerifierQueryBudget
[4397] open  pass : Ix.Cert.Aggr.V7Child.ReceiptTree.walk p.next p.queries bq db (Ix.Cert.Aggr.V7Child.ReceiptTree.Request.root a zk out) d = some (qs, credit)
[4398] open  missing : ¬Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4399] open  {keys} : Ix.Cert.Aggr.V7Child.WrapKeys
[4400] open  root : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base callableId ↑keys.vmIdx = true
[4401] open  pass : Refine.EndToEnd.V7CheckedDirect.ready keys.vmKey = true
[4402] open  decodeChal : X → Option ((i : ℕ) × Cryptix.CertiFRI.Oracle.Transcript (Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model) (fun x => Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32) i × Cryptix.CertiFRI.Exec.Stark.IMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
[4403] open  extractChal : ℕ → Y → Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32
[4404] open  hExtract : ∀ (i : ℕ) (p : Cryptix.CertiFRI.Stark.UTensorAns Cryptix.CertiFRI.P3.Fp5Model 32 (Refine.EndToEnd.V7CheckedDirect.slotsFor keys.vmKey) 32 → Prop) (e : ℝ), Cryptix.CertiFRI.Oracle.FractionLE p e → Cryptix.CertiFRI.Oracle.FractionLE (fun y => p (extractChal i y)) e
[4405] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).dec0 (Cryptix.CertiFRI.Stark.batchFirstMessage k.sys pb.batch.preamble) = some pb.batch.preamble → 1 ≤ pb.batch.proofs.size → pb.batch.proofs.size = pb.batch.preamble.headers.size → (∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (hi : i < pb.batch.proofs.size), (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey).shard (Cryptix.CertiFRI.Observation.ext γ :: Cryptix.CertiFRI.Stark.observeNat i :: Cryptix.CertiFRI.Stark.secondMessage pb.batch.proofs[i]) = i) → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys (Ix.Cert.Aggr.V7DirectKey.variant keys.vmKey) (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[4406] open  pass : Refine.EndToEnd.V7CheckedDirect.ready vk = true
[4407] open  capacity : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → 18 ≤ (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys).len
[4408] open  hslots : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key), Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → k.sys.fri.numQueries + 1 ≤ slots
[4409] open  bridge : ∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch) (row : Array Cryptix.CertiFRI.P3.Goldilocks), Cryptix.CertiFRI.Qrom.runAlg alg (Q + Nv) s ≠ 0 → Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false keys.vmKey (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) (out s.1).2 = Except.ok () → ¬IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap (out s.1).2 → Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key keys.vmKey = some k → Ix.Cert.MultiStark.V7PureVerifier.decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb → Cryptix.CertiFRI.P3.Wire.decodeClaims (Ix.Cli.FormalAiur.ixvmClaimsBytes (↑keys.vmIdx) (out s.1).1) = some #[row] → Array.foldl (fun acc h => acc ++ h.claims) #[] pb.batch.preamble.headers = #[row] → List.map Ix.Cert.MultiStark.baseToFp row.toList = Ix.Cert.IxVMBridge.claimFp (↑keys.vmIdx) (IxVM.Refinement.packDigest (Address.b2m16 (out s.1).1.ser)) → Cryptix.CertiFRI.Exec.Stark.PreOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Exec.Stark.RowBudgetOk k.sys (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) pb.batch.preamble → Cryptix.CertiFRI.Qrom.DbHasCollision obs s.2 ∨ ∃ i t, i ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal s.2 t ∧ ¬Ix.Cert.MultiStark.V7PureVerifierSound.v7SdoomedForSys k.sys V (Ix.Cert.MultiStark.V7PureVerifierSound.v7CanonicalBounds k.sys) i t
[4410] open  accepted : IxCCAiur.IxVM.V7VerifiedLeaf.Accepted keys claim env
[4411] open  opened : IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap env
[4412] open  read : (X → Option Y) → N → Option T
[4413] open  valid : T → Prop
[4414] open  project : T → Ix.Cert.Aggr.V7Child.ReceiptTree.Layer
[4415] open  rootOf : X × W → N
[4416] open  labels : ∀ (a : X × W), key (rootOf a) = (zk, Ix.Cert.Aggr.V7Child.PairChild.recursive (out a).1 (out a).2)
[4417] open  readable : ∀ (db : X → Option Y) (n : N), (∀ p ∈ queries n, db p.1 = some p.2) → (read db n).isSome = true
[4418] open  localOk : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → valid w → (project w).output = (key n).2 ∧ List.map key (next i.2 n) = (project w).slots ∧ Ix.Cert.Aggr.V7Child.ReceiptTree.Layer.Evidence s k zkKey (IxCCAiur.IxVM.V7LeafMemo.Replayed vcert callableId cap) (key n).1 (project w)
[4419] open  invalid : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), Cryptix.CertiFRI.Qrom.runAlg alg (Q + bq.total) i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i → ∀ (n : N) (w : T), read i.2 n = some w → ¬valid w → ∃ j tr, j ≤ r ∧ Cryptix.CertiFRI.Qrom.DbSupports decodeChal extractChal i.2 tr ∧ ¬doomed j tr
[4420] open (local)  a : ∀ (i : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ i ≠ 0 → Refine.EndToEnd.V7ExtractedTree.Accepted k zkKey zk (out i.1) → Refine.EndToEnd.V7ExtractedTree.Resolved next queries bq rootOf d i
[4421] open  {hΩ} : Ix.Kernel.VSet.OmegaUniverses
[4422] open  h : Refine.EndToEnd.V7ExtractedTree.Covered hΩ vcert callableId cap s k zkKey zk out
[4423] open  same : t.output = Ix.Cert.Aggr.V7Child.PairChild.recursive out.1 out.2
[4424] open  hsz : key.size < 2 ^ 64
[4425] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
[4426] open  m : Refine.Outer.NarrowFixedHop.Matches key prepared
[4427] open  prep : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4428] open  hm : Refine.Outer.NarrowCW.Matches prep
[4429] open  LO : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T
[4430] open  hsrc : LO.base.source = prep.environment.source
[4431] open  {sel} : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prep.environment.assembly.instances
[4432] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel
[4433] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4434] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true
[4435] open  {pre} : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4436] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds LO pre
[4437] open  reserved : Ix.Cert.IxVMBridge.Digest8
[4438] open  stmtDig : Ix.Cert.IxVMBridge.Digest8
[4439] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec LO.base
[4440] open  a : R.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4441] open  a : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
[4442] open  a : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows LO.base.S LO.base.idOf R.root
[4443] open (local)  i : Fin 8
[4444] open  {predKey} : ByteArray
[4445] open  hsz : predKey.size < 2 ^ 64
[4446] open  prep : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4447] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prep
[4448] open  {T} : Cryptix.CertiFRI.P3.FixedKeygen.FixedTrace Cryptix.CertiFRI.P3.Goldilocks
[4449] open  hsrc : L.base.source = prep.environment.source
[4450] open  hret : Ix.Cert.ProgramBridge.tiling2RetainedOkB Refine.retainedNames L.base = true
[4451] open  hholds : Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre
[4452] open  {sel} : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prep.environment.assembly.instances
[4453] open  hfind : prep.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel
[4454] open  hres : sel.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4455] open  R : Ix.Cert.ProgramBridge.Tiling2RootSpec L.base
[4456] open  hname : R.name = sel.resolved.name
[4457] open  {reserved} : Ix.Cert.IxVMBridge.Digest8
[4458] open  {stmtDig} : Ix.Cert.IxVMBridge.Digest8
[4459] open  hargs : R.args = [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
[4460] open  hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre = Ix.Cert.ProgramBridge.requestClaimRows L.base.S L.base.idOf R.root
[4461] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram
[4462] open  hm : Refine.Outer.NarrowRec.Matches prepared
[4463] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.recursionProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry
[4464] open  {value} : Aiur.SourceValue Ix.Cert.MultiStark.Fp
[4465] open  {calls} : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)
[4466] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls
[4467] open  hb : Aiur.Generic.SourceSemantics.FieldArgsBoundedOn (fun x => x ∈ Ix.Cert.ProgramBridge.retainedNamesRec) calls (2 ^ 39)
[4468] open  {prepared} : Aiur.Modules.Prepared (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
[4469] open  hm : Refine.Outer.NarrowFixedHop.Matches predKey prepared
[4470] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry
[4471] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.pinnedEntry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] value heap calls
[4472] open  hb : Refine.FieldArgsBounded calls Refine.callBound
[4473] open  h64 : Refine.Lenient.SampleBound 64 calls
[4474] open  cb₀ : ByteArray
[4475] open  hcb₀ : cb₀.size < 2 ^ 35
[4476] open  hb₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure cb₀) = b
[4477] open  {prepared} : Aiur.Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram
[4478] open  hm : Refine.Outer.NarrowCW.Matches prepared
[4479] open  hres : ∀ (entry : Aiur.Modules.Selection MultiStark.StarkShrinkNarrow.compressWrapProgram prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry
[4480] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls
[4481] open  vkDig₀ : ByteArray
[4482] open  hvk32 : vkDig₀.size = 32
[4483] open  hstmt₀ : Ix.Cert.MultiStarkRefinement.packDigest8V05 (AddressV05.blake3Pure (Ix.Cert.MultiStark.OuterCompact.compressWrapStatementDomain ++ vkDig₀ ++ (AddressV05.blake3Pure cb₀).hash)) = stmtDig
[4484] open  hres : ∀ (entry : Aiur.Modules.Selection (MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey) prepared.environment.assembly.instances), prepared.find? MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry → entry.resolved.name = MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
[4485] open  ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig] value heap calls
[4486] open  hstmt₀ : WireBridge.digest8OfWords (StarkWire.computeStatementDigest (WireBridge.ofBytes predKey.data.toList) (WireBridge.ofBytes cb₀.data.toList)) = stmtDig
[4487] open  {x} : MultiStark.F
[4488] open  hs : Refine.StarkVerifier.FixedSource.check s = true
[4489] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_shard_count_ok" [Aiur.Value.field x] h r h' cs
[4490] open  {ms} : StarkWire.BatchMessageList
[4491] open  hm : Refine.StarkVerifier.RepMessages h ms mv
[4492] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::assert_closure_pairs" [mv, Aiur.Value.field 0, Aiur.Value.field 0] h r h' cs
[4493] open  {ws} : StarkWire.NatList
[4494] open  {wv} : Aiur.SourceValue MultiStark.F
[4495] open  key : WireBridge.FixedChild.keyChecks tbl kb k = true
[4496] open  hw : WireBridge.fixedRowWeightsWithRom tbl = some ws
[4497] open  weights : Refine.RepNatList h ws wv
[4498] open  headers : Refine.StarkVerifier.RepHeaders h H hv
[4499] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world "StarkVerifier::batch_rows" [wv, hv, Refine.natV 0] h r h' cs
[4500] open  rel : WireBridge.LRel WireBridge.HeaderRel (WireBridge.shardHeaderListToList H) pre.headers.toList
[4501] open  {name} : String
[4502] open  {args} : List (Aiur.SourceValue MultiStark.F)
[4503] open  mem : name ∈ Refine.StarkVerifier.FixedSource.roots
[4504] open  ob : Aiur.Generic.SourceSemantics.ObsFn s.world name args h r h' cs
[4505] open  hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k
[4506] open  dom : WireBridge.batchQuotientDomainOk k pb = true
[4507] open  deg : Ix.Cert.MultiStark.BatchLogDeg23.batchLogDegLeB 23 pb = true
[4508] open  {tbl'} : MultiStark.FixedIxvmKey.FlatIxvmTables
[4509] open  {kb'} : ByteArray
[4510] open  {cb'} : ByteArray
[4511] open  ok : WireBridge.FixedChild.checkEntry tbl kb cb pb = true
[4512] open  changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb'
[4513] open  {r0} : ℕ
[4514] open  {r1} : ℕ
[4515] open  {r2} : ℕ
[4516] open  {r3} : ℕ
[4517] open  {r4} : ℕ
[4518] open  {r5} : ℕ
[4519] open  {r6} : ℕ
[4520] open  {r7} : ℕ
[4521] open  {s0} : ℕ
[4522] open  {s1} : ℕ
[4523] open  {s2} : ℕ
[4524] open  {s3} : ℕ
[4525] open  {s4} : ℕ
[4526] open  {s5} : ℕ
[4527] open  {s6} : ℕ
[4528] open  {s7} : ℕ
[4529] open  hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList) (WireBridge.ofBytes pb.data.toList) = 1
[4530] open  hkb : kb.size ≤ WireBridge.Row11.wireSizeCap
[4531] open  hpb : pb.size ≤ WireBridge.Row11.wireSizeCap
[4532] open  hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true
[4533] open  hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true
[4534] open (local)  a : Cryptix.CertiFRI.P3.Wire.PinnedBatch
[4535] open (local)  S : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest
[4536] open (local)  a : Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a
[4537] open (local)  a : k.toPinnedSystem = some S
[4538] open  {dV} : StarkWire.Digest32Words
[4539] open  {dA} : StarkWire.Digest32Words
[4540] open  {rowsK} : ℕ
[4541] open  {rowsP} : ℕ
[4542] open  hacc : ∃ kind, RecursionEntryPure.aggrVerifyChildBytes kind dV dA (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList) (CompressWrapSpec.ofUInt8List pb.data.toList) = 1
[4543] open  hrowsK : rowsK ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4544] open  hkb : kb.size ≤ 8 * rowsK + 7
[4545] open  hrowsP : rowsP ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS
[4546] open  hpb : pb.size ≤ 8 * rowsP + 7
[4547] open  hone : (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1
[4548] open  hlen : StarkWire.u64ListLen (AggregatePure.aggrOnlyClaim (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val).claim = len
[4549] open  hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false
[4550] open  hwt : WireBridge.keyRowWeightsMirrorOk k = true
[4551] open  hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true
```
